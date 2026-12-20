module

public import DefinableGradient.KPPathDef
public import DefinableGradient.KPClamp
public import DefinableGradient.KPBandDef

/-! # The definable, standard-cell case of Kurdyka–Parusiński Lemma 1.1 -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped NNReal
namespace DefinableGradient.KP
open OMinimal Formula Minimum

variable {S : OMinimal} {m r : ℕ} {E : Set (Point m)} {B : Point m → Set ℝ}
  {C : ℝ≥0}
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => singletonCoord '' (Icc (0 : ℝ) 1)

/-- Lemma 2.37 (pre:cover). Lift a Lipschitz path in the base of a band.
Finite endpoints are definable as extrema of its fibers. -/
theorem Band.lift {α : ℝ → Point m} {a b : ℝ} {H : ℝ≥0}
    (hi : Band C E B) (hd : S.DefSet (region E B))
    (hα : S.DefMap J (fun x ↦ α (x 0))) (ha : MapsTo α I E)
    (hl : LipschitzOnWith H α I) (hx : a ∈ B (α 0)) (hy : b ∈ B (α 1)) :
    ∃ u : ℝ → ℝ, S.DefScalar J (fun x ↦ u (x 0)) ∧
      LipschitzOnWith (max (C * H) ‖b - a‖₊) u I ∧
      u 0 = a ∧ u 1 = b ∧ ∀ t ∈ I, u t ∈ B (α t) := by
  cases hi with
  | full => exact clamp_full S a b C H
  | @above f hf =>
    have hdf := lower_def (f := f) hd (fun _ _ ↦ isGLB_Ioi)
    exact clamp_above S (height_def hα ha hdf) (height_lipschitz hf.2 ha hl) hx hy
  | @below g hg =>
    have hdg := upper_def (f := g) hd (fun _ _ ↦ isLUB_Iio)
    exact clamp_below S (height_def hα ha hdg) (height_lipschitz hg.2 ha hl) hx hy
  | @between f g hf hg hlt =>
    have hdf := lower_def (f := f) hd (fun x h ↦ isGLB_Ioo (hlt x h))
    have hdg := upper_def (f := g) hd (fun x h ↦ isLUB_Ioo (hlt x h))
    exact clamp_between S (height_def hα ha hdf) (height_def hα ha hdg)
      (height_lipschitz hf.2 ha hl) (height_lipschitz hg.2 ha hl)
      (fun t ht ↦ hlt _ (ha ht)) hx hy

/-- Lemma 2.37 (pre:cover). The compact parameter interval in one coordinate. -/
theorem interval_def (S : OMinimal) : S.DefSet J := by
  apply iff_test ((coord (0 : Fin 1)).inSet S (convex_Icc (0 : ℝ) 1))
  intro x
  exact ⟨fun h ↦ ⟨x 0, h, PiLp.ext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl⟩,
    fun ⟨_,h,he⟩ ↦ he ▸ h⟩

/-- Lemma 2.37 (pre:cover), KP Lemma 1.1. Induct on the standard cell.
Keep the path definable with the Lipschitz bound that yields the exact
quasi-convexity constant. The base may be zero-dimensional. -/
theorem Standard.path (hs : Standard C E r) (hd : S.DefSet E) :
    ∀ x ∈ E, ∀ y ∈ E, ∃ α : ℝ → Point m,
      S.DefMap J (fun z ↦ α (z 0)) ∧ α 0 = x ∧ α 1 = y ∧ MapsTo α I E ∧
      LipschitzOnWith ((C + 1) ^ (m - 1) * ‖y - x‖₊) α I := by
  induction hs with
  | point =>
    intro x _ y _
    refine ⟨fun _ ↦ x, ?_, rfl, Subsingleton.elim _ _, fun _ _ ↦ trivial, ?_⟩
    · apply map_of_test
      exact iff_test ((first 1 0).mem (by decide) one_pos (interval_def S))
        fun _ ↦ ⟨fun h ↦ ⟨h,Subsingleton.elim _ _⟩, And.left⟩
    · apply LipschitzOnWith.of_dist_le_mul
      intro s _ t _
      rw [dist_self]
      exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
  | @graph m r E f _ hf ih =>
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have hdf : S.DefScalar E f := hd
    obtain ⟨α,hα,hx',hy',ha,hl⟩ := ih (S.domain hdf) x hx y hy
    refine ⟨fun t ↦ concatenate (α t) (singletonCoord (f (α t))),
      append_def hα (height_def hα ha hdf), by simp only [hx'], by simp only [hy'], ?_, ?_⟩
    · exact fun _ ht ↦ ⟨_,ha ht,rfl⟩
    · exact lift_lipschitz hl ((height_lipschitz hf.2 ha hl).weaken (le_max_left _ _))
  | @band m r E B _ hi ih =>
    rintro _ ⟨x,hx,a,ha,rfl⟩ _ ⟨y,hy,b,hb,rfl⟩
    obtain ⟨α,hα,hx',hy',hmem,hl⟩ := ih (hi.base_def hd) x hx y hy
    obtain ⟨g,hg,lg,h₀,h₁,hg'⟩ := hi.lift (a := a) (b := b) hd hα hmem hl
      (by rwa [hx']) (by rwa [hy'])
    exact ⟨_, append_def hα hg, by rw [hx',h₀], by rw [hy',h₁],
      fun t ht ↦ ⟨_, hmem ht, _, hg' t ht, rfl⟩, lift_lipschitz hl lg⟩

/-- Lemma 2.37 (pre:cover). The exact instance of KP Lemma 1.1 used on
prefixes. The simultaneous subdivision from 2.36 gives piecewise C¹. -/
theorem Standard.whitney (hs : Standard C E r) (hd : S.DefSet E) :
    QuasiConvex ((C + 1) ^ (m - 1)) E := by
  intro x hx y hy
  obtain ⟨α,hα,hx',hy',ha,hl⟩ := hs.path hd x hx y hy
  obtain ⟨u,hu,lu,_⟩ := clamp_full S 0 0 0 0
  obtain ⟨T,hT,hc,_⟩ := arc_subdivision S m α u hl.continuousOn lu.continuousOn hα hu
  obtain ⟨hfin,hb⟩ := length_of_lipschitz hl
  exact ⟨α,hx',hy',ha,hl.continuousOn,⟨T,hT,hc⟩,hfin,by simpa using hb⟩

#print axioms Band.lift
#print axioms interval_def
#print axioms Standard.path
#print axioms Standard.whitney

end DefinableGradient.KP
