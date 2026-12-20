module

public import DefinableGradient.ReturnExclusionRootInteriorCounts
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), the measure of the excluded radii -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data)

open Bands Return
local notation "𝔸" => Icc (1 / 2 : ℝ) 1
local notation "𝔸₀" => Ioo (1 / 2 : ℝ) 1

/-- Proposition 6.8 (prop:return), after eq:return-count-R. Pass
from the open interval of Lemma 6.3 to the closed annulus by adding
only a set of measure zero. -/
theorem discarded_endpoints {A : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {h : ℝ → ℝ} {γ α β : ℝ} :
    volume (discardedRadii A f h γ α β) ≤ volume {r ∈ 𝔸₀ |
      ¬ ∃ e ∈ {t ∈ Ioo α β | (r,t) ∈ A}, energy f r e ≤ γ * h e ∧ |radial f r e| ≤ γ} := by
  let B := {r ∈ 𝔸₀ | ¬ ∃ e ∈ {t ∈ Ioo α β | (r,t) ∈ A},
    energy f r e ≤ γ * h e ∧ |radial f r e| ≤ γ}
  let P : Set ℝ := {1/2,1}
  have hs : discardedRadii A f h γ α β ⊆ B ∪ P := by
    rintro r ⟨⟨h₁,h₂⟩,ht⟩
    rcases h₁.eq_or_lt with he | h₁
    · exact Or.inr (Or.inl he.symm)
    rcases h₂.eq_or_lt with he | h₂
    · exact Or.inr (Or.inr he)
    exact Or.inl ⟨⟨h₁,h₂⟩,ht⟩
  have hp : P.Finite := by unfold P; simp
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
  rw [hp.countable.measure_zero volume,add_zero]

#print axioms discarded_endpoints

variable (D : CapData) {j : ℕ} {n N : ℕ+} {γ α β : ℝ}
    {ν : Point D.C.k × ℝ} {π : Point D.C.m × ℝ × Point D.C.m}
    {q : AtlasInput D → ℝ} {W : Set (Point D.C.m)} {O : Set (Point (D.C.m + 1))}
    {Y : Point D.C.m × ℝ → Point (D.C.m + 1)} {x : Point D.C.m}
    {F : Fin j → Point (D.C.m + 1) × ℝ → ℝ} {k : Point D.C.m × ℝ → ℝ}

/-- Proposition 6.8 (prop:return), eq:return-interior through the
bound following eq:return-count-R. Supply the two multiplicity
estimates, regularity, definability and integral hypotheses of
Lemma 6.3 from the cap atlas, radial root identities and work gap. -/
theorem discarded_bound (hν : ν ∈ D.parameters) (hγ : 0 < γ) (he : α < β) (hj : j ≤ n.val)
    (hr : (128 * (n.val : ℝ) + N.val) * ν.2 / γ < 1 / 25)
    (hx : x ∈ W) (hO : O ∈ D.C.polarFamily) (ho : IsOpen O)
    (hy : MapsTo Y (W ×ˢ 𝔸) O) (hY : Cap.DefGraph D.C.S (W ×ˢ 𝔸) Y)
    (hc : ContDiffOn ℝ 2 (fun r ↦ Y (x, r)) 𝔸₀)
    (hπ : π ∈ rootParameters D.C)
    (hroot : ∀ r ∈ 𝔸₀, r ∈ uniqueRadii D.C π ∧ Y (x, r) = rootPoint D.C π r)
    (hatt : ∀ r ∈ 𝔸, Icc α β ⊆ D.energies (D.capAt ν) (Y (x, r)))
    (hF : ∀ i, ContDiffOn ℝ 2 (F i) (O ×ˢ Ioo 0 ν.2) ∧
      Cap.DefGraph D.C.S (O ×ˢ Ioo 0 ν.2) (singletonCoord ∘ F i))
    (hband : ∀ y ∈ O, (⋃ i, (fun s ↦ F i (y, s)) '' Ioo 0 ν.2) ⊆ D.energies (D.capAt ν) y ∧
      (D.energies (D.capAt ν) y \ ⋃ i, (fun s ↦ F i (y, s)) '' Ioo 0 ν.2).encard ≤ n.val)
    (hi : ∀ i, ∀ y ∈ O, ∀ s ∈ Ioo 0 ν.2,
      0 < deriv (fun t ↦ F i (y, t)) s ∧ q (ν, y, F i (y, s)) = s)
    (hN : ∀ ν ∈ D.parameters, ∀ π ∈ rootParameters D.C, ∀ E s : ℝ,
      (iso {R ∈ radialDomain D q ν π E | q (ν, rootPoint D.C π R, E) = s}).encard ≤ N.val)
    {W₄ : Set (Point D.C.m)} (hs : W ⊆ W₄)
    (hk : Cap.DefGraph D.C.S (W₄ ×ˢ univ) (singletonCoord ∘ k))
    (hn : ∀ t, 0 ≤ k (x, t)) (hint : Integrable (fun t ↦ k (x, t)))
    (hgap : 1 / 256 ≤ ∫ r in α..β, k (x, r)) :
    let ζ := fun R ↦ Y (x,R)
    let A := radialInterior F ζ ν.2 α β
    let f := placedLabel (fun z ↦ q (ν,z)) ζ
    1 ≤ j ∧ j ≤ n.val ∧
      volume (discardedRadii A f (fun t ↦ k (x,t)) γ α β) ≤
        ENNReal.ofReal ((128 * (n.val : ℝ) + N.val) * ν.2 / γ) ∧
      ENNReal.ofReal ((128 * (n.val : ℝ) + N.val) * ν.2 / γ) < ENNReal.ofReal (1 / 25) := by
  intro ζ A f
  let S := fun z ↦ q (ν,z)
  let h := fun t ↦ k (x,t)
  let DE := fun r ↦ {t ∈ Ioo α β | (r,t) ∈ A}
  let DR := fun e ↦ {r ∈ 𝔸₀ | (r,e) ∈ A}
  let B := {r ∈ 𝔸₀ | ¬ ∃ t ∈ DE r, energy f r t ≤ γ * h t ∧ |radial f r t| ≤ γ}
  have hm : MapsTo ζ 𝔸₀ O := fun _ h ↦ hy ⟨hx,Ioo_subset_Icc_self h⟩
  have hu : (1 : ℝ) ∈ 𝔸 := by constructor <;> norm_num
  have hnum := band_number hj he (hatt _ hu) (hband _ (hy ⟨hx,hu⟩)).2
  have hv (i) (y) (h₁ : y ∈ O) (s) (h₂ : s ∈ Ioo 0 ν.2) :
      (ν,y,F i (y,s)) ∈ D.attained :=
    ⟨hν,hO.1 h₁,(hband y h₁).1 (mem_iUnion.mpr ⟨i,s,h₂,rfl⟩)⟩
  have hinv (i) (y) (h₁ : y ∈ O) (s) (h₂ : s ∈ Ioo 0 ν.2) :
      S (y,F i (y,s)) = s := (hi i y h₁ s h₂).2
  obtain ⟨hopen,hreg,hrange⟩ := interior_regular (α := α) (β := β) (S := S)
    ho hc hm (fun i ↦ (hF i).1) hi
  obtain ⟨hd,hf⟩ := interior_def (α := α) (β := β) (Nat.succ_pos _) hY hy
    (fun i ↦ (hF i).2) hinv hx
  have hsm (z) (hz : z ∈ A) : (ζ z.1,z.2) ∈ smoothSlice D q ν := by
    obtain ⟨i,s,hs,he'⟩ := mem_iUnion.mp hz.2
    exact (two_derivatives (Z := {p | (ν,p) ∈ D.attained}) (S := S)
      ho hc hz.1.1 (hF i).1 (hv i) (hi i) (hm hz.1.1) rfl hs he').1
  rw [intervalIntegral.integral_of_le he.le,integral_Ioc_eq_integral_Ioo] at hgap
  have H : CentralData D.C.S n N ν.2 γ α β 𝔸₀ (Ioo α β) A f h
      (∫ t in Ioo α β, h t) DE DR B := by
    refine ⟨hν.2.1,hγ,he,rfl,rfl,fun _ h ↦ h.1,hopen,hd,hreg,hrange,hf,
      fun t _ ↦ hn t,density_def (hs hx) hk,hint.integrableOn,rfl,hgap,fun _ _ ↦ rfl,
      fun _ _ ↦ rfl,?_,?_,?_,rfl⟩
    · exact fun r hr ↦ missing_energies hr (hatt r (Ioo_subset_Icc_self hr)) (hband _ (hm hr)).2
    · exact fun z hz ↦ (smoothDomain_mem.mp (hsm z hz)).2
    · intro r hr e _ s _
      exact ⟨count_energy hj hr hm hinv,count_radius D hopen hreg hsm hroot (hN _ hν _ hπ e s)⟩
  exact ⟨hnum.1,hnum.2,discarded_endpoints.trans (central_measure_original _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ H),(ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hr⟩

#print axioms discarded_bound

end DefinableGradient.Polar.Exclusion
