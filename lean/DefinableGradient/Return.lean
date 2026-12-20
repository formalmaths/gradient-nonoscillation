module

public import DefinableGradient.Cap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
# Derivative bounds and simultaneous decisions

Lemmas 6.3 and 6.7. Statements retain one-dimensional Lebesgue measures
with extended nonnegative values, and count fibers using extended cardinality.
-/

@[expose] public section
noncomputable section
open Set WithLp MeasureTheory
namespace DefinableGradient.Return

/-- Lemma 6.3, the two coordinates for the domain and the graph. -/
def coords (z : ℝ × ℝ) : Point 2 := concatenate (singletonCoord z.1) (singletonCoord z.2)

/-- Lemma 6.3, the derivative in energy. -/
def energy (S : ℝ × ℝ → ℝ) (R E : ℝ) := deriv (fun t ↦ S (R, t)) E

/-- Lemma 6.3, the derivative in radius. -/
def radial (S : ℝ × ℝ → ℝ) (R E : ℝ) := deriv (fun v ↦ S (v, E)) R

/-- Lemma 6.3 (nri:centralmeasure). Full hypotheses, including both multiplicities. -/
structure CentralData (𝓢 : OMinimal) (n N : ℕ+) (ρ γ α β : ℝ) (I J : Set ℝ)
    (D : Set (ℝ × ℝ)) (S : ℝ × ℝ → ℝ) (h : ℝ → ℝ) (M : ℝ)
    (DE DR : ℝ → Set ℝ) (B : Set ℝ) : Prop where
  radius : 0 < ρ
  threshold : 0 < γ
  endpoints : α < β
  radii : I = Ioo (1 / 2) 1
  energies : J = Ioo α β
  domain : D ⊆ I ×ˢ J
  openD : IsOpen D
  defD : 𝓢.DefSet (coords '' D)
  regular : ContDiffOn ℝ 1 S D
  range : MapsTo S D (Ioo 0 ρ)
  defS : 𝓢.DefSet ((fun z ↦ concatenate (coords z) (singletonCoord (S z))) '' D)
  nonneg : ∀ E ∈ J, 0 ≤ h E
  defh : 𝓢.DefSet ((fun E ↦ coords (E, h E)) '' J)
  integrable : IntegrableOn h J
  integral : M = ∫ E in J, h E
  lower : 1 / 256 ≤ M
  energyFiber : ∀ R ∈ I, DE R = {E ∈ J | (R, E) ∈ D}
  radialFiber : ∀ E ∈ J, DR E = {R ∈ I | (R, E) ∈ D}
  missing : ∀ R ∈ I, (J \ DE R).Finite
  increasing : ∀ z ∈ D, 0 < energy S z.1 z.2
  counts : ∀ R ∈ I, ∀ E ∈ J, ∀ s ∈ Ioo 0 ρ,
    {t ∈ DE R | S (R, t) = s}.encard ≤ n.val ∧
    {v ∈ DR E | S (v, E) = s ∧ radial S v E ≠ 0}.encard ≤ N.val
  bad : B = {R ∈ I | ¬ ∃ E ∈ DE R, energy S R E ≤ γ * h E ∧ |radial S R E| ≤ γ}

/-- Lemma 6.3 (nri:centralmeasure). The measure estimate proved in `ReturnMeasureOriginal`. -/
def CentralMeasureStatement : Prop :=
  ∀ (𝓢 : OMinimal) (n N : ℕ+) (ρ γ α β : ℝ) I J D S h M DE DR B,
  CentralData 𝓢 n N ρ γ α β I J D S h M DE DR B →
    volume B ≤ ENNReal.ofReal ((128 * (n.val : ℝ) + N.val) * ρ / γ)

/-- Lemma 6.7 (lem:return-cuts). Definability of a subset of the product. -/
def DefProduct {m : ℕ} (S : OMinimal) (A : Set (Point m × ℝ)) : Prop :=
  S.DefSet (Cap.pair '' A)

/-- Lemma 6.7 (lem:return-cuts), all hypotheses. Uniform convergence of R to the
second projection is written out in the two variables of Definition 3.4. -/
structure CutsData (S : OMinimal) (m : ℕ+) (U : Set (Point m)) (𝓣 : Set (Set (Point m)))
    (W₁ W₂ : Set (Point m)) (I J : Set ℝ) (A B : Set (Point m × ℝ))
    (R : Point m × ℝ → ℝ) (𝓟 : Set (Set (Point m × ℝ))) : Prop where
  family : CompleteOpenFamily S U 𝓣
  mem₁ : W₁ ∈ 𝓣
  mem₂ : W₂ ∈ 𝓣
  open₁ : IsOpen W₁
  open₂ : IsOpen W₂
  inner : I = Icc (3 / 5) (9 / 10)
  outer : J = Icc (1 / 2) 1
  subA : A ⊆ W₁ ×ˢ J
  subB : B ⊆ W₂ ×ˢ I
  defA : DefProduct S A
  defB : DefProduct S B
  lengths : ∀ c ∈ W₁, ∀ ξ ∈ W₂,
    volume {v ∈ J | (c, v) ∈ A} ≤ ENNReal.ofReal (1 / 25) ∧
    volume {u ∈ I | (ξ, u) ∈ B} ≤ ENNReal.ofReal (1 / 25)
  range : MapsTo R (W₂ ×ˢ I) J
  defR : Cap.DefGraph S (W₂ ×ˢ I) (singletonCoord ∘ R)
  uniform : ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓣, ∀ ξ ∈ W₂, ∀ u ∈ I,
    ξ ∈ V → |R (ξ, u) - u| ≤ ε
  finite : 𝓟.Finite
  tests : ∀ P ∈ 𝓟, P ⊆ W₂ ×ˢ I ∧ DefProduct S P

/-- Lemma 6.7 (lem:return-cuts). Simultaneous choice of cuts. -/
def ReturnCutsStatement : Prop :=
  ∀ (S : OMinimal) (m : ℕ+) U 𝓣 W₁ W₂ I J A B R 𝓟,
  CutsData S m U 𝓣 W₁ W₂ I J A B R 𝓟 →
    ∃ V ∈ 𝓣, IsOpen V ∧ V ⊆ W₁ ∩ W₂ ∧
      ∃ D ⊆ I, IsCompact D ∧ S.DefSet (singletonCoord '' D) ∧ ENNReal.ofReal (3 / 20) < volume D ∧
        ∀ ξ ∈ V, ∀ ξ' ∈ V, ∀ c ∈ V, ∀ u ∈ D, (c, R (ξ, u)) ∉ A ∧ (ξ, u) ∉ B ∧
          ∀ P ∈ 𝓟, ((ξ, u) ∈ P ↔ (ξ', u) ∈ P)


/-- 6.3 (nri:centralmeasure).
Lemma 6.3 (eq:return-pointwise-cost). Failure to meet both thresholds
forces a lower bound on the cost at every energy in the fiber. -/
theorem pointwise_cost {𝓢 : OMinimal} {n N : ℕ+} {ρ γ α β : ℝ} {I J D S h M DE DR B}
    (H : CentralData 𝓢 n N ρ γ α β I J D S h M DE DR B) (R : ℝ) (hR : R ∈ B)
    (E : ℝ) (hE : E ∈ DE R) :
    γ * h E ≤ energy S R E + h E * |radial S R E| := by
  rw [H.bad] at hR
  have hd := hE
  rw [H.energyFiber R hR.1] at hd
  have hpos : 0 < energy S R E := H.increasing _ hd.2
  have hn := H.nonneg E hd.1
  by_cases h₁ : energy S R E ≤ γ * h E
  · have h₂ : γ < |radial S R E| := lt_of_not_ge (fun x ↦ hR.2 ⟨E, hE, h₁, x⟩)
    rw [mul_comm γ]
    exact (mul_le_mul_of_nonneg_left h₂.le hn).trans (le_add_of_nonneg_left hpos.le)
  exact (le_of_not_ge h₁).trans (le_add_of_nonneg_right (mul_nonneg hn (abs_nonneg _)))

/-- Lemma 6.3 (nri:centralmeasure), final numerical implication after Tonelli. -/
theorem central_numerical (n N : ℕ+) (ρ γ M b : ℝ) (hρ : 0 < ρ) (hγ : 0 < γ)
    (hM : 1 / 256 ≤ M)
    (h : γ * M * b ≤ n.val * ρ / 2 + N.val * ρ * M) :
    b ≤ (128 * (n.val : ℝ) + N.val) * ρ / γ := by
  have hm : 0 < M := lt_of_lt_of_le (by norm_num) hM
  apply (le_div_iff₀ hγ).mpr
  apply le_of_mul_le_mul_right _ hm
  have ha := mul_le_mul_of_nonneg_left hM (show 0 ≤ (n.val : ℝ) * ρ by positivity)
  linarith

/-- 6.7 (lem:return-cuts).
Lemma 6.7 (eq:cuts-lengths). The two forbidden fibers at ζ cost at most 2 / 25. -/
theorem forbidden_length {S : OMinimal} {m : ℕ+} {U 𝓣 W₁ W₂ I J A B R 𝓟}
    (H : CutsData S m U 𝓣 W₁ W₂ I J A B R 𝓟) (ζ : Point m) (hζ : ζ ∈ W₁ ∩ W₂) :
    volume {u ∈ J | (ζ, u) ∈ A ∪ B} ≤ ENNReal.ofReal (2 / 25) := by
  obtain ⟨ha, hb⟩ := H.lengths ζ hζ.1 ζ hζ.2
  have hsub : {u ∈ J | (ζ, u) ∈ A ∪ B} ⊆
      {u ∈ J | (ζ, u) ∈ A} ∪ {u ∈ I | (ζ, u) ∈ B} := by
    rintro u ⟨hu, ha|hb⟩
    · exact Or.inl ⟨hu, ha⟩
    · exact Or.inr ⟨(H.subB hb).2, hb⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [show (2:ℝ)/25 = 1 / 25 + 1 / 25 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact add_le_add ha hb

/-- Lemma 6.7 (lem:return-cuts). The compact set left after removing neighborhoods
of the limiting cuts has length at least 19 / 100. -/
theorem compact_cuts {q : ℕ} (hq : 2 ≤ q) (a : Fin q → ℝ) (F : Set ℝ)
    (hF : volume F ≤ ENNReal.ofReal (2 / 25)) :
    let ε := (200 * (q : ℝ))⁻¹
    let N := ⋃ i, Ioo (a i - 3 * ε) (a i + 3 * ε)
    let D := Icc ((3:ℝ)/5) (9 / 10) \ (N ∪ interior F)
    IsCompact D ∧ ENNReal.ofReal (19 / 100) ≤ volume D ∧ ENNReal.ofReal (3 / 20) < volume D := by
  intro ε N D
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hε : 0 < ε := by unfold ε; positivity
  have hn : volume N ≤ ENNReal.ofReal (3 / 100) := by
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    simp only [Real.volume_Ioo, show ∀ i, a i + 3 * ε - (a i - 3 * ε) = 6 * ε by
      intro i; ring, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hq'.le]
    have hq'' : (q:ℝ) * (6 * ε) = 3 / 100 := by
      unfold ε
      field_simp
      ring
    rw [hq'']
  have hbad : volume (N ∪ interior F) ≤ ENNReal.ofReal (11 / 100) := by
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add hn ((measure_mono interior_subset).trans hF)).trans ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hI := measure_mono (μ := volume)
    (Set.subset_sdiff_union (Icc ((3:ℝ)/5) (9 / 10)) (N ∪ interior F))
  rw [Real.volume_Icc] at hI
  have hl : ENNReal.ofReal (19 / 100) ≤ volume D := by
    by_contra! hh
    have hh' := (hI.trans (measure_union_le _ _)).trans_lt
      (ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbad) hh hbad)
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hh'
    norm_num [ENNReal.ofReal_lt_ofReal_iff] at hh'
  refine ⟨isCompact_Icc.diff ((isOpen_iUnion fun _ ↦ isOpen_Ioo).union isOpen_interior),
    hl, lt_of_lt_of_le ?_ hl⟩
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

/-- 6.7 (lem:return-cuts).
Lemma 6.7 (eq:cuts-margin). If the ends of two strips are close to the
same two cuts, then u and the perturbed radius stay in the second strip. -/
theorem cuts_margin (ε u r a b a' b' l h : ℝ) (hε : 0 < ε) (hu : u ∈ Ioo a b)
    (ha : |a - l| ≤ ε) (hb : |b - h| ≤ ε) (ha' : |a' - l| ≤ ε) (hb' : |b' - h| ≤ ε)
    (hl : 3 * ε ≤ |u - l|) (hh : 3 * ε ≤ |u - h|) (hr : |r - u| ≤ ε) :
    a' < u - ε ∧ u - ε ≤ r ∧ r ≤ u + ε ∧ u + ε < b' := by
  rw [abs_le] at ha hb ha' hb' hr
  rw [le_abs] at hl hh
  obtain ⟨hu₁, hu₂⟩ := hu
  refine ⟨?_, by linarith, by linarith, ?_⟩
  · rcases hl with h | h <;> linarith
  · rcases hh with h | h <;> linarith

/-- 6.7 (lem:return-cuts).
Lemma 6.7 (eq:cuts-common). The last step on a single strip after choosing
its endpoints. The two margins are exactly those used in eq:cuts-margin. -/
theorem strip_decisions {m : ℕ} (A B : Set (Point m × ℝ))
    (𝓟 : Set (Set (Point m × ℝ))) (V : Set (Point m)) (a b : Point m → ℝ)
    (J : Set ℝ) (R : Point m × ℝ → ℝ) (ζ : Point m) (hζ : ζ ∈ V) (u ε : ℝ)
    (hε : 0 < ε) (hu : u ∈ Ioo (a ζ) (b ζ)) (hJ : Ioo (a ζ) (b ζ) ⊆ J)
    (hF : u ∉ interior {t ∈ J | (ζ, t) ∈ A ∪ B})
    (hm : ∀ c ∈ V, ∀ ξ ∈ V, a c < u - ε ∧ u - ε ≤ R (ξ, u) ∧
      R (ξ, u) ≤ u + ε ∧ u + ε < b c)
    (hs : ∀ P ∈ 𝓟 ∪ {A, B}, ∀ c ∈ V, ∀ ξ ∈ V,
      ∀ s ∈ Ioo (a c) (b c), ∀ t ∈ Ioo (a ξ) (b ξ), ((c, s) ∈ P ↔ (ξ, t) ∈ P)) :
    ∀ ξ ∈ V, ∀ ξ' ∈ V, ∀ c ∈ V, (c, R (ξ, u)) ∉ A ∧ (ξ, u) ∉ B ∧
      ∀ P ∈ 𝓟, ((ξ, u) ∈ P ↔ (ξ', u) ∈ P) := by
  have ha : A ∈ 𝓟 ∪ {A, B} := by simp
  have hb : B ∈ 𝓟 ∪ {A, B} := by simp
  have hnot : (ζ, u) ∉ A ∪ B := by
    intro h
    apply hF
    refine interior_maximal ?_ isOpen_Ioo hu
    intro t ht
    refine ⟨hJ ht, ?_⟩
    exact h.imp (hs A ha ζ hζ ζ hζ u hu t ht).mp (hs B hb ζ hζ ζ hζ u hu t ht).mp
  have hm' (ξ : Point m) (hξ : ξ ∈ V) : u ∈ Ioo (a ξ) (b ξ) := by
    obtain ⟨h₁, _, _, h₂⟩ := hm ξ hξ ζ hζ
    exact ⟨by linarith, by linarith⟩
  intro ξ hξ ξ' hξ' c hc
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hm c hc ξ hξ
  have hr : R (ξ, u) ∈ Ioo (a c) (b c) := ⟨h₁.trans_le h₂, h₃.trans_lt h₄⟩
  exact ⟨fun h ↦ hnot (Or.inl ((hs A ha c hc ζ hζ _ hr u hu).mp h)),
    fun h ↦ hnot (Or.inr ((hs B hb ξ hξ ζ hζ u (hm' ξ hξ) u hu).mp h)),
    fun P hP ↦ hs P (Or.inl hP) ξ hξ ξ' hξ' u (hm' ξ hξ) u (hm' ξ' hξ')⟩

#print axioms coords
#print axioms energy
#print axioms radial
#print axioms CentralData
#print axioms CentralMeasureStatement
#print axioms DefProduct
#print axioms CutsData
#print axioms ReturnCutsStatement
#print axioms pointwise_cost
#print axioms central_numerical
#print axioms forbidden_length
#print axioms compact_cuts
#print axioms cuts_margin
#print axioms strip_decisions

end DefinableGradient.Return
