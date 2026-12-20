module

public import DefinableGradient.BarrierMinorant
public import DefinableGradient.BarrierSelectScalar
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Choosing the smooth reciprocal and the crossing radius -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Barrier
open OMinimal Formula Minimum Generic Cover NormalChart

/-- Lemma 2.58 (nri:s2:barrier), derivative estimate after taking the
reciprocal of the positive Lipschitz minorant on a smooth open domain. -/
theorem minorant_inv_derivative {m : ℕ} {E T : Set (Point m)} {κ : Point m → ℝ}
    (ho : IsOpen T) (hTE : T ⊆ E) (hc : ContinuousOn κ E) (hp : ∀ z ∈ E, 0 < κ z)
    (hα : ContDiffOn ℝ 1 (minorant E κ) T) (b : Point m) (hb : b ∈ T) :
    ‖fderiv ℝ (fun x ↦ (minorant E κ x)⁻¹) b‖ ≤ ((minorant E κ b)⁻¹) ^ 2 := by
  let α := minorant E κ
  have hpos : 0 < α b := (minorant_bounds hc hp b (hTE hb)).1
  have hhalf : ‖fderiv ℝ α b‖ ≤ 1 / 2 := by
    apply norm_fderiv_le_of_lip' ℝ (by norm_num)
    filter_upwards [ho.mem_nhds hb] with x hx
    have h := (minorant_bounds hc hp x (hTE hx)).2.2 b (hTE hb)
    rw [dist_eq_norm] at h
    change |minorant E κ x - minorant E κ b| ≤ 1 / 2 * ‖x - b‖
    linarith
  have hd : DifferentiableAt ℝ α b :=
    (hα.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hb)
  have he := ((hasDerivAt_inv hpos.ne').comp_hasFDerivAt b hd.hasFDerivAt).fderiv
  change ‖fderiv ℝ ((fun t : ℝ ↦ t⁻¹) ∘ α) b‖ ≤ (α b)⁻¹ ^ 2
  rw [he,norm_smul,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),inv_pow]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (sq_nonneg _)) (hhalf.trans (by norm_num))

/-- Lemma 2.58 (nri:s2:barrier). Use the exact infimum
minorant as the angular parameter. After an open C¹ restriction, choose a
radius satisfying the original radius relation on a common open domain. -/
theorem select_crossing_collar {S : OMinimal} {m : ℕ} {A E : Set (Point m)}
    {κ : Point m → ℝ} {P : Point m → ℝ → ℝ → Prop}
    (hE : Good S A E) (hdκ : S.DefScalar E κ) (hcκ : ContinuousOn κ E)
    (hP : ∀ {n : ℕ}, 0 < n → ∀ {b : Point n → Point m} {a r : Point n → ℝ},
      Tuple b → Term a → Term r → Test S (fun z ↦ P (b z) (a z) (r z)))
    (hκ : ∀ b ∈ E, κ b ∈ Ioc (0 : ℝ) 1 ∧ ∀ a ∈ Ioo 0 (κ b), ∃ r, P b a r) :
    ∃ W, Good S E W ∧ ∃ q ρ : Point m → ℝ, S.DefScalar W q ∧ ContDiffOn ℝ 1 q W ∧
      S.DefScalar W ρ ∧ ContinuousOn ρ W ∧ ∀ b ∈ W, 1 ≤ q b ∧ ‖fderiv ℝ q b‖ ≤ (q b) ^ 2 ∧
        q b = (minorant E κ b)⁻¹ ∧ P b (minorant E κ b) (ρ b) := by
  let α := minorant E κ
  let q := fun b ↦ (α b)⁻¹
  have hκpos (b) (hb : b ∈ E) := (hκ b hb).1.1
  have ha := minorant_def hE.defSet hdκ hκpos
  have hbound := minorant_bounds hcκ hκpos
  obtain ⟨T,hT,hsmooth⟩ := Unary.regular_base_map one_pos hE.op hE.defSet
    (show S.DefMap E (fun b ↦ singletonCoord (α b)) from ha)
  have hα : ContDiffOn ℝ 1 α T := contDiffOn_euclidean.mp hsmooth 0
  have ht : Fibers S (fun b ↦ {v : Point 1 | b ∈ E ∧ P b (α b) (v 0)}) := by
    let x := (first m 1).lift 1
    let a := second (m + 1) 1 0
    let r := (second m 1 0).lift 1
    have hh := exists_real (Nat.succ_pos m) (P := fun z a ↦
      (fstCoord m 1 z ∈ E ∧ a = α (fstCoord m 1 z)) ∧ P (fstCoord m 1 z) a (last m 1 z 0))
      ((ScalarCounts.value_test (Nat.succ_pos _) ha x a).conj (hP (Nat.succ_pos _) x a r))
    exact iff_test hh fun _ ↦ ⟨fun ⟨_,⟨hb,rfl⟩,hr⟩ ↦ ⟨hb,hr⟩,
      fun ⟨hb,hr⟩ ↦ ⟨_,⟨hb,rfl⟩,hr⟩⟩
  have hne (b) (hb : b ∈ T) : ∃ r, b ∈ E ∧ P b (α b) r := by
    have he := hT.sub hb
    obtain ⟨hpos,hupper,_⟩ := hbound b he
    obtain ⟨r,hr⟩ := (hκ b he).2 _ ⟨hpos,hupper.trans_lt (half_lt_self (hκpos b he))⟩
    exact ⟨r,he,hr⟩
  obtain ⟨W,hW,ρ,hdρ,hsρ,hsel⟩ := select_smooth_scalar hT.op hT.defSet ht hne
  have hWE := hW.sub.trans hT.sub
  have hza (b) (hb : b ∈ W) := (hbound b (hWE hb)).1
  have haW : S.DefScalar W α := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact RankAux.point_def S _ _
    · exact S.defMap_subset hm one_pos ha hW.defSet hWE
  have hdq : S.DefScalar W q := by
    apply scalar_of_test
    let a := second (m + 1) 1 0
    let y := (second m 1 0).lift 1
    have hh := exists_real (Nat.succ_pos m) (P := fun z t ↦
      (fstCoord m 1 z ∈ W ∧ t = α (fstCoord m 1 z)) ∧ last m 1 z 0 * t = 1)
      ((ScalarCounts.value_test (Nat.succ_pos _) haW ((first m 1).lift 1) a).conj
        ((y.mul a).eq (Formula.const 1) S))
    apply iff_test hh
    intro z
    constructor
    · rintro ⟨_,⟨hb,rfl⟩,hy⟩
      refine ⟨hb,?_⟩
      change _ = (α (fstCoord m 1 z))⁻¹
      rw [← one_div]
      exact (eq_div_iff (hza _ hb).ne').mpr hy
    · rintro ⟨hb,hy⟩
      exact ⟨_,⟨hb,rfl⟩,hy ▸ inv_mul_cancel₀ (hza _ hb).ne'⟩
  refine ⟨W,hT.trans hW,q,ρ,hdq,(hα.mono hW.sub).inv (fun b hb ↦ (hza b hb).ne'),hdρ,
    hsρ.continuousOn,?_⟩
  intro b hb
  have hsmall : α b ≤ 1 := (hbound b (hWE hb)).2.1.trans (by linarith [(hκ b (hWE hb)).1.2])
  refine ⟨(one_le_inv₀ (hza b hb)).mpr hsmall,?_,rfl,(hsel b hb).2⟩
  exact minorant_inv_derivative hT.op hT.sub hcκ hκpos hα b (hW.sub hb)

#print axioms minorant_inv_derivative
#print axioms select_crossing_collar

end DefinableGradient.Barrier
