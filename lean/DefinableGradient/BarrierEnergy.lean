module

public import DefinableGradient.QuadraticOriginal

/-! # The base energy bound and normal slices for Lemma 2.58 -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Barrier
open OMinimal Formula Minimum NormalChart ScalarCounts

variable {S : OMinimal} {m : ℕ} {k : ℕ+} {U A : Set (Point m)}
  {D : Set (Point (m + k.val))} {G : Point (m + k.val) → ℝ} {V K : Point m → ℝ}

/-- Lemma 2.58 (nri:s2:barrier), substitution of definable real functions
in the polynomial expressions defining the base bound and L. -/
theorem energy_polynomial {n : ℕ+} (f : Point m → Point n) (P : Point n → ℝ)
    (hP : Term P) (hf : ∀ i, S.DefScalar A (fun x ↦ f x i)) :
    S.DefScalar A (fun x ↦ P (f x)) := by
  let b := m + 1
  have hb : 0 < b := Nat.succ_pos m
  have ht := exists_point hb n.pos (P := fun z w ↦
    (∀ i : Fin n, fstCoord m 1 z ∈ A ∧ w i = f (fstCoord m 1 z) i) ∧ last m 1 z 0 = P w)
    ((Test.all _ (fun i ↦ value_test (Nat.add_pos_right b n.pos) (hf i) ((first m 1).lift n.val)
      (second b n.val i))).conj (((second m 1 0).lift n.val).eq (hP.comp (second b n.val)) S))
  apply scalar_of_test
  apply iff_test ht
  intro z
  constructor
  · rintro ⟨w,hw,hy⟩
    have he : w = f (fstCoord m 1 z) := PiLp.ext (fun i ↦ (hw i).2)
    exact ⟨(hw 0).1,he ▸ hy⟩
  · rintro ⟨ha,hy⟩
    exact ⟨_,fun _ ↦ ⟨ha,rfl⟩,hy⟩

/-- Lemma 2.58 (nri:s2:barrier). The positive
definable function ε = (4V)⁻¹ cancels V in the quadratic estimate. -/
theorem energy_epsilon (hv : S.DefScalar U V) (hc : ContinuousOn V U) (hp : ∀ x ∈ U, 1 ≤ V x) :
    Positive S U (fun x ↦ (4 * V x)⁻¹) ∧ ∀ x ∈ U, V x * (4 * V x)⁻¹ = 1 / 4 := by
  have hp' (x) (hx : x ∈ U) : 0 < 4 * V x := mul_pos (by norm_num) (zero_lt_one.trans_le (hp x hx))
  have hd : S.DefScalar U (fun x ↦ (4 * V x)⁻¹) := by
    apply scalar_of_test
    let a := second (m + 1) 1 0
    let y := (second m 1 0).lift 1
    have ht := exists_real (Nat.succ_pos m) (P := fun z v ↦
      (fstCoord m 1 z ∈ U ∧ v = V (fstCoord m 1 z)) ∧ last m 1 z 0 * (4 * v) = 1)
      ((value_test (Nat.succ_pos _) hv ((first m 1).lift 1) a).conj
        ((y.mul ((Formula.const 4).mul a)).eq (Formula.const 1) S))
    apply iff_test ht
    intro z
    constructor
    · rintro ⟨_,⟨hx,rfl⟩,hy⟩
      exact ⟨hx,by rw [← one_div]; exact (eq_div_iff (hp' _ hx).ne').mpr hy⟩
    · rintro ⟨hx,hy⟩
      exact ⟨_,⟨hx,rfl⟩,hy ▸ inv_mul_cancel₀ (hp' _ hx).ne'⟩
  refine ⟨⟨hd,(continuousOn_const.mul hc).inv₀ (fun x hx ↦ (hp' x hx).ne'),
    fun x hx ↦ inv_pos.mpr (hp' x hx)⟩,?_⟩
  intro x hx
  field_simp [(zero_lt_one.trans_le (hp x hx)).ne']

/-- Lemma 2.58 (nri:s2:barrier), the C¹ definable restriction of the
potential to a single open normal ball. -/
theorem energy_slice (h : Data S m k U D G) (x : Point m) {r : ℝ} (hr : 0 < r)
    (hball : ∀ y : Point k, ‖y‖ < r → concatenate x y ∈ D) :
    ContDiffOn ℝ 1 (fun y : Point k ↦ G (concatenate x y)) (Metric.ball 0 r) ∧
      S.DefScalar (Metric.ball (0 : Point k) r) (fun y ↦ G (concatenate x y)) := by
  have hmap : MapsTo (concatenate x) (Metric.ball (0 : Point k) r) D := fun y hy ↦
    hball y (by simpa only [Metric.mem_ball,dist_zero_right] using hy)
  have hc : ContDiff ℝ 1 (fun y : Point k ↦ concatenate x y) :=
    (unpack m k.val).symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨h.potential.1.comp hc.contDiffOn hmap,?_⟩
  apply scalar_of_test
  let n := k.val + 1
  have hb := (first k.val 1).mem (Nat.succ_pos _) k.pos (S.defBall (0 : Point k) hr)
  have hx : Tuple (fun _ : Point n ↦ x) := fun i ↦ Formula.const (x i)
  have he := value_test (Nat.succ_pos _) h.potential.2 (hx.cat (first k.val 1)) (second k.val 1 0)
  exact iff_test (hb.conj he) fun _ ↦ and_congr_right fun hz ↦ and_iff_right (hmap hz)

/-- Lemma 2.58 (nri:s2:barrier). Apply the unconditional
quadratic bound with ε = (4V)⁻¹. Absorb the factor V into its second
coefficient H. Form L and restrict the potential to each normal ball. -/
theorem energy_base (h : Data S m k U D G) (hv : S.DefScalar U V)
    (hvc : ContinuousOn V U) (hvp : ∀ b ∈ U, 1 ≤ V b) (hK : S.DefScalar U K)
    (hKc : ContinuousOn K U) (hKp : ∀ b ∈ U, 1 ≤ K b) :
    ∃ A ⊆ U, IsOpen A ∧ S.DefSet A ∧ dimension (U \ A) < (m : EReal) ∧
      ∃ H R : Point m → ℝ, Positive S A H ∧ Positive S A R ∧
        Positive S A (fun b ↦ H b + 2 * (K b) ^ 2 + V b + 4 + 2 * K b) ∧ ∀ b ∈ A,
        (∀ y : Point k, ‖y‖ < R b → concatenate b y ∈ D ∧
          V b * ‖fderiv ℝ (fun z ↦ G (concatenate z y)) b‖ ≤
            (1 / 4) * ‖gradient (fun z ↦ G (concatenate b z)) y‖ ^ 2 + H b * ‖y‖ ^ 2) ∧
        ContDiffOn ℝ 1 (fun y : Point k ↦ G (concatenate b y)) (Metric.ball 0 (R b)) ∧
        S.DefScalar (Metric.ball (0 : Point k) (R b)) (fun y ↦ G (concatenate b y)) := by
  obtain ⟨hε,hmul⟩ := energy_epsilon hv hvc hvp
  obtain ⟨A,hAU,ho,hd,C,R,hC,hR,hs,hineq⟩ := quadratic_original S m k U D G h _ hε
  let H := fun b ↦ V b * C b
  have hrestr {f : Point m → ℝ} (hf : S.DefScalar U f) : S.DefScalar A f := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact RankAux.point_def S _ _
    exact S.defMap_subset hm one_pos hf hd hAU
  have hH : Positive S A H := by
    refine ⟨?_,(hvc.mono hAU).mul hC.2.1,fun b hb ↦ mul_pos
      (zero_lt_one.trans_le (hvp b (hAU hb))) (hC.2.2 b hb)⟩
    apply energy_polynomial (n := 2) (fun b ↦ toLp 2 ![V b,C b]) (fun t ↦ t 0 * t 1)
      ((coord 0).mul (coord 1))
    intro i
    fin_cases i
    · exact hrestr hv
    · exact hC.1
  have hL : Positive S A (fun b ↦ H b + 2 * (K b) ^ 2 + V b + 4 + 2 * K b) := by
    refine ⟨?_,(((hH.2.1.add (continuousOn_const.mul ((hKc.mono hAU).pow 2))).add
      (hvc.mono hAU)).add continuousOn_const).add (continuousOn_const.mul (hKc.mono hAU)),?_⟩
    · apply energy_polynomial (n := 3) (fun b ↦ toLp 2 ![H b,K b,V b])
        (fun t ↦ t 0 + 2 * (t 1) ^ 2 + t 2 + 4 + 2 * t 1)
        (((((coord 0).add ((Formula.const 2).mul (coord 1).sq)).add (coord 2)).add
          (Formula.const 4)).add ((Formula.const 2).mul (coord 1)))
      intro i
      fin_cases i
      · exact hH.1
      · exact hrestr hK
      · exact hrestr hv
    · intro b hb
      linarith [hH.2.2 b hb,hKp b (hAU hb),hvp b (hAU hb),sq_nonneg (K b)]
  refine ⟨A,hAU,ho,hd,hs,H,R,hH,hR,hL,?_⟩
  intro b hb
  refine ⟨?_,energy_slice h b (hR.2.2 b hb) (fun y hy ↦ (hineq b hb y hy).1)⟩
  intro y hy
  obtain ⟨hD,hle⟩ := hineq b hb y hy
  have hh := mul_le_mul_of_nonneg_left hle (zero_le_one.trans (hvp b (hAU hb)))
  rw [mul_add,← mul_assoc,hmul b (hAU hb),← mul_assoc] at hh
  exact ⟨hD,hh⟩

#print axioms energy_polynomial
#print axioms energy_epsilon
#print axioms energy_slice
#print axioms energy_base

end DefinableGradient.Barrier
