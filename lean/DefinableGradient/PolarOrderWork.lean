module

public import DefinableGradient.PolarOrderBarrier

/-! # Completed polar work and strict interior barriers -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.ExteriorOrder
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {O : Set (Point (C.m + 1))} {s t : ℝ}

open Levels
variable {E : Set (Point (C.m + 1))} {θ : Point (C.m + 1) × ℝ → ℝ} {u : ℝ}

set_option maxHeartbeats 1600000 in
-- The profile and its real coordinates have definitionally equal dependent types.
/-- Theorem 4.8 (nri:polar, eq:polar-amplification to eq:polar-interval).
Apply 3.32, evaluate the clipped work along Q and use dominated
convergence for the primitives. At a contact use eq:polar-derivative. -/
theorem work :
    ∃ E ∈ family C, IsOpen E ∧
    ∃ (n q : ℕ+) (R : ℝ) (j : Point (C.m + 1) → Point n)
      (l : Point (C.m + 1) → Point q) (w : Point (C.m + 1) × ℝ → ℝ) (W : ℝ → ℝ),
    1 ≤ R ∧ Bornology.IsBounded (j '' E) ∧ C.S.DefMap E j ∧ ContDiffOn ℝ 2 j E ∧
    Bornology.IsBounded (l '' E) ∧ C.S.DefMap E l ∧ ContDiffOn ℝ 2 l E ∧
    Bornology.IsBounded (w '' (E ×ˢ univ)) ∧ ContinuousOn w (E ×ˢ univ) ∧
    Bornology.IsBounded (W '' times C E) ∧
    (∀ τ : ℝ, 0 < τ → ∃ O ∈ family C, O ⊆ E ∧ ∀ y ∈ O, ∀ c,
      ‖fderiv ℝ L.ψ y c‖ ≤ τ * ‖fderiv ℝ j y c‖) ∧
    (∀ b ∈ times C E, W b = w (C.Q b, C.energy b)) ∧
    (∀ s ∈ times C E, ∀ t ∈ times C E, s ≤ t → Icc s t ⊆ times C E →
      W t - W s ≤ -(16 : ℝ)⁻¹ * (∫ b in s..t, ‖deriv C.ω b‖) +
        R * (∫ b in s..t, ‖deriv (l ∘ C.Q) b‖)) ∧
    (∀ O ∈ family C, O ⊆ E → ∀ c : ℝ, 0 < c → ∀ g h : Point (C.m + 1) → ℝ,
      ContDiffOn ℝ 1 g E → C.S.DefScalar E g → ContDiffOn ℝ 1 h E → C.S.DefScalar E h →
      (∀ y ∈ O, c ≤ w (y,h y) - w (y,g y)) →
      ∃ A ∈ family C, A ⊆ O ∧ ∃ φ : Point (C.m + 1) → ℝ,
        ContDiffOn ℝ 1 φ E ∧ C.S.DefScalar E φ ∧ (∀ y ∈ A, φ y ∈ Ioo (g y) (h y)) ∧
        ∀ b ∈ times C A, C.energy b = φ (C.Q b) →
          deriv (fun t ↦ C.energy t - φ (C.Q t)) b < 0) ∧
    ∃ (r : ℕ) (θ π μ : Fin r → Point (C.m + 1) × ℝ → ℝ) (d : Fin r → ℝ → ℝ),
      (∀ y ∈ E, ∀ a, w (y,a) = ∑ i, μ i (y,π i (y,a))) ∧
      (∀ i, ContDiffOn ℝ 2 (θ i) (E ×ˢ Ioo 0 1) ∧
        ContinuousOn (π i) (E ×ˢ univ) ∧ MapsTo (π i) (E ×ˢ univ) (Icc 0 1) ∧
        ContinuousOn (μ i) (E ×ˢ Icc 0 1) ∧ ContinuousOn (d i) (Icc 0 1) ∧
        (∀ u ∈ Ioo 0 1, ContDiffOn ℝ 1 (fun y ↦ θ i (y, u)) E ∧
          C.S.DefScalar E (fun y ↦ θ i (y,u))) ∧
        (∀ y ∈ E, ∀ u ∈ Ioo 0 1, π i (y,θ i (y,u)) = u) ∧
        (∀ y ∈ E, Monotone (fun v ↦ π i (y,v))) ∧
        (∀ y ∈ E, MonotoneOn (fun u ↦ μ i (y,u)) (Icc 0 1)) ∧
        MonotoneOn (d i) (Icc 0 1) ∧
        Uniform (m := ⟨C.m + 1,Nat.succ_pos _⟩) (family C) E (fun y u ↦ μ i (y,u)) (d i)) := by
  let A := comparison C L
  let M := 1 + A.k.val * Metric.diam A.K
  have hM : 1 ≤ M := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) Metric.diam_nonneg)
  obtain ⟨E,hE,he,n,q,r,s,R,hR,j,l,w,e,v,f,d,hj,hjb,hjd,hl,hlb,hld,hw,hwb,
    hamp,hd,hinv,hmono,_,_,_,_,hsum,hunif,_,_,hbar,hcost,_⟩ :=
    work_order_original A M rfl
  let W := fun t ↦ w (C.Q t,C.energy t)
  let μ := fun i (z : Point (C.m + 1) × ℝ) ↦ primitive (f i) z.1 z.2
  refine ⟨E,hE,he,n,q,R,j,l,w,W,hR,hjb,hjd,hj,hlb,hld,hl,hwb,hw,
    hwb.subset ?_,hamp,fun _ _ ↦ rfl,?_,?_,r,e,v,μ,d,hsum,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨(C.Q t,C.energy t),⟨ht.2,mem_univ _⟩,rfl⟩
  · intro a ha b hb hab hi
    rcases hab.eq_or_lt with rfl | h
    · simp
    have h' := hcost a b h _ (trajectory C L hE hi)
    unfold W
    rw [(Comparison.path_values C L hb.1).2,(Comparison.path_values C L ha.1).2,← one_div]
    exact h'
  · intro O hO hs c hc g h _ hg _ hh hgap
    have hdO := hO.1.2.1
    obtain ⟨i,a,ha,b,_,V,hv,hab,hsub,hsep,hcontact⟩ :=
      hbar O hO c hc g h (C.S.defMap_subset (Nat.succ_pos _) one_pos hg hdO hs)
        (C.S.defMap_subset (Nat.succ_pos _) one_pos hh hdO hs) hs hgap
    obtain ⟨ht,htd⟩ := threshold C hE (hd i).1 (hd i).2.1 ha
    have haa : a ∈ Icc a b := left_mem_Icc.mpr hab.le
    refine ⟨V,hv,hsub,fun y ↦ e i (y,a),ht,htd,fun y hy ↦ hsep y hy a haa,?_⟩
    intro t htime heq
    have hp := Comparison.path_values C L htime.1
    have hu := hE.2 (hs (hsub htime.2))
    have hz : (C.Q t,C.ω t) ∈ A.visits V :=
      ⟨⟨⟨hp.1.1,hu,mem_univ _⟩,hu,hp.1.2⟩,htime.2,hp.1.2⟩
    have hneg := hcontact _ hz a haa (hp.2.symm.trans heq)
    exact (contact_derivative C L he ht ⟨htime.1,hs (hsub htime.2)⟩).trans_lt
      (hneg.1.trans_lt hneg.2)
  intro i
  obtain ⟨hc,hdef,hvc,hvm,_,hf,hdc,_,hdm⟩ := hd i
  have hμ : ∀ y ∈ E, ∀ u ∈ Icc 0 1, μ i (y,u) = primitive (f i) y u := fun _ _ _ _ ↦ rfl
  exact ⟨hc,hvc,hvm,WorkPrimitive.continuous hM hf hμ,hdc,
    fun _ hu ↦ threshold C hE hc hdef hu,
    fun y hy u hu ↦ (hinv i y hy u hu).2.2,hmono i,
    fun y hy a ha b hb hab ↦ sub_nonneg.mp
      (WorkPrimitive.increments hf hμ y hy a ha b hb hab).1,hdm,hunif i⟩

#print axioms work

end DefinableGradient.Polar.ExteriorOrder
