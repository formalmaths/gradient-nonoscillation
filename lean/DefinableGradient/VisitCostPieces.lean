module

public import DefinableGradient.VisitCostSigns

/-! # From exceptional points to convex time pieces -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.Cost
open Matrix OMinimal Formula Minimum Time NormalChart Blocks ScalarCounts

variable (C : Width) {p : ℕ+} {K c R τ s t : ℝ} {O H : Set ℝ}
  {z : ℝ → Point C.k} {j : ℝ → Point p} {α : Point p} {W : ℝ → ℝ}
  {f : Point (dim C.m C.k) → Point p}

/-- Lemma 3.37 (nri:debit, eq:s3-sign-pieces). Instantiate 3.35 with
the actual coordinate functions of x and vertical profile. -/
theorem sign_pieces (hp : previous C) (hK : 1 ≤ K) (hH : H ⊆ C.𝓙)
    (hu : ∀ t ∈ H, ‖profile C t‖ ≤ K) (hf : C.S.DefMap univ f) :
    ∃ Γ ⊆ Metric.closedBall (0 : Point C.k) K, Γ.Finite ∧
    ∀ w ∈ Metric.closedBall (0 : Point C.k) K \ Γ,
      ∃ U ∈ C.𝓓, ∃ l : ℕ+, ∃ θ : ℝ, 0 < θ ∧ ∀ s ∈ H, ∀ t ∈ H, s ≤ t →
      Icc s t ⊆ U ∩ H → sSup ((fun r ↦ ‖profile C r - w‖) '' Icc s t) < θ →
      Icc s t ∈ PieceBlocks C.J C.x (cells f) l := by
  obtain ⟨hk,r,hr,hrk,hrank⟩ := hp
  obtain ⟨hpart,hfinite,hdef⟩ := partition hf
  let b := fun t ↦ fstCoord C.m C.k.val (C.x t)
  let ζ := fun t ↦ last C.m C.k.val (C.x t)
  let v := fun t ↦ (C.a (b t))⁻¹ • (ζ t - C.h (b t))
  have hv (t) (ht : t ∈ C.J ∩ b ⁻¹' C.U) : C.a (b t) • v t = ζ t - C.h (b t) :=
    smul_inv_smul₀ (C.width.2.1 _ ht.2).ne' _
  obtain ⟨_,Γ,hΓ,hg,_,_,h⟩ := finite_exceptional_original C hk r hr hrk hrank K hK
    _ hpart hfinite hdef b ζ (fun t _ ↦ split_coords _) v hv
  refine ⟨Γ,hΓ,hg,?_⟩
  intro w hw
  obtain ⟨U,hU,l,θ,hθ,hl⟩ := h w hw
  refine ⟨U,hU,l,θ,hθ,?_⟩
  intro s hs t ht hst hsub hsup
  have hj := hH.trans (C.time.domain C.visits.1)
  refine hl _ ⟨s,hj hs,t,hj ht,hst,rfl⟩ ?_ hsup
  intro r hr
  obtain ⟨hrU,hrH⟩ := hsub hr
  refine ⟨hrU,hH hrH,?_⟩
  exact (Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le (hu _ hrH)))

/-- Lemma 3.37 (nri:debit, eq:s3-sign-integral). On each nonempty convex
time piece every coordinate derivative has its prescribed fixed sign. -/
theorem time_partition {l : ℕ+} (hj : ∀ t ∈ O, deriv j t = f (C.x t))
    (ho : Icc s t ⊆ O) (hI : Icc s t ∈ PieceBlocks C.J C.x (cells f) l) :
    ∃ P ∈ Blocks.Part (Icc s t), P.Finite ∧ P.ncard ≤ l.val ∧ ∀ Z ∈ P, Convex ℝ Z ∧
      ∀ i : Fin p, ∃ a : SignValue, ∀ b ∈ Z, Real.sign (deriv j b i) = a.val := by
  obtain ⟨_,_,P,hP,hfin,hcard,hc,hm⟩ := hI
  refine ⟨P,hP,hfin,hcard,?_⟩
  intro Z hZ
  obtain ⟨_,⟨v,_,rfl⟩,hz⟩ := hm _ hZ
  refine ⟨hc _ hZ,fun i ↦ ⟨v i,?_⟩⟩
  intro b hb
  rw [hj b (ho ((hP.1 Z hZ).1 hb))]
  have h : vector f (C.x b) = v := hz (mem_image_of_mem _ hb)
  exact congrArg Subtype.val (congrFun h i)

#print axioms sign_pieces
#print axioms time_partition

end DefinableGradient.Visits.Cost
