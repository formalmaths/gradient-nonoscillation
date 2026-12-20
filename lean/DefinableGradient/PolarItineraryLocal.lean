module

public import DefinableGradient.PolarItineraryClearance

/-! # The rank bound and local counts of convex pieces -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Height
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open FrameRows ExteriorOrder

variable (C : Excursions.Data) {t : ℝ} {y : Point C.m}

open FrameCalc FrameSmooth
variable {Ξ : Mat C.k} {S : Matrix (Fin C.k) (Fin C.m) ℝ}

variable {E : Set (Point (C.m + 1))} {τ : ℝ}

variable {φ : ℝ → Point (C.m + 1)}

variable {p : ℕ+} {l : Point (C.m + 1) → Point p}

variable {𝓐 𝓒 : Set (Set (Point (dim C.m C.k)))}
  {f : Point (dim C.m C.k) → Point p}

variable {v : Point C.k}

variable {G : Set (Set ℝ)}

/-- Theorem 4.8 (nri:polar, eq:polar-local). For ϖ in Δ the
shifted reference has dimension d−(k−1), so apply the rank bound. -/
theorem bounded (hg : good C E ∈ C.exterior) (hv : v ∈ directions C E)
    (hl : ∀ u, ‖u‖ ≤ C.H * ‖C.M 0‖ * ‖toEuclideanLin Ξ u‖)
    (hr : ∀ τ : ℝ, 0 < τ → ∃ B ∈ C.exterior, B ⊆ good C E ∧ ∀ t ∈ B,
      ‖C.h (base C t) - C.h (C.B t) -
      toEuclideanLin (jacobian C.h (C.B t)) (base C t - C.B t)‖ ≤ 2 * τ * C.H * C.ρ t ∧
      ‖normalized C t - toEuclideanLin Ξ (C.ω t)‖ ≤ (2 * C.H + 1) * τ)
    (hm : MapsTo φ C.J (smallDomain C))
    (hφ : ∀ t ∈ good C E, φ t = concatenate (base C t) (singletonCoord (C.ρ t)))
    {A : Set (Point (dim C.m C.k))} (ha : C.S.DefSet A) :
    ¬ UnboundedAlternation C.J (focused C E v) C.x A := by
  obtain ⟨ht,hi,hw⟩ := focus C hg hv
  have h₀ : ‖v‖ = 1 := (direction_data C hg).2.1 hv
  have hn : 0 < ‖toEuclideanLin Ξ v‖ := by
    by_contra! h
    have hh := hl v
    rw [norm_le_zero_iff.mp h,norm_zero,mul_zero,h₀] at hh
    exact one_pos.not_ge hh
  obtain ⟨hinj,hLip⟩ := gamma_inverse C hn
  obtain ⟨hc,hwall⟩ := type_and_walls C (ball_test C hg hφ)
  obtain ⟨hcomp,hzero,hclear⟩ := cleared C ht hi hc hwall (relative C hφ hr ht hi hw)
  have hrank := C.rank (focused C E v) A ha
  have hdim : (dim C.m C.k).val - C.j.val = C.m + 1 := by
    change C.m + C.k.val - C.j.val = C.m + 1
    have := C.prev
    omega
  rw [hdim] at hrank
  let w := toEuclideanLin Ξ v
  have href : ReferenceData C.S (d := dim C.m C.k) C.J C.x (focused C E v)
      (smallDomain C) (gamma C w) φ (error C φ w) :=
    ⟨ht,(small C).1.2.1,gamma_bounded C w,hinj,gamma_def C w,hLip,hm,hcomp,
      fun _ _ ↦ norm_nonneg _,hclear,hzero,
      ht.upward ht.self_mem (fun _ h ↦ ⟨h,le_rfl⟩) (sep_subset _ _)⟩
  obtain ⟨D,hD,M,hM⟩ := hrank _ _ _ _ href
  intro halt
  obtain ⟨I,hI,hs,hc'⟩ := halt D hD (M.val+1) (Nat.succ_pos _)
  exact Nat.not_succ_le_self M.val (hM ⟨M.val+1,Nat.succ_pos _⟩ I hI hs hc')

/-- Theorem 4.8 (nri:polar, eq:polar-local). Use Corollary 2.23
on the refined time filter, then unpack a basic neighborhood. -/
theorem local_pieces (hE : E ∈ family C) (ha : 𝓒 ∈ Blocks.Part univ)
    (hfin : 𝓒.Finite) (hd : ∀ A ∈ 𝓒, C.S.DefSet A) :
    good C E ∈ C.exterior ∧ ∀ v ∈ directions C E, ∃ B ∈ C.exterior, ∃ τ : ℝ, 0 < τ ∧ ∃ p : ℕ+,
      B ⊆ good C E ∧ ∀ I, IsBlock C.J I → I ⊆ B →
        sSup ((fun t ↦ ‖C.ω t - v‖) '' I) < τ →
        I ∈ PieceBlocks (d := dim C.m C.k) C.J C.x 𝓒 p := by
  obtain ⟨Ξ,S,hflat⟩ := flat C
  have hl := lower_limit C hflat
  obtain ⟨hg,hr⟩ := remainder C hE hflat
  obtain ⟨φ,hm,hφ⟩ := shifted C hE
  refine ⟨hg,?_⟩
  intro v hv
  have hn : ‖v‖ = 1 := (direction_data C hg).2.1 hv
  have ht := (focus C hg hv).1
  obtain ⟨G,⟨_,B,hB,τ,hτ,hsub⟩,p,hp⟩ :=
    block_partition (dim C.m C.k) C.J C.x _ ht 𝓒 ha hfin
      (fun A hA ↦ bounded C hg hv hl hr hm hφ (hd A hA))
  have hf := (exterior_original C).1.1
  refine ⟨_,hf.inter hB hg,τ,hτ,p,inter_subset_right,?_⟩
  intro I hI hi hs
  have hb : BddAbove ((fun t ↦ ‖C.ω t - v‖) '' I) := by
    refine ⟨2,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    exact (norm_sub_le _ _).trans (by rw [(Comparison.direction C (hi hb).2.1.1).2.2,hn]; norm_num)
  have hG : I ⊆ G := fun b h ↦ hsub ⟨(hi h).1,(hi h).2,
    (le_csSup hb (mem_image_of_mem _ h)).trans_lt hs⟩
  obtain ⟨P,hP,hf',hc,h⟩ := hp I hI hG
  exact ⟨hI,hi.trans (inter_subset_right.trans (hf.domain hg)),
    P,hP,hf',hc,fun _ h' ↦ (h _ h').1,fun _ h' ↦ (h _ h').2⟩

#print axioms bounded
#print axioms local_pieces

end DefinableGradient.Polar.Height
