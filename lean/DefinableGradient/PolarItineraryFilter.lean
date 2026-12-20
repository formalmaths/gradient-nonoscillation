module

public import DefinableGradient.PolarHeightPartition

/-! # The exterior filter near one angular cluster point -/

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

/-- Theorem 4.8 (nri:polar). Angular cluster set Δ on 𝔘. -/
def directions (E : Set (Point (C.m + 1))) :=
  ⋂ B : C.exterior, closure (C.ω '' (B.val ∩ good C E))

/-- Theorem 4.8 (nri:polar). Angular neighborhoods 𝒵 at ϖ. -/
def near (E : Set (Point (C.m + 1))) (v : Point C.k) (τ : ℝ) :=
  {t ∈ good C E | ‖C.ω t - v‖ < τ}

/-- Theorem 4.8 (nri:polar). The time filter 𝒢 for a fixed ϖ. -/
def focused (E : Set (Point (C.m + 1))) (v : Point C.k) : Set (Set ℝ) :=
  {G | G ⊆ C.J ∧ ∃ B ∈ C.exterior, ∃ τ : ℝ, 0 < τ ∧ B ∩ near C E v τ ⊆ G}

/-- Theorem 4.8 (nri:polar). Compactness and recurrence of directions
by Lemma 2.31, on the actual late set 𝔘. -/
theorem direction_data (hg : good C E ∈ C.exterior) :
    (directions C E).Nonempty ∧ directions C E ⊆ unitSet C ∧
    IsCompact (directions C E) ∧ ∀ v ∈ directions C E, ∀ τ : ℝ, 0 < τ →
      Recurrent C.J C.exterior (near C E v τ) := by
  have hk := (unit_data C).2.1
  have hm : MapsTo C.ω (good C E) (unitSet C) :=
    fun _ h ↦ (Comparison.direction C h.1.1).2.2
  obtain ⟨hn,hc,hr,_⟩ := compact_filter (q := C.k) (exterior_original C).1.1 hg C.ω
    (hk.isBounded.subset hm.image_subset) (directions C E) rfl
  refine ⟨hn,?_,hc,?_⟩
  · intro v hv
    exact closure_minimal ((image_mono inter_subset_right).trans hm.image_subset)
      hk.isClosed (mem_iInter.mp hv ⟨_,hg⟩)
  intro v hv τ hτ
  have he : near C E v τ = good C E ∩ C.ω ⁻¹' Metric.ball v τ := by
    ext t
    simp only [near,mem_ofPred_eq,mem_inter_iff,mem_preimage,Metric.mem_ball,dist_eq_norm]
  rw [he]
  exact hr _ Metric.isOpen_ball ⟨v,hv,Metric.mem_ball_self hτ⟩

/-- Theorem 4.8 (nri:polar). Recurrence gives properness and the
smaller radius gives closure under intersections. -/
theorem focus (hg : good C E ∈ C.exterior) (hv : v ∈ directions C E) :
    IsTimeFilter C.J (focused C E v) ∧ C.exterior ⊆ focused C E v ∧
    HasLimit (focused C E v) (good C E) C.ω v := by
  have ht := (exterior_original C).1.1
  have he : C.exterior ⊆ focused C E v :=
    fun B hb ↦ ⟨ht.domain hb,B,hb,1,one_pos,inter_subset_left⟩
  refine ⟨⟨ht.nonempty,ht.isOpen,ht.ordConnected,fun h ↦ h.1,?_,
    fun s hs ↦ he (ht.tail s hs),?_,?_⟩,he,?_⟩
  · rintro ⟨_,B,hB,τ,hτ,h⟩
    apply (direction_data C hg).2.2.2 v hv τ hτ
    exact ht.upward hB (fun _ hb ↦ ⟨ht.domain hB hb,fun hz ↦ h ⟨hb,hz⟩⟩) sdiff_subset
  · rintro A B ⟨hA,D,hD,s,hs,h⟩ ⟨_,F,hF,t,ht',h'⟩
    refine ⟨inter_subset_left.trans hA,_,ht.inter hD hF,min s t,lt_min hs ht',?_⟩
    rintro b ⟨⟨hd,hf⟩,hb,hb'⟩
    exact ⟨h ⟨hd,hb,(lt_min_iff.mp hb').1⟩,h' ⟨hf,hb,(lt_min_iff.mp hb').2⟩⟩
  · rintro A B ⟨_,D,hD,s,hs,h⟩ hsub hj
    exact ⟨hj,D,hD,s,hs,h.trans hsub⟩
  intro τ hτ
  exact ⟨(sep_subset _ _).trans (ht.domain hg),_,ht.self_mem,τ,hτ,inter_subset_right⟩

#print axioms directions
#print axioms near
#print axioms focused
#print axioms direction_data
#print axioms focus

end DefinableGradient.Polar.Height
