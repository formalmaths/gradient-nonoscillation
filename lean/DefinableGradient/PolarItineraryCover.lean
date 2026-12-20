module

public import DefinableGradient.PolarItineraryLocal

/-! # One angular cover and itinerary count for all tolerances -/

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

variable {D : Set ℝ} {m : ℕ+}

/-- Theorem 4.8 (nri:polar, eq:polar-cover and eq:polar-blocks).
Take a finite half-radius subcover of Δ. Use the largest local count
and half the smallest radius before choosing the tolerance. -/
theorem cover (hg : good C E ∈ C.exterior)
    (hl : ∀ v ∈ directions C E, ∃ B ∈ C.exterior, ∃ τ : ℝ, 0 < τ ∧ ∃ p : ℕ+,
      B ⊆ good C E ∧ ∀ I, IsBlock C.J I → I ⊆ B →
        sSup ((fun t ↦ ‖C.ω t - v‖) '' I) < τ →
        I ∈ PieceBlocks (d := dim C.m C.k) C.J C.x 𝓒 p) :
    ∃ D ∈ C.exterior, ∃ (m : ℕ+) (τ : ℝ), 0 < τ ∧
      ∃ (Y : Finset (directions C E)) (υ : directions C E → ℝ), Y.Nonempty ∧
      D ⊆ good C E ∧ (∀ v ∈ Y, 2 * τ ≤ υ v) ∧
      directions C E ⊆ ⋃ v ∈ Y, Metric.ball v.val (υ v / 2) ∧
      ∀ v ∈ Y, ∀ I, IsBlock C.J I → I ⊆ D →
        sSup ((fun t ↦ ‖C.ω t - v.val‖) '' I) < υ v →
        I ∈ PieceBlocks (d := dim C.m C.k) C.J C.x 𝓒 m := by
  classical
  obtain ⟨⟨w,hw⟩,_,hc,_⟩ := direction_data C hg
  choose B hB υ hυ p _ hp using fun v : directions C E ↦ hl v.val v.property
  have h : directions C E ⊆ ⋃ v : directions C E, Metric.ball v.val (υ v / 2) :=
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (half_pos (hυ _))⟩
  obtain ⟨Y,hY⟩ := hc.elim_finite_subcover _ (fun _ ↦ Metric.isOpen_ball) h
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hY hw)
  have hn : Y.Nonempty := ⟨z,(mem_iUnion.mp hz).choose⟩
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Y υ hn
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image Y p hn
  obtain ⟨F,hF,hg',hs⟩ := (exterior_original C).1.1.restrictFinite hg B hB Y
  refine ⟨F,hF,p b,υ a / 2,half_pos (hυ a),Y,υ,hn,hg',?_,hY,?_⟩
  · intro v hv
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact ha v hv
  intro v hv I hI hi ht
  obtain ⟨h₁,h₂,P,hP,hfin,hcard,hc',hm⟩ := hp v I hI (hi.trans (hs v hv)) ht
  exact ⟨h₁,h₂,P,hP,hfin,hcard.trans (hb v hv),hc',hm⟩

/-- Theorem 4.8 (nri:polar). Compactness of K puts all directions
on a common late set into the union of the half-radius balls. -/
theorem eventual_cover (hD : D ∈ C.exterior)
    (hs : D ⊆ good C E) {V : Set (Point C.k)} (ho : IsOpen V) (hc : directions C E ⊆ V) :
    ∃ B ∈ C.exterior, B ⊆ D ∧ C.ω '' B ⊆ V := by
  classical
  let F := fun B : C.exterior ↦ closure (C.ω '' (B.val ∩ good C E))
  have hd : Disjoint (unitSet C \ V) (⋂ B, F B) :=
    disjoint_left.mpr fun _ hx h ↦ hx.2 (hc h)
  obtain ⟨s,h⟩ := ((unit_data C).2.1.diff ho).elim_finite_subfamily_closed F
    (fun _ ↦ isClosed_closure) hd
  obtain ⟨B,hB,hsub,hf⟩ := (exterior_original C).1.1.restrictFinite hD
    (fun b : C.exterior ↦ b.val) (fun b ↦ b.property) s
  refine ⟨B,hB,hsub,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  by_contra hn
  have ht' := hs (hsub ht)
  apply disjoint_left.mp h (show C.ω t ∈ unitSet C \ V from
    ⟨(Comparison.direction C ht'.1.1).2.2,hn⟩)
  exact mem_iInter₂.mpr fun b hb ↦ subset_closure (mem_image_of_mem _ ⟨hf b hb ht,ht'⟩)

#print axioms cover
#print axioms eventual_cover

end DefinableGradient.Polar.Height
