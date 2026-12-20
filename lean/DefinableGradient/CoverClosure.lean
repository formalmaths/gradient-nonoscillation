module

public import DefinableGradient.CoverProjection
public import DefinableGradient.Avoidance

/-! # Extension of the inverse projection estimate to closures -/

@[expose] public section
noncomputable section
open Set WithLp
namespace DefinableGradient.Cover

variable {S : OMinimal} {m j : ℕ} {hj : j < m} {E F : Set (Point m)}

/-- Lemma 2.37 (pre:cover). A family covering a set also covers any subset. -/
theorem ProjectionPieces.mono (hp : ProjectionPieces S hj E) (hs : F ⊆ E) :
    ProjectionPieces S hj F := by
  obtain ⟨P,hP,hc,hd⟩ := hp
  exact ⟨P,hP,fun x hx ↦ hc x (hs hx),hd⟩

/-- Lemma 2.37 (pre:cover). Two finite families combine without
changing their projection estimates. -/
theorem ProjectionPieces.union (hp : ProjectionPieces S hj E) (hq : ProjectionPieces S hj F) :
    ProjectionPieces S hj (E ∪ F) := by
  obtain ⟨P,hP,hc,hd⟩ := hp
  obtain ⟨Q,hQ,hc',hd'⟩ := hq
  refine ⟨P ∪ Q,hP.union hQ,?_,fun W hw ↦ hw.elim (hd W) (hd' W)⟩
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨W,hw,hxW⟩ := hc x hx
    exact ⟨W,Or.inl hw,hxW⟩
  · obtain ⟨W,hw,hxW⟩ := hc' x hx
    exact ⟨W,Or.inr hw,hxW⟩

/-- Lemma 2.37 (pre:cover). A closed test on differences
passes from a piece to its closure. -/
theorem difference_closure {X : Type*} [NormedAddCommGroup X] {T : Set X}
    {f : X → ℝ} (hf : Continuous f)
    (h : ∀ x ∈ T, ∀ y ∈ T, ‖x - y‖ ≤ f (x - y)) :
    ∀ x ∈ closure T, ∀ y ∈ closure T, ‖x - y‖ ≤ f (x - y) := by
  intro x hx y hy
  have h₁ (v : X) (hv : v ∈ T) : ‖x - v‖ ≤ f (x - v) := by
    have hd : Continuous (fun u : X ↦ u - v) := continuous_id.sub continuous_const
    exact closure_minimal (fun u hu ↦ h u hu v hv) (isClosed_le hd.norm (hf.comp hd)) hx
  have hd : Continuous (fun v : X ↦ x - v) := continuous_const.sub continuous_id
  exact closure_minimal (fun v hv ↦ h₁ v hv) (isClosed_le hd.norm (hf.comp hd)) hy

#print axioms difference_closure

/-- Lemma 2.37 (pre:cover). The pairwise inverse Lipschitz estimate
is a closed condition on the product of two copies of the piece. -/
theorem projection_bound_closure (hj : j < m) (U : Point m ≃ₗᵢ[ℝ] Point m) (L : ℝ)
    (h : ∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ ≤ L *
      ‖toLp 2 (fun i : Fin j ↦ (U (x - y)) (i.castLE hj.le))‖) :
    ∀ x ∈ closure E, ∀ y ∈ closure E, ‖x - y‖ ≤ L *
      ‖toLp 2 (fun i : Fin j ↦ (U (x - y)) (i.castLE hj.le))‖ := by
  let p (z : Point m) := toLp 2 (fun i : Fin j ↦ (U z) (i.castLE hj.le))
  have hp : Continuous p := by
    have hpi : Continuous (fun z : Point m ↦ fun i : Fin j ↦ (U z) (i.castLE hj.le)) :=
      continuous_pi fun i ↦
        (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) (i.castLE hj.le)).comp U.continuous
    exact (PiLp.continuous_toLp 2 (fun _ : Fin j ↦ ℝ)).comp hpi
  exact difference_closure (hp.norm.const_mul L) h

/-- Lemma 2.37 (pre:cover). Closure preserves a finite projection cover.
Each closed piece has the original orthogonal transformation and constant. -/
theorem ProjectionPieces.closure (hp : ProjectionPieces S hj E) :
    ProjectionPieces S hj (closure E) := by
  obtain ⟨P,hP,hc,hd⟩ := hp
  refine ⟨_root_.closure '' P,hP.image _,?_,?_⟩
  · have hsub : E ⊆ ⋃₀ P := hc
    have h := closure_mono hsub
    rw [hP.closure_sUnion, ← sUnion_image] at h
    exact h
  · rintro _ ⟨W,hw,rfl⟩
    obtain ⟨hW,U,L,hL,h⟩ := hd W hw
    exact ⟨OMinimal.closure_def hW,U,L,hL,projection_bound_closure hj U L h⟩

#print axioms ProjectionPieces.mono
#print axioms ProjectionPieces.union
#print axioms projection_bound_closure
#print axioms ProjectionPieces.closure

end DefinableGradient.Cover
