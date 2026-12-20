module

public import DefinableGradient.Return
public import DefinableGradient.GenericLine
import Mathlib.Tactic.Linarith

/-! # Lemma 6.3 (nri:centralmeasure), definability of the two partial derivative tests -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.Central
open OMinimal Formula Minimum MeasureTheory

variable {𝓢 : OMinimal} {n N : ℕ+} {ρ γ α β : ℝ} {I J D S h M DE DR B}

/-- Lemma 6.3 (nri:centralmeasure), invert the domain coordinate map. -/
theorem decode_coords (z : ℝ × ℝ) : (coords z 0, coords z 1) = z := by
  rfl

#print axioms decode_coords

/-- Lemma 6.3 (nri:centralmeasure), definability of a graph test for
the partial derivatives in the energy and radial directions. -/
theorem partial_test (H : CentralData 𝓢 n N ρ γ α β I J D S h M DE DR B)
    {k : ℕ} (hk : 0 < k) {r e a b : Point k → ℝ}
    (hr : Term r) (he : Term e) (ha : Term a) (hb : Term b) :
    Test 𝓢 (fun x ↦ (r x, e x) ∈ D ∧
      a x = energy S (r x) (e x) ∧ b x = radial S (r x) (e x)) := by
  let d := fun z : Point 2 ↦ (z 0, z 1)
  let F := S ∘ d
  have decode (z) : d (coords z) = z := decode_coords z
  have enc (z : Point 2) : coords (d z) = z := by
    ext i
    fin_cases i <;> rfl
  have hc : Continuous d := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).prodMk
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have ho : IsOpen (coords '' D) := by
    have eq : coords '' D = d ⁻¹' D := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact (show d (coords w) ∈ D by rwa [decode])
      · exact fun hz ↦ ⟨d z,hz,enc z⟩
    rw [eq]
    exact H.openD.preimage hc
  have hf : 𝓢.DefScalar (coords '' D) F := by
    unfold OMinimal.DefScalar OMinimal.DefMap
    rw [image_image]
    simp only [Function.comp_apply,F,decode]
    exact H.defS
  have htuple : Tuple (fun x ↦ coords (r x, e x)) := hr.single.cat he.single
  have ht := (Generic.line_graph (by decide) ho hf (coords (0,1)) hk htuple ha).conj
    (Generic.line_graph (by decide) ho hf (coords (1,0)) hk htuple hb)
  apply iff_test ht
  intro x
  have mem : coords (r x, e x) ∈ coords '' D ↔ (r x, e x) ∈ D := by
    exact (Function.LeftInverse.injective (show Function.LeftInverse d coords from decode)
      |>.mem_set_image)
  have heq : (fun t : ℝ ↦ F (coords (r x, e x) + t • coords (0,1))) =
      fun t ↦ S (r x, e x + t) := by
    funext t
    change S (r x + t * 0, e x + t * 1) = _
    simp
  have hrq : (fun t : ℝ ↦ F (coords (r x, e x) + t • coords (1,0))) =
      fun t ↦ S (r x + t, e x) := by
    funext t
    change S (r x + t * 1, e x + t * 0) = _
    simp
  have derivs (hx : (r x, e x) ∈ D) :
      HasDerivAt (fun t ↦ S (r x, e x + t)) (energy S (r x) (e x)) (0 : ℝ) ∧
      HasDerivAt (fun t ↦ S (r x + t, e x)) (radial S (r x) (e x)) (0 : ℝ) := by
    have hd := (H.regular.differentiableOn one_ne_zero).differentiableAt (H.openD.mem_nhds hx)
    have hE : DifferentiableAt ℝ (fun t ↦ S (r x,t)) (e x) :=
      hd.comp _ ((differentiableAt_const _).prodMk differentiableAt_id)
    have hR : DifferentiableAt ℝ (fun t ↦ S (t,e x)) (r x) :=
      hd.comp (f := fun t ↦ (t, e x)) (r x) (differentiableAt_id.prodMk (differentiableAt_const _))
    have shift (f : ℝ → ℝ) (p : ℝ) (hf' : DifferentiableAt ℝ f p) :
        HasDerivAt (fun t ↦ f (p+t)) (deriv f p) (0 : ℝ) := by
      have h' : HasDerivAt f (deriv f p) (p + 0) := by simpa using hf'.hasDerivAt
      have hs := h'.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add p)
      rw [mul_one] at hs
      exact hs
    exact ⟨shift _ _ hE,shift _ _ hR⟩
  rw [heq,hrq,mem]
  constructor
  · rintro ⟨⟨hx,h₁⟩,_,h₂⟩
    exact ⟨hx,h₁.unique (derivs hx).1,h₂.unique (derivs hx).2⟩
  · rintro ⟨hx,h₁,h₂⟩
    rw [h₁,h₂]
    exact ⟨⟨hx,(derivs hx).1⟩,hx,(derivs hx).2⟩

#print axioms partial_test

end DefinableGradient.Return.Central
