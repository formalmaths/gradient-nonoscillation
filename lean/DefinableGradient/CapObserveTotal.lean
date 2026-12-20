module

public import DefinableGradient.CapObservePairs

/-! # The full common observation and its derivative estimates -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Control
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.Choice WithLp
variable (B : Sections)
local notation "μ" => B.C.m + 1
local notation "κ" => B.C.k.val
local notation "ℓ" => (Subtype.mk μ (Nat.succ_pos _) : ℕ+)
local notation "κ₂" => (Subtype.mk (κ + κ) (Nat.add_pos_left B.C.k.pos _) : ℕ+)

/-- Lemma 5.8 (lem:cap-controls, eq:cap-observed). The Euclidean
norm divided by √ν is bounded by a largest absolute coordinate. -/
theorem max_coordinate {m n : ℕ+} {f : Point m → Point n} {y : Point m}
    (hf : DifferentiableAt ℝ f y) (v : Point m) :
    ∃ i, ‖fderiv ℝ f y v‖ ≤ Real.sqrt n.val * |fderiv ℝ (fun z ↦ f z i) y v| := by
  let L := fderiv ℝ f y v
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |L i|) Finset.univ_nonempty
  have he : fderiv ℝ (fun z ↦ f z i) y v = L i :=
    DFunLike.congr_fun (((EuclideanSpace.proj i : Point n →L[ℝ] ℝ).hasFDerivAt.comp y
      hf.hasFDerivAt).fderiv) v
  exact ⟨i,he.symm ▸ FrameWeighted.column_bound L (abs_nonneg _) (fun j ↦ hi j (Finset.mem_univ _))⟩

/-- Lemma 5.8 (lem:cap-controls, eq:cap-observations, eq:cap-observed).
Assemble the six blocks, including the common scaling by √ν. Keep the
realizing pairs and the pointwise control for every admissible pair. -/
theorem observation :
    ∃ V ∈ B.C.polarFamily, IsOpen V ∧ V ⊆ B.O ∧
    ∃ (p n : ℕ+) (j : Point μ → Point n) (r : ℕ) (γ : Fin r → Point μ → Point (κ + κ)),
      n.val = (B.C.m + κ) * κ + (μ) + p.val + 2 * κ + B.I.ncard + 2 * κ * r ∧
      Packet (m := ℓ) (p := n) B.C.S V j ∧
      (∀ y ∈ V, ∀ x, pairs B y x → ∀ v : Point μ,
        |⟪delta B y x,v⟫| ≤ 2 * mass B y x * ∑ i, ‖fderiv ℝ (γ i) y v‖) ∧
      ∀ y ∈ V, ∀ s ∈ Ioo 0 B.radius, ∀ v : Point μ, ∃ i,
        max (B.Γ y s v) (2 * B.C.H * ∑ l, ‖fderiv ℝ (γ l) y v‖) ≤
          (Real.sqrt n.val)⁻¹ * ‖fderiv ℝ j y v‖ ∧
        (Real.sqrt n.val)⁻¹ * ‖fderiv ℝ j y v‖ ≤ |fderiv ℝ (fun z ↦ j z i) y v| := by
  obtain ⟨r,hr,G,hg,ho,hs,γ,hγ,he⟩ := pair_estimate B
  obtain ⟨V,hv,hvo,hvs,p,φ,hb,hd,hc,hφ⟩ := band_rows B hg ho hs
  have hu := hvs.trans hs
  obtain ⟨q,f,hq,hf,h₁⟩ := first_blocks B (p := p) hv hvo hu ⟨hb,hd,hc⟩ hφ
  obtain ⟨d,g,hd',hg',h₂⟩ := gamma_blocks B (q := q) hv hvo hu hf h₁
  obtain ⟨n,u,hn,hu',h₃⟩ := pair_blocks B (q := d) hv hvo hg' hr hvs γ hγ
  have hn' : 0 < Real.sqrt n.val := Real.sqrt_pos.mpr (by exact_mod_cast n.pos)
  obtain ⟨hj,h₄⟩ := scale_block (p := n) hvo hu' hn'.le
  let j := fun y ↦ Real.sqrt n.val • u y
  refine ⟨V,hv,hvo,hu,p,n,j,r,γ,by rw [hn,hd',hq],⟨hj.1,hj.2.2,hj.2.1⟩,
    fun y hy ↦ he y (hvs hy),?_⟩
  intro y hy s ht v
  have hn₁ : DifferentiableAt ℝ j y :=
    (hj.2.2.contDiffAt (hvo.mem_nhds hy)).differentiableAt one_ne_zero
  obtain ⟨i,hi⟩ := max_coordinate (m := ℓ) (n := n) hn₁ v
  refine ⟨i,?_,(inv_mul_le_iff₀ hn').mpr hi⟩
  have eq : ‖fderiv ℝ j y v‖ = Real.sqrt n.val * ‖fderiv ℝ u y v‖ := h₄ y hy v
  rw [eq,inv_mul_cancel_left₀ hn'.ne']
  exact max_le ((h₂ y hy s ht v).trans (h₃ y hy v).1) (h₃ y hy v).2

#print axioms max_coordinate
#print axioms observation

end DefinableGradient.Bands.Control
