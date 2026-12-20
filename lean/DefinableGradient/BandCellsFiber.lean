module

public import DefinableGradient.BandCellsEnds

/-! # Both limits and the signed identity along a band -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart

variable {S : OMinimal} {p m k n : ℕ+} {L : Set (Point p × Point m × ℝ)}
  {f : Point p × Point m × ℝ → Point n} {b : Point p × Point m × ℝ → Point k}

/-- Lemma 3.24 (lem:band-cells, eq:parameter-increments, eq:parameter-slice),
on each band the signs are the specified cylinder signs. Differentiability
of the initial k coordinates follows from that of f on this fiber. -/
theorem on_band (hkn : k.val ≤ n.val)
    (hb : ∀ z ∈ L, ∀ i, b z i = f z (Fin.castLE hkn i))
    (hbd : Bornology.IsBounded (b '' L)) {B : Set (Point p × Point m × ℝ)}
    (hL : B ⊆ L) (hP : ∀ ν, B ⊆ P L b ν ∨ Disjoint B (P L b ν))
    {t : Point p} {y : Point m} {a c : ℝ} (ha : a < c)
    (hB : ∀ x ∈ Ioo a c, (t, y, x) ∈ B)
    (hf : ∀ x ∈ Ioo a c, DifferentiableAt ℝ (fun E ↦ f (t, y, E)) x) :
    let g := fun x ↦ b (t, y, x)
    ∃ l h : Point k, Tendsto (fun x ↦ ‖g x - l‖) (𝓝[>] a) (𝓝 0) ∧
      Tendsto (fun x ↦ ‖g x - h‖) (𝓝[<] c) (𝓝 0) ∧
      ∀ x ∈ Ioo a c, ⟪epsilon B L b,deriv g x⟫ = ∑ i, |deriv (fun r ↦ g r i) x| := by
  have ho (x) (hx : x ∈ Ioo a c) : ∀ᶠ r in 𝓝 x, (t,y,r) ∈ L := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with r hr using hL (hB r hr)
  have hd (x) (hx : x ∈ Ioo a c) (i : Fin k) :
      DifferentiableAt ℝ (fun r ↦ b (t,y,r) i) x := by
    apply (differentiableAt_euclidean.mp (hf x hx) (Fin.castLE hkn i)).congr_of_eventuallyEq
    filter_upwards [ho x hx] with r hr using hb _ hr i
  apply vector_ends ha (epsilon_sign B)
  · apply hbd.subset
    rintro _ ⟨x,hx,rfl⟩
    exact mem_image_of_mem _ (hL (hB x hx))
  · exact fun x hx ↦ differentiableAt_euclidean.mpr (hd x hx)
  · exact fun x hx i ↦ signed i (hB x hx) (hP i) (ho x hx) (hd x hx i)

#print axioms on_band

end DefinableGradient.Levels.BandCells
