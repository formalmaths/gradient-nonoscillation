module

public import DefinableGradient.RowsPacket

/-! # From the selected pairs to all directional derivatives -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Rows
open OMinimal Formula Minimum

open Matrix WithLp
variable {m n q : ℕ+} {r : ℕ} {f : Point m × Point n → Point q}
  {θ : Point m × Point n → ℝ} {Z : Set (Point n)}
  {z : Fin r → Point m → Point n} {y : Point m}

/-- Lemma 3.10 (lem:rows), apply the chain rule to the l-th selected
pair and bound its directional derivative by that of the full packet. -/
theorem selected_bound (i : Fin q) (l : Fin r) (b : Point m)
    (hj : DifferentiableAt ℝ (packetMap f z) y) (hf : DifferentiableAt ℝ f (y, z l y))
    (ht : 1 ≤ θ (y, z l y)) (hz : ‖vertical f y (z l y)‖ ≤ θ (y, z l y)) :
    |row f θ i y (z l y) b| ≤ 2 * ‖fderiv ℝ (packetMap f z) y b‖ := by
  have he : extract l ∘ packetMap f z = item f (z l) :=
    funext (fun x ↦ extract_stack (fun j ↦ item f (z j) x) l)
  have hd := (extract l).hasFDerivAt.comp y hj.hasFDerivAt
  rw [he] at hd
  have h₁ := pair_bound (f := f) (g := z l) (w := item f (z l)) (fun _ ↦ rfl)
    hd.differentiableAt hf ht hz b
  have h₂ : ‖fderiv ℝ (item f (z l)) y b‖ ≤ ‖fderiv ℝ (packetMap f z) y b‖ := by
    rw [hd.fderiv]
    exact extract_bound _ _
  have hp := zero_lt_one.trans_le ht
  rw [row_apply hf,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans (h₁.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ zero_le_two) hp.le))

/-- Lemma 3.10 (lem:rows, eq:row-replacement), interpret the coefficients
back in the dual space and evaluate at b. -/
theorem evaluate {i : Fin r → Fin q} {u : Point n} {a : Fin q} (b : Point m)
    {c : Fin r → ℝ}
    (he : (∑ l, c l • vector f θ (i l) y (z l y)) = vector f θ a y u) :
    row f θ a y u b = ∑ l, c l * row f θ (i l) y (z l y) b := by
  have h := congrArg (fun v ↦ ⟪v,b⟫) he
  simp only [sum_inner,real_inner_smul_left] at h
  simp only [vector,← InnerProductSpace.toDual_apply_apply,
    LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

/-- Lemma 3.10 (lem:rows, eq:selected-rows), the triangle inequality
for all rows and the final square-root dimension estimate. -/
theorem all_rows (i : Fin r → Fin q) (hr : r ≤ m.val)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (vectors f θ Z y)) = r)
    (hbd : Bornology.IsBounded (vectors f θ Z y)) (hz : ∀ l, z l y ∈ Z)
    (hvol : 0 < sSup (volume '' tuples (vectors f θ Z y) r) ∧
      sSup (volume '' tuples (vectors f θ Z y) r) ≤
        2 * volume (chosen f θ i y (fun l ↦ z l y)))
    (hf : ∀ u ∈ Z, DifferentiableAt ℝ f (y, u))
    (hθ : ∀ u ∈ Z, 1 ≤ θ (y, u) ∧ ‖vertical f y u‖ ≤ θ (y, u))
    (hj : DifferentiableAt ℝ (packetMap f z) y) {u} (hu : u ∈ Z) (b : Point m) :
    ‖horizontal f y u b‖ ≤ 4 * m.val * Real.sqrt q.val * θ (y, u) *
      ‖fderiv ℝ (packetMap f z) y b‖ := by
  let H := ‖fderiv ℝ (packetMap f z) y b‖
  have hn : 0 ≤ H := norm_nonneg _
  have ht := zero_lt_one.trans_le (hθ _ hu).1
  have ha := chosen_mem (y := y) f θ i hz
  obtain ⟨hpos,hmax⟩ := (half_iff hbd ha).mp hvol
  have bound (a : Fin q) : |horizontal f y u b a| ≤ θ (y, u) * (4 * m.val * H) := by
    have hx : vector f θ a y u ∈ vectors f θ Z y := ⟨_,⟨a,u,hu,rfl⟩,rfl⟩
    obtain ⟨c,hc,he⟩ := coefficients hspan ha hpos hmax hx
    have he' := evaluate (z := z) (i := i) (f := f) (θ := θ) (a := a) (y := y) (u := u)
      (c := c) b he
    rw [← inv_mul_le_iff₀ ht,← abs_of_pos (inv_pos.mpr ht),← abs_mul,← row_apply (hf u hu),he']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin r, 2 * (2 * H) := by
        apply Finset.sum_le_sum
        intro l _
        rw [abs_mul]
        have h := hθ _ (hz l)
        exact mul_le_mul (hc l) (selected_bound (i l) l b hj (hf _ (hz l)) h.1 h.2)
          (abs_nonneg _) zero_le_two
      _ = 4 * r * H := by simp; ring
      _ ≤ _ := by gcongr
  exact (FrameWeighted.column_bound _ (by positivity) bound).trans_eq (by unfold H; ring)

#print axioms selected_bound
#print axioms evaluate
#print axioms all_rows

end DefinableGradient.NormalChart.Rows
