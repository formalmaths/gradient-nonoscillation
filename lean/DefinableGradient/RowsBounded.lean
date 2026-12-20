module

public import DefinableGradient.RowsChain
public import DefinableGradient.Family

/-! # Excluding the unbounded row fibers -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Rows
open OMinimal Formula Minimum

variable {S : OMinimal} {m n q : ℕ+} {U : Set (Point m)} {Z : Set (Point n)}
  {D : Set (Point m × Point n)} {f : Point m × Point n → Point q}
  {θ : Point m × Point n → ℝ} {𝓣 : Set (Set (Point m))}

/-- Lemma 3.10 (lem:rows), the open regular set W is empty since
the lower bound 1/t cannot be bounded above by 2κ on an initial interval.
The dimension theorem then removes E from the complete family. -/
theorem bounded_base (hT : CompleteOpenFamily (m := m) S U 𝓣)
    (hb : Bornology.IsBounded Z) (ho : IsOpen D) (hd : U ×ˢ Z ⊆ D)
    (hc : ContDiffOn ℝ 1 f D) (hf : DefPairMap S D f)
    (hfb : Bornology.IsBounded (f '' (U ×ˢ Z)))
    (ht : DefPairMap S (U ×ˢ Z) (singletonCoord ∘ θ))
    (hθ : ∀ y ∈ U, ∀ z ∈ Z, 1 ≤ θ (y, z) ∧ ‖vertical f y z‖ ≤ θ (y, z)) :
    let E := exceptional f θ U Z
    S.DefSet E ∧ dimension E < (m.val : EReal) ∧ U \ E ∈ 𝓣 ∧
      ∀ y ∈ U \ E, Bornology.IsBounded (family f θ Z y) := by
  intro E
  obtain ⟨he,v,hv,hv'⟩ := witness m.pos n.pos q.pos hT.base hb ho hd hc hf ht
    (fun y hy z hz ↦ (hθ y hy z hz).1)
  have hi : interior E ⊆ U := fun _ hy ↦ (interior_subset hy).1
  obtain ⟨hbw,hw⟩ := pair_data n.pos hb hd hf hfb hi hv (fun _ hx ↦ (hv' _ hx).1)
  let k : ℕ+ := ⟨n.val + q.val,Nat.add_pos_left n.pos _⟩
  obtain ⟨W,hs,_,_,hsmall,hW⟩ := strip_derivative (k := k) (w := pair f v) m.pos
    isOpen_interior (S.interior_def he) hw hbw
  have hem : W = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨δ,hδ,κ,hκ,H⟩ := hW y hy
    obtain ⟨t,ht₀,ht'⟩ := exists_between (lt_min hδ.1 (inv_pos.mpr (mul_pos two_pos hκ)))
    have htδ := (lt_min_iff.mp ht').1
    obtain ⟨hw',hk⟩ := H t ⟨ht₀,htδ⟩
    have hstrip := strip_mem (hs hy) (show t ∈ Ioo (0 : ℝ) 1 from ⟨ht₀,htδ.trans hδ.2⟩)
    obtain ⟨hz,hl⟩ := hv' _ hstrip
    rw [last_concat,fstCoord_concat] at hl
    have hu := hi (hs hy)
    have hdf : DifferentiableAt ℝ f (y, v (concatenate y (singletonCoord t))) :=
      (hc.contDiffAt (ho.mem_nhds (hd ⟨hu,hz⟩))).differentiableAt one_ne_zero
    have ha := hθ y hu _ hz
    have h := row_unbounded (θ := θ) (v := v) (t := t) hdf hw' ha.1 ha.2 hl
    have hh := h.1.trans_le (h.2.trans (mul_le_mul_of_nonneg_left hk zero_le_two))
    have htκ : 2 * κ < t⁻¹ := (lt_inv_comm₀ (by positivity) ht₀).mpr (lt_min_iff.mp ht').2
    exact hh.not_ge htκ.le
  rw [hem,sdiff_empty] at hsmall
  have hiE := Boundary.small_interior (interior E) hsmall
  rw [interior_interior] at hiE
  have he' := Boundary.small_of_interior E hiE
  have hgood := (hT.choice E (fun _ hy ↦ hy.1) he).resolve_left
    (fun h ↦ he'.ne (hT.full E h))
  refine ⟨he,he',hgood,?_⟩
  exact fun _ hy ↦ of_not_not (fun h ↦ hy.2 ⟨hy.1,h⟩)

#print axioms bounded_base

end DefinableGradient.NormalChart.Rows
