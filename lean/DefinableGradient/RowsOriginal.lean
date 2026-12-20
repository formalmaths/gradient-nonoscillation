module

public import DefinableGradient.RowsAction

/-! # Selection of differential rows -/

@[expose] public section
noncomputable section
open Set
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Rows

/-- Lemma 3.10 (lem:rows), selection of differential rows. -/
theorem differential_rows_original : DifferentialRowsStatement := by
  intro S m n q U 𝓣 hT Z _ hb _ D _ ho _ hd f hc hf hfb θ ht hθ
  have hθ' : ∀ y ∈ U, ∀ z ∈ Z, 1 ≤ θ (y, z) ∧ ‖Rows.vertical f y z‖ ≤ θ (y, z) := hθ
  obtain ⟨V,hV,r,hr,_,hs⟩ := rank_stratum hT hb ho hd hc hf hfb ht hθ'
  have hv := vector_map m.pos q.pos ho hd hc hf ht (fun y hy z hz ↦ (hθ y hy z hz).1)
  obtain ⟨W,hW,hWV,i,z,hz,hvol⟩ := choose_rows hT hV n.pos hv hs
  obtain ⟨A,hA,hAW,hopen,_,hz',hp,hj⟩ := packet_data hT hW hb hd hf hfb hz
  refine ⟨A,hA,hopen,Rows.length r (n.val + q.val),packetMap f z,hp.1,hp.2.2,hj,?_⟩
  intro y hy u hu b
  have hyU := (hT.members _ hA).1 hy
  have hdf (v) (hv : v ∈ Z) : DifferentiableAt ℝ f (y, v) :=
    (hc.contDiffAt (ho.mem_nhds (hd ⟨hyU,hv⟩))).differentiableAt one_ne_zero
  obtain ⟨hbound,hspan⟩ := hs y (hWV (hAW hy))
  have hdj := (hj.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by norm_num)
  exact all_rows (z := z) i hr hspan hbound (fun l ↦ (hz' l).2.1 hy)
    (hvol y (hAW hy)) hdf (hθ' y hyU) hdj hu b

#print axioms differential_rows_original

end DefinableGradient.NormalChart
