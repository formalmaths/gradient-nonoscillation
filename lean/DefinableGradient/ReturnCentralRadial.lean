module

public import DefinableGradient.ReturnLegs
public import DefinableGradient.DiskRowsOriginal
public import DefinableGradient.CapSeparateOriginal

/-! # The radial coordinate map on the cylinder -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Central
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open WithLp
variable (C : Anchored) {E : Set (Point C.m)}
  {O : Set (Point C.m × ℝ)} {ρ : ℝ}
  {F H : (Point C.m × ℝ) × ℝ → ℝ}
local notation "T₀" => (Ioo (0 : ℝ) ρ)

/-- Lemma 6.4 (nri:central, eq:central-domain).
The radial coordinate map on E × I uses the foot on the whole axis. -/
theorem radial_regular (hw : E ⊆ C.W) : ContDiffOn ℝ 2 C.ζ (E ×ˢ C.I) := by
  have hm : MapsTo (fun z : Point C.m × ℝ ↦ (z.1,z.2 • C.e)) (E ×ˢ C.I) (C.W ×ˢ C.D) :=
    fun _ h ↦ ⟨hw h.1,DiskRows.in_disk C h.2⟩
  have ha := (C.width.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp contDiffOn_fst
    (show MapsTo Prod.fst (E ×ˢ C.I) C.U from fun _ h ↦ C.baseW.1.1 (hw h.1))
  have hb := C.foot.1.comp (contDiffOn_fst.prodMk (contDiffOn_snd.smul contDiffOn_const)) hm
  exact (hb.prodMk (ha.mul contDiffOn_snd)).congr fun z hz ↦ C.radial.2 z.1 (hw hz.1) z.2 hz.2

/-- Lemma 6.4 (nri:central, eq:central-domain).
Substitute the radial coordinates into the graph of the foot and
the width. This tests the radial map including its exact domain. -/
theorem radial_test (hd : C.S.DefSet E) (hw : E ⊆ C.W)
    {n : ℕ} (hn : 0 < n) {x y : Point n → Point C.m} {r t : Point n → ℝ}
    (hx : Tuple x) (hr : Term r) (hy : Tuple y) (ht : Term t) :
    Test C.S (fun z ↦ (x z,r z) ∈ E ×ˢ C.I ∧ (y z,t z) = C.ζ (x z,r z)) := by
  have hm := C.positiveDim
  have hI : Convex ℝ C.I := by rw [C.interval]; exact convex_Ioo _ _
  have hb : Tuple (fun z ↦ r z • C.e) := fun i ↦ hr.mul (Formula.const (C.e i))
  have h := graph (Rows.packed_def C.foot.2.2) hn (Nat.add_pos_left hm _) (hx.cat hb) hy
  simp only [Rows.packed,Rows.joint,mem_preimage,Function.comp_apply,unpack_cat] at h
  have hu := exists_real hn (P := fun z a ↦
    (x z ∈ C.U ∧ a = C.a (x z)) ∧ t z = a * r z)
    ((scalar C.width.2.2 (Nat.succ_pos _) hm (hx.lift 1) (second n 1 0)).conj
      ((ht.lift 1).eq ((second n 1 0).mul (hr.lift 1)) C.S))
  apply iff_test (((hx.mem hn hm hd).conj (hr.inSet C.S hI)).conj (h.conj hu))
  intro z
  constructor
  · rintro ⟨⟨he,hi⟩,⟨_,heq⟩,_,⟨_,rfl⟩,he'⟩
    exact ⟨⟨he,hi⟩,(Prod.ext heq he').trans (C.radial.2 _ (hw he) _ hi).symm⟩
  · rintro ⟨⟨he,hi⟩,heq⟩
    rw [C.radial.2 _ (hw he) _ hi] at heq
    exact ⟨⟨he,hi⟩,⟨⟨hw he,DiskRows.in_disk C hi⟩,congrArg Prod.fst heq⟩,
      _,⟨C.baseW.1.1 (hw he),rfl⟩,congrArg Prod.snd heq⟩

#print axioms radial_regular
#print axioms radial_test

end DefinableGradient.Return.Central
