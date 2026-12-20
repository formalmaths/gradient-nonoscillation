module

public import DefinableGradient.LevelChoiceProjection

/-! # The exact derivative triples on a fixed level -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.Choice
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Level) {n : ℕ}

/-- Lemma 3.21 (lem:level-choice), equations for the exact values
before passing to the fixed-level closure. -/
theorem data_iff {y : Point C.m} {u : Point C.k} (h : (y, u) ∈ C.DK)
    (p : Point C.k × Point C.m × Point C.k) :
    let g := gradient (C.H ∘ unpack C.m C.k) (concatenate y u)
    (p.1 = u ∧ p.2.1 = fstCoord C.m C.k g ∧ u ∈ C.K ∧
      C.a y • p.2.2 = toEuclideanLin (C.proj u) (last C.m C.k g)) ↔
        p = C.data (y, u) := by
  have hd := h
  rw [C.restricted] at hd
  have ha := C.width.2.1 y hd.2.1
  obtain ⟨hg,hg'⟩ := energy_split C hd.1
  obtain ⟨hq,hA⟩ := C.derivatives _ h
  dsimp only at hq hA ⊢
  rw [C.triple _ h,hq,hA,hg,hg']
  constructor
  · rintro ⟨hu,hb,_,hc⟩
    exact Prod.ext hu (Prod.ext hb (by rw [← hc,inv_smul_smul₀ ha.ne']))
  · rintro rfl
    exact ⟨rfl,rfl,hd.2.2,smul_inv_smul₀ ha.ne' _⟩

/-- Lemma 3.21 (lem:level-choice, eq:fixed-level-closure), graph of
the exact data at the specified base and energy. -/
theorem data_test {y : Point n → Point C.m} {u : Point n → Point C.k}
    {p : Point n → Point (size C)} {r : Point n → ℝ}
    (hn : 0 < n) (hy : Tuple y) (hu : Tuple u) (hp : Tuple p) (hr : Term r) :
    Test C.S (fun i ↦ ((y i, u i) ∈ C.DK ∧ C.H (y i, u i) = r i) ∧
      coordinates C.m C.k (p i) = C.data (y i, u i)) := by
  let d := C.m.val + C.k.val
  have hd : 0 < d := Nat.add_pos_left C.m.pos _
  have ht : Test C.S (fun i ↦ ∃ g : Point d, ∃ a : ℝ,
      (concatenate (y i) (u i) ∈ Rows.packed C.D ∧
        g = gradient (C.H ∘ unpack C.m C.k) (concatenate (y i) (u i))) ∧
      (y i ∈ C.U ∧ a = C.a (y i)) ∧
      (let b := coordinates C.m C.k (p i)
       b.1 = u i ∧ b.2.1 = fstCoord C.m C.k g ∧ u i ∈ C.K ∧
        a • b.2.2 = toEuclideanLin (C.proj (u i)) (last C.m C.k g))) := by
    apply exists_point hn hd
    apply exists_real (Nat.add_pos_left hn _)
    exact (graph (energy_def C).2 (Nat.succ_pos _) hd (((hy.cat hu).lift d).lift 1)
      ((second n d).lift 1)).conj
      ((scalar C.width.2.2 (Nat.succ_pos _) C.m.pos ((hy.lift d).lift 1)
        (second _ 1 0)).conj
        (derivative_test C (Nat.succ_pos _) ((hu.lift d).lift 1)
          ((hp.lift d).lift 1) ((second n d).lift 1) (second _ 1 0)))
  apply iff_test ((level_test C hn hy hu hr).conj ht)
  intro i
  apply and_congr_right
  intro hi
  have he := data_iff C hi.1 (coordinates C.m C.k (p i))
  dsimp only at he
  rw [← he]
  constructor
  · rintro ⟨_,_,⟨_,rfl⟩,⟨_,rfl⟩,hh⟩
    exact hh
  · intro hh
    have hw := hi.1
    rw [C.restricted] at hw
    exact ⟨_,_,⟨by simpa only [Rows.packed,mem_preimage,unpack_cat] using hw.1,rfl⟩,
      ⟨hw.2.1,rfl⟩,hh⟩

#print axioms data_iff
#print axioms data_test

end DefinableGradient.Levels.Choice
