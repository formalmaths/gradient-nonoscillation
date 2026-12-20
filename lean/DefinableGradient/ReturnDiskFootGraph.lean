module

public import DefinableGradient.ReturnDiskFootData
import Mathlib.Tactic.Linarith

/-! # Lemma 6.5 (lem:return-work), definability of the observation on its full open domain -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.DiskWork
open Filter Topology MeasureTheory OMinimal Formula Minimum WithLp NormalChart

variable (C : Anchored) {W : Set (Point C.m)} {q : ℕ} {Z : Point C.m → Point q}
    {y : Point C.m} {R ε : ℝ}

open Levels Choice EnergyBands

/-- Lemma 6.5 (lem:return-work), the pair of graphs of the observation
and the ratio at a proposed foot. Test the ratio by cross multiplication. -/
theorem output_test (hd : C.S.DefMap W Z)
    {n : ℕ} (hn : 0 < n) {x y : Point n → Point C.m} {p : Point n → Point (q + 1)}
    (hx : Tuple x) (hy : Tuple y) (hp : Tuple p) :
    Test C.S (fun t ↦ (y t ∈ W ∧ fstCoord q 1 (p t) = Z (y t)) ∧
      ∃ a : ℝ, (y t ∈ C.U ∧ a = C.a (y t)) ∧
        (x t ∈ C.U ∧ last q 1 (p t) 0 * a = C.a (x t))) := by
  have hm := C.positiveDim
  have hu : Tuple (fun t ↦ fstCoord q 1 (p t)) := fun i ↦ hp (i.castAdd 1)
  have hr : Term (fun t ↦ last q 1 (p t) 0) := hp ((0 : Fin 1).natAdd q)
  refine (graph hd hn hm hy hu).conj ?_
  apply exists_real hn
  exact (scalar C.width.2.2 (Nat.succ_pos _) hm (hy.lift 1) (second n 1 0)).conj
    (scalar C.width.2.2 (Nat.succ_pos _) hm (hx.lift 1) ((hr.lift 1).mul (second n 1 0)))

#print axioms output_test

/-- Lemma 6.5 (lem:return-work), eq:return-extra-list. Quantify over
the intermediate foot, testing membership in the prescribed open set. -/
theorem extra_def (hW : W ∈ C.family) (hd : C.S.DefMap W Z) :
    DefProduct C.S (extraDomain C W) ∧ Cap.DefGraph C.S (extraDomain C W) (extra C Z) := by
  suffices h : C.S.DefMap (Cap.pair '' extraDomain C W) (extra C Z ∘ readPair) from
    ⟨C.S.domain h,graph_iff.mpr h⟩
  let m := C.m
  let n := m+1+(q + 1)
  let x := fun t ↦ readPair (fstCoord (m + 1) (q + 1) t)
  let p := last (m + 1) (q + 1)
  have hm := C.positiveDim
  have hn : 0 < n := Nat.succ_pos _
  have hx : Tuple (fun t ↦ (x t).1) := fun i ↦ first _ _ (i.castAdd 1)
  have hr : Term (fun t ↦ (x t).2) := first _ _ ((0 : Fin 1).natAdd m)
  have hI : Convex ℝ C.I := by rw [C.interval]; exact convex_Ioo _ _
  have h : Test C.S (fun t ↦ ∃ y : Point m,
      (((x t).1,(x t).2 • C.e) ∈ C.W ×ˢ C.D ∧ y = diskFoot C (x t)) ∧
      ((y ∈ W ∧ fstCoord q 1 (p t) = Z y) ∧
      ∃ a : ℝ, (y ∈ C.U ∧ a = C.a y) ∧
        ((x t).1 ∈ C.U ∧ last q 1 (p t) 0 * a = C.a (x t).1))) := by
    apply exists_point hn hm
    have hl := Nat.add_pos_left hn m
    have hb : Tuple (fun t ↦ (x t).2 • C.e) := fun i ↦ hr.mul (Formula.const (C.e i))
    have hf := graph (Rows.packed_def C.foot.2.2) hl (Nat.add_pos_left hm _)
      ((hx.cat hb).lift m) (second n m)
    simp only [Rows.packed,Rows.joint,mem_preimage,Function.comp_apply,unpack_cat] at hf
    exact hf.conj (output_test C hd hl (hx.lift m) (second n m)
      ((second (m + 1) (q + 1)).lift m))
  apply map_of_test
  apply iff_test ((hr.inSet C.S hI).conj h)
  intro t
  constructor
  · rintro ⟨hr',_,⟨hb,rfl⟩,⟨hw,hz⟩,_,⟨_,rfl⟩,_,ha⟩
    have hu : x t ∈ extraDomain C W := ⟨⟨hb.1,hr'⟩,hw⟩
    refine ⟨⟨_,hu,pair_read _⟩,?_⟩
    have he := (eq_div_iff (C.width.2.1 _ (hW.1 hw)).ne').mpr ha
    rw [div_eq_mul_inv] at he
    have hh : last q 1 (p t) = singletonCoord (C.a (x t).1 *
        (C.a (diskFoot C (x t)))⁻¹) := by
      ext i
      rw [Subsingleton.elim i 0]
      exact he
    exact (split_coords (n := q) (m := 1) (p t)).symm.trans (by rw [hz,hh]; rfl)
  · rintro ⟨hm',he⟩
    have hu : x t ∈ extraDomain C W := by
      obtain ⟨z,hz,hz'⟩ := hm'
      unfold x
      rw [← hz',read_pair]
      exact hz
    refine ⟨hu.1.2,_,⟨⟨hu.1.1,DiskRows.in_disk C hu.1.2⟩,rfl⟩,⟨hu.2,?_⟩,
      _,⟨hW.1 hu.2,rfl⟩,C.baseW.1.1 hu.1.1,?_⟩
    · change p t = extra C Z (x t) at he
      rw [he,extra,fstCoord_concat]
    · change p t = extra C Z (x t) at he
      rw [he,extra,last_concat]
      exact (eq_div_iff (C.width.2.1 _ (hW.1 hu.2)).ne').mp (div_eq_mul_inv _ _).symm

#print axioms extra_def

/-- Lemma 6.5 (lem:return-work), openness of 𝒞 and C¹ regularity of 𝖯. -/
theorem extra_smooth (hW : W ∈ C.family) (ho : IsOpen W) (hc : ContDiffOn ℝ 1 Z W) :
    IsOpen (extraDomain C W) ∧ ContDiffOn ℝ 1 (extra C Z) (extraDomain C W) := by
  refine ⟨(foot_smooth C).continuousOn.isOpen_inter_preimage
    (C.baseW.2.prod (C.interval.symm ▸ isOpen_Ioo)) ho,?_⟩
  have hf := ((foot_smooth C).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).mono
    (show extraDomain C W ⊆ C.W ×ˢ C.I from inter_subset_left)
  have ha := C.width.1.of_le (by decide : (1 : WithTop ℕ∞) ≤ 3)
  have hp := ha.comp contDiffOn_fst (show MapsTo Prod.fst (extraDomain C W) C.U
    from fun _ hz ↦ C.baseW.1.1 hz.1.1)
  have hb := ha.comp hf (fun _ hz ↦ hW.1 hz.2)
  have hr := hp.mul (hb.inv (fun _ hz ↦ (C.width.2.1 _ (hW.1 hz.2)).ne'))
  have hs : ContDiffOn ℝ 1 (fun z ↦ singletonCoord
      (C.a z.1 * (C.a (diskFoot C z))⁻¹)) (extraDomain C W) :=
    contDiffOn_euclidean.mpr (fun _ ↦ hr)
  exact (unpack q 1).symm.contDiff.comp_contDiffOn
    ((hc.comp hf (fun _ hz ↦ hz.2)).prodMk hs)

#print axioms extra_smooth

end DefinableGradient.Return.DiskWork

