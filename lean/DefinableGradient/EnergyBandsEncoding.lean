module

public import DefinableGradient.EnergyBandsPoint

/-! # Graphs of the selected triple and the maps at the zero parameter -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.EnergyBands
open Matrix OMinimal Formula Minimum NormalChart BandCells

variable (C : Profile) {V : Set (Point C.m)} {a c : Point C.m → ℝ}
  {l u : Point C.m → Point C.k} {ε : Point C.k} {B : Set (Point C.m × ℝ)}

/-- Lemma 3.25 (lem:bands, eq:band-cover). Adjoin the zero parameter
to the given graph of the selected triple. -/
theorem data_def :
    C.S.DefSet ((fun z ↦ concatenate (external z) (data C z)) '' (parameter ×ˢ C.E)) := by
  let m := C.m.val + 1
  let n := C.k.val + (C.m.val + C.k.val)
  let d := 1 + m + n
  have hd : 0 < d := Nat.add_pos_left (Nat.add_pos_left one_pos m) n
  let x := fstCoord (1 + m) n
  have ht : Tuple (fun z ↦ fstCoord 1 m (x z)) := fun j ↦ first _ _ (j.castAdd m)
  have hz : Tuple (fun z ↦ last 1 m (x z)) := fun j ↦ first _ _ (j.natAdd 1)
  have h := (ht.mem hd one_pos (parameter_def C.S)).conj
    ((hz.cat (second (1+m) n)).mem hd (Nat.add_pos_left (Nat.succ_pos C.m.val) n)
      C.definitions.2.2.2.2.1)
  apply iff_test h
  intro z
  constructor
  · rintro ⟨ht,⟨w,hw,he⟩⟩
    have hw' := congrArg (fstCoord m n) he
    have hf' := congrArg (last m n) he
    simp only [m,n,fstCoord_concat,last_concat,Function.comp_apply] at hw' hf'
    refine ⟨(fstCoord 1 m (x z),w),⟨ht,hw⟩,?_⟩
    change concatenate (concatenate _ (Cap.pair w)) (triple (C.f w)) = _
    rw [hw',hf']
    change concatenate (concatenate (fstCoord 1 m (x z)) (last 1 m (x z))) (last (1+m) n z) = z
    rw [split_coords]
    exact split_coords z
  · rintro ⟨⟨t,w⟩,⟨ht,hw⟩,rfl⟩
    dsimp only [x,m,n]
    erw [fstCoord_concat,last_concat]
    rw [external,fstCoord_concat]
    erw [last_concat]
    exact ⟨ht,w,hw,rfl⟩

/-- Lemma 3.25 (lem:bands). Read off an array on the singleton
parameter slice without changing the target dimension. -/
theorem slice_map {r : ℕ} {W : Set (Point 1 × Point C.m)}
    {a : Point 1 × Point C.m → Point r}
    (ha : C.S.DefSet ((fun z ↦ concatenate (joint z) (a z)) '' W)) :
    C.S.DefMap (slice (p := 1) C.U W 0) (fun y ↦ a (0,y)) := by
  let d := C.m.val + r
  have hd : 0 < d := Nat.add_pos_left C.m.pos _
  have hz : Tuple (fun _ : Point d ↦ (0 : Point 1)) := fun _ ↦ Formula.const 0
  apply map_of_test
  apply iff_test (((first C.m.val r).mem hd C.m.pos C.base.2).conj
    (((hz.cat (first C.m.val r)).cat (second C.m.val r)).mem hd
      (Nat.add_pos_left (Nat.add_pos_left one_pos _) _) ha))
  intro i
  constructor
  · rintro ⟨hy,⟨z,hz,he⟩⟩
    have hx := congrArg (fstCoord (1 + C.m.val) r) he
    have hv := congrArg (last (1 + C.m.val) r) he
    rw [fstCoord_concat,fstCoord_concat] at hx
    rw [last_concat,last_concat] at hv
    have he' := congrArg (unpack 1 C.m) hx
    simp only [joint,unpack_cat,Prod.mk.eta] at he'
    subst z
    exact ⟨⟨hy,hz⟩,hv.symm⟩
  · rintro ⟨⟨hy,hz⟩,he⟩
    exact ⟨hy,_,hz,congrArg (concatenate _) he.symm⟩

#print axioms data_def
#print axioms slice_map

end DefinableGradient.Levels.EnergyBands
