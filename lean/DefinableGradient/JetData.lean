module

public import DefinableGradient.JetValues

/-! # The full definable parameter data set -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ProfileJet
open Matrix OMinimal Formula Minimum WithLp

variable (C : Disk)

/-- Lemma 3.15(ii) (lem:disk-jet, it:disk:data), encode the data as
the original image over 𝓔 and all real m × m matrices. -/
theorem data_def :
    C.S.DefSet (image2 (fun ν S ↦ concatenate (jetVector ν)
      (concatenate (flatten S) (concatenate (singletonCoord (profile C ν))
        (concatenate (values C ν S).1 (values C ν S).2)))) (valid C) univ) := by
  let d := C.m + C.k.val
  let m := C.m * C.m
  let n := size C + (m + (1 + d))
  let x := fstCoord (size C) (m + (1 + d))
  let v := last (size C) (m + (1 + d))
  let s := fun i ↦ fstCoord m (1 + d) (v i)
  let w := fun i ↦ last m (1 + d) (v i)
  let t := fun i ↦ fstCoord 1 d (w i) 0
  let q := fun i ↦ last 1 d (w i)
  let a := fun i ↦ fstCoord C.m C.k.val (q i)
  let b := fun i ↦ last C.m C.k.val (q i)
  have hv : Tuple v := second _ _
  have hs : Tuple s := fun i ↦ hv (i.castAdd (1 + d))
  have hw : Tuple w := fun i ↦ hv (i.natAdd m)
  have ht : Term t := hw ((0 : Fin 1).castAdd d)
  have hq : Tuple q := fun i ↦ hw (i.natAdd 1)
  have ha : Tuple a := fun i ↦ hq (i.castAdd C.k.val)
  have hb : Tuple b := fun i ↦ hq (i.natAdd C.m)
  have hn : 0 < n := Nat.add_pos_left (Nat.add_pos_left C.positiveDim _) _
  have he (u : Point 1) : singletonCoord (u 0) = u := by
    ext i
    exact congrArg (fun j ↦ u j) (Subsingleton.elim 0 i)
  apply iff_test (values_test C hn (first _ _) hs ht ha hb)
  intro i
  constructor
  · rintro ⟨hi,hf,hr⟩
    refine ⟨decode (x i),hi,unflat C.m C.m (s i),mem_univ _,?_⟩
    change (a i,b i) = values C (decode (x i)) _ at hr
    change t i = profile C (decode (x i)) at hf
    dsimp only
    rw [← hr,← hf,jet_decode,FrameCalc.flatten_decode]
    simp only [a,b,t,q,w,s,v,x,he,split_coords]
    rw [split_coords (n := 1) (m := d),split_coords (n := m),split_coords]
  · rintro ⟨ν,hν,S,_,rfl⟩
    simp only [a,b,t,q,w,s,v,fstCoord_concat,last_concat,decode_jet,unflat_flatten,
      Prod.mk.eta]
    exact ⟨hν,rfl,trivial⟩

#print axioms data_def

end DefinableGradient.NormalChart.ProfileJet
