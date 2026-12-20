module

public import DefinableGradient.RowsWitness
import Mathlib.Tactic.Linarith

/-! # Lemma 6.4 (nri:central), the exceptional parameter fibers -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.Central
open OMinimal Formula Minimum WithLp NormalChart Cover NormalChart.Rows

variable (C : Anchored) {E : Set (Point C.m)}
  {A G : Set (Point C.m × Point 2)}
  {F : Point C.m × Point 2 → Point (C.k.val + 1)} {ν τ : ℝ}

/-- Lemma 6.4 (nri:central), the witness fiber in eq:central-exception. -/
def candidates (G : Set (Point C.m × Point 2))
    (F : Point C.m × Point 2 → Point (C.k.val + 1)) (ν : ℝ) (y : Point C.m) : Set (Point 2) :=
  {v | (y, v) ∈ G ∧ ν < C.a y * ‖horizontal F y v‖}

#print axioms candidates

/-- Lemma 6.4 (nri:central), definability of the witness fibers via
the graph of the norm of the horizontal derivative. -/
theorem candidates_def (he : E ∈ C.family) (ha : IsOpen A) (hc : ContDiffOn ℝ 1 F A)
    (hf : DefPairMap C.S A F) (hsub : G ⊆ A)
    (hg : C.S.DefSet ((fun z ↦ concatenate z.1 z.2) '' G)) (hs : ∀ z ∈ G, z.1 ∈ E)
    (ν : ℝ) : Fibers C.S (candidates C G F ν) := by
  have hm : 0 < C.m := C.positiveDim
  have hu := horizontal_norm hm (Nat.succ_pos _) ha hc hf
  let d := C.m + 2
  have hd : 0 < d := Nat.succ_pos _
  let y := fstCoord C.m 2
  let v := last C.m 2
  have t : Test C.S (fun x : Point d ↦ ∃ z : Point 2,
      (y x ∈ C.U ∧ z 0 = C.a (y x)) ∧
      (x ∈ packed A ∧ z 1 = ‖horizontal F (y x) (v x)‖) ∧ ν < z 0 * z 1) := by
    apply exists_point hd (by decide)
    have hd' : 0 < d + 2 := Nat.succ_pos _
    exact (ScalarCounts.value_test hd' C.width.2.2 ((first C.m 2).lift 2)
      (second d 2 0)).conj ((ScalarCounts.value_test hd' hu (first d 2) (second d 2 1)).conj
        ((Formula.const ν).lt ((second d 2 0).mul (second d 2 1)) C.S))
  have hG : Test C.S (fun x : Point d ↦ (y x,v x) ∈ G) := by
    apply iff_test (show Test C.S (fun x : Point d ↦ x ∈ (fun z ↦ concatenate z.1 z.2) '' G)
      from hg)
    intro x
    constructor
    · rintro ⟨⟨y',v'⟩,h,rfl⟩
      simpa only [y,v,fstCoord_concat,last_concat] using h
    · exact fun h ↦ ⟨_,h,split_coords _⟩
  apply iff_test (hG.conj t)
  intro x
  constructor
  · rintro ⟨hx,z,⟨_,hz⟩,⟨_,hz'⟩,hl⟩
    exact ⟨hx,by rwa [hz,hz'] at hl⟩
  · rintro ⟨hx,hl⟩
    exact ⟨hx,toLp 2 ![C.a (y x),‖horizontal F (y x) (v x)‖],
      ⟨he.1 (hs _ hx),rfl⟩,⟨hsub hx,rfl⟩,hl⟩

#print axioms candidates_def

/-- Lemma 6.4 (nri:central), extend the selected bounded maps by zero
outside the exceptional set, preserving definability and boundedness. -/
theorem extend_zero {r : ℕ} {X : Set (Point C.m)} (he : E ∈ C.family)
    (hd : C.S.DefSet X) {f : Point C.m → Point r} (hf : C.S.DefMap X f)
    (hb : Bornology.IsBounded (f '' X)) :
    ∃ g, C.S.DefMap E g ∧ Bornology.IsBounded (g '' E) ∧ EqOn g f X := by
  classical
  let g := fun x ↦ if x ∈ X then f x else 0
  have hm : 0 < C.m := C.positiveDim
  have hk := Nat.add_pos_left hm r
  have hz : Tuple (fun _ : Point (C.m + r) ↦ (0 : Point r)) := fun _ ↦ Formula.const 0
  have hgd : C.S.DefMap univ g := by
    apply map_of_test
    apply iff_test ((graph hf hk hm (first _ _) (second _ _)).disj
      (((first C.m r).mem hk hm hd).neg.conj ((second C.m r).eq hz C.S)))
    intro z
    by_cases h : fstCoord C.m r z ∈ X <;> simp [g,h]
  have hg : C.S.DefMap E g := by
    unfold OMinimal.DefMap at hgd ⊢
    apply map_of_test
    apply iff_test (((first C.m r).mem hk hm he.2.1).conj
      (graph hgd hk hm (first _ _) (second _ _)))
    intro t
    simp
  refine ⟨g,hg,?_,fun _ hx ↦ ite_eq_left hx⟩
  apply (hb.insert 0).subset
  rintro _ ⟨x,_,rfl⟩
  by_cases h : x ∈ X
  · exact Or.inr ⟨x,h,(ite_eq_left h).symm⟩
  · exact Or.inl (ite_eq_right h)

#print axioms extend_zero

end DefinableGradient.Return.Central
