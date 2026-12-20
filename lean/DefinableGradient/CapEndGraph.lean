module

public import DefinableGradient.CapEndReflection

/-! # The reflected definable family on the original cylinder -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Cap.Endpoint
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp
variable {j l : ℕ+} {S : OMinimal} {O : Set (Point j)}
    {b w : ℝ} {G : Point j × ℝ → Point l} {A : Point j → Point l} {y : Point j}
open Levels.Choice

/-- Lemma 5.3 (lem:cap-extension). The product domain in the coordinates of 2.53. -/
def tube (O : Set (Point j)) (b : ℝ) : Set (Point (j.val + 1)) :=
  readPair ⁻¹' (O ×ˢ Ioo 0 b)

/-- Lemma 5.3 (lem:cap-extension). The map (u,t) ↦ G(u,θ(t)). -/
def reflected (G : Point j × ℝ → Point l) (b w : ℝ) (x : Point (j.val + 1)) :=
  G (fstCoord j 1 x,reflect b w (Formula.last j 1 x 0))

/-- Lemma 5.3 (lem:cap-extension). Membership in the product at fixed base. -/
theorem over {s : ℝ} : concatenate y (singletonCoord s) ∈ tube O b ↔ y ∈ O ∧ s ∈ Ioo 0 b := by
  simp only [tube,mem_preimage,readPair,fstCoord_concat,last_concat,mem_prod]
  rfl

/-- Lemma 5.3 (lem:cap-extension). Reading the reflected map over a fixed base. -/
theorem read_reflected (G : Point j × ℝ → Point l) (y : Point j) (s : ℝ) :
    reflected G b w (concatenate y (singletonCoord s)) = G (y,reflect b w s) := by
  rw [reflected,fstCoord_concat,last_concat]
  rfl

/-- Lemma 5.3 (lem:cap-extension). Definability of the domain and of the
original graph in the ordered coordinates. -/
theorem packed (hd : S.DefSet O) (hg : DefGraph S (O ×ˢ Ioo 0 b) G) :
    S.DefSet (tube O b) ∧ S.DefMap (tube O b) (G ∘ readPair) := by
  constructor
  · exact ((first j 1).mem (Nat.succ_pos _) j.pos hd).conj
      ((second j 1 0).inSet S (convex_Ioo 0 b))
  unfold DefGraph at hg
  unfold OMinimal.DefMap
  convert hg using 1
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨readPair z,hz,by simp only [pair_read,Function.comp_apply]⟩
  · rintro ⟨z,hz,rfl⟩
    refine ⟨pair z,?_,?_⟩
    · rwa [tube,mem_preimage,read_pair]
    · simp only [Function.comp_apply,read_pair]

/-- Lemma 5.3 (lem:cap-extension). The reflected family has a definable
graph on the very same cylinder. -/
theorem reflected_def (hd : S.DefSet O) (hb : 0 < b) (hw : w = 0 ∨ w = b)
    (hg : DefGraph S (O ×ˢ Ioo 0 b) G) : S.DefMap (tube O b) (reflected G b w) := by
  let m := j.val
  let k := l.val
  have h := packed hd hg
  have hn := Nat.add_pos_left (Nat.succ_pos m) k
  have ht : Term (fun z ↦ reflect b w (Formula.last m 1 (fstCoord (m+1) k z) 0)) :=
    (Formula.const w).add ((Formula.const _).mul ((second m 1 0).lift k))
  apply map_of_test
  apply iff_test (((first (m+1) k).mem hn (Nat.succ_pos _) h.1).conj
    (graph h.2 hn (Nat.succ_pos _) (((first m 1).lift k).cat ht.single) (second _ _)))
  intro z
  apply and_congr_right
  intro hx
  rw [over,Function.comp_apply,readPair,fstCoord_concat,last_concat]
  exact and_iff_right ⟨hx.1,(reflection hb hw).1 hx.2⟩

#print axioms tube
#print axioms reflected
#print axioms over
#print axioms read_reflected
#print axioms packed
#print axioms reflected_def

end DefinableGradient.Cap.Endpoint
