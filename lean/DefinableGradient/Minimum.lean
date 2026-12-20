module

public import DefinableGradient.ProfileDefinitions
public import DefinableGradient.DistanceTests

/-! # Lemma 3.19 (lem:minimum), selection on compact sublevels -/
@[expose] public section
noncomputable section
open Set WithLp
namespace DefinableGradient.Minimum
variable {n p d : ℕ}

/-- Lemma 3.19 (lem:minimum). The value is the leading coordinate and the
position breaks ties according to Definition 3.18. -/
def PairLe (a : ℝ) (v : Point n) (b : ℝ) (w : Point n) : Prop :=
  a < b ∨ a = b ∧ ProfileLex v w

/-- Lemma 3.19, antisymmetry in the final comparison. -/
theorem pair_unique {a b : ℝ} {v w : Point n} (h : PairLe a v b w)
    (h' : PairLe b w a v) : v = w := by
  rcases h with h | ⟨rfl, he | ⟨i, hi, hl⟩⟩
  · exact (h.not_ge (h'.elim le_of_lt fun he ↦ he.1.le)).elim
  · exact he
  rcases h' with h' | ⟨_, he | ⟨j, hj, hr⟩⟩
  · exact (lt_irrefl _ h').elim
  · exact he.symm
  rcases lt_trichotomy i j with h | rfl | h
  · exact (hi.ne (hr i h).symm).elim
  · exact (hi.not_ge hj.le).elim
  · exact (hj.ne (hl j h).symm).elim

/-- Lemma 3.19, prefix induction on a nonempty compact set. -/
theorem compact_lex {K : Set (Point n)} (hc : IsCompact K) (hne : K.Nonempty) :
    ∃ v ∈ K, ∀ w ∈ K, ProfileLex v w := by
  have step (r : ℕ) (hr : r ≤ n) : ∃ v ∈ K, ∀ w ∈ K,
      (∀ j : Fin n, j.val < r → v j = w j) ∨
      ∃ i : Fin n, i.val < r ∧ v i < w i ∧ ∀ j, j < i → v j = w j := by
    induction r with
    | zero =>
      obtain ⟨v, hv⟩ := hne
      exact ⟨v, hv, fun _ _ ↦ Or.inl (fun _ h ↦ (Nat.not_lt_zero _ h).elim)⟩
    | succ r ih =>
      obtain ⟨u, hu, hmin⟩ := ih (by omega)
      let B := {v : Point n | ∀ j : Fin n, j.val < r → v j = u j}
      have hclosed : IsClosed B := by
        simp only [B, ofPred_forall]
        exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
          isClosed_eq (PiLp.continuous_apply _ _ j) continuous_const
      let i : Fin n := ⟨r, hr⟩
      obtain ⟨v, hv, hvi⟩ := (hc.inter_right hclosed).exists_isMinOn
        ⟨u, hu, fun _ _ ↦ rfl⟩ (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).continuousOn
      refine ⟨v, hv.1, ?_⟩
      intro w hw
      rcases hmin w hw with h | ⟨l, hl, hlt, he⟩
      · have hvw := fun j hj ↦ (hv.2 j hj).trans (h j hj)
        have hle : v i ≤ w i := hvi (show w ∈ K ∩ B from ⟨hw, fun j hj ↦ (h j hj).symm⟩)
        rcases hle.eq_or_lt with he | hi
        · left
          intro j hj
          by_cases hj' : j.val < r
          · exact hvw j hj'
          · have hji : j = i := Fin.ext (show j.val = r by omega)
            exact hji.symm ▸ he
        · exact Or.inr ⟨i, Nat.lt_succ_self _, hi, hvw⟩
      · exact Or.inr ⟨l, Nat.lt_succ_of_lt hl, (hv.2 l hl).trans_lt hlt,
          fun j hj ↦ (hv.2 j (lt_trans hj hl)).trans (he j hj)⟩
  obtain ⟨v, hv, hmin⟩ := step n le_rfl
  refine ⟨v, hv, ?_⟩
  intro w hw
  rcases hmin w hw with h | ⟨i, _, hi, he⟩
  · left
    ext i
    exact h i i.isLt
  · exact Or.inr ⟨i, hi, he⟩

/-- Lemma 3.19, compact intersection over all levels strictly above the
extended-real infimum, followed by finite prefix minimization. -/
theorem compact_minimum (L : Set (Point n)) (f : Point n → ℝ)
    (hne : L.Nonempty) (hc : ∀ b, IsCompact {w ∈ L | f w ≤ b}) :
    ∃ z ∈ L, ∀ w ∈ L, PairLe (f z) z (f w) w := by
  let μ : EReal := sInf ((fun v ↦ (f v : EReal)) '' L)
  have hlower (w : Point n) (hw : w ∈ L) : μ ≤ (f w : EReal) :=
    sInf_le (mem_image_of_mem _ hw)
  let T := {s : ℝ | μ < (s : EReal)}
  let F := fun s : T ↦ {w ∈ L | f w ≤ s.val}
  obtain ⟨b, hb⟩ := hne
  let inst : Nonempty T := ⟨⟨f b + 1,
    (hlower b hb).trans_lt (EReal.coe_lt_coe (by linarith))⟩⟩
  have hsub (s r : T) (hsr : s.val ≤ r.val) : F s ⊆ F r :=
    fun _ hx ↦ ⟨hx.1, hx.2.trans hsr⟩
  have hd : Directed (· ⊇ ·) F := by
    intro s r
    rcases le_total s.val r.val with h | h
    · exact ⟨s, Subset.rfl, hsub s r h⟩
    · exact ⟨r, hsub r s h, Subset.rfl⟩
  have hnon (s : T) : (F s).Nonempty := by
    by_contra he
    refine (show μ < (s.val : EReal) from s.property).not_ge (le_sInf ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact EReal.coe_le_coe (le_of_not_gt fun h ↦ he ⟨w, hw, h.le⟩)
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    F hd hnon (fun _ ↦ hc _) (fun _ ↦ (hc _).isClosed)
  have hu' : u ∈ L := (mem_iInter.mp hu (Classical.choice inst)).1
  have hmin (w : Point n) (hw : w ∈ L) : f u ≤ f w := by
    by_contra! h
    obtain ⟨r, hr, hru⟩ := exists_between h
    let s : T := ⟨r, (hlower w hw).trans_lt (EReal.coe_lt_coe hr)⟩
    exact hru.not_ge (mem_iInter.mp hu s).2
  have hμ : μ = (f u : EReal) := by
    refine le_antisymm (hlower _ hu') (le_sInf ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact EReal.coe_le_coe (hmin w hw)
  obtain ⟨v, hv, hlex⟩ := compact_lex (hc (f u)) ⟨u, hu', le_rfl⟩
  refine ⟨v, hv.1, ?_⟩
  intro w hw
  have hle := hv.2.trans (EReal.coe_le_coe_iff.mp (hμ ▸ hlower w hw))
  rcases hle.eq_or_lt with he | hlt
  · exact Or.inr ⟨he, hlex w ⟨hw, he.ge.trans hv.2⟩⟩
  · exact Or.inl hlt

#print axioms PairLe
#print axioms pair_unique
#print axioms compact_lex
#print axioms compact_minimum

/-- Definable predicates on a fixed Euclidean space, used to compare two
points on the graph in Lemma 3.19 (lem:minimum). -/
def Test (S : OMinimal) (P : Point d → Prop) := S.DefSet {x | P x}

namespace Test

variable {S : OMinimal} {P Q : Point d → Prop}

theorem conj (hp : Test S P) (hq : Test S Q) : Test S (fun x ↦ P x ∧ Q x) := by
  by_cases hd : 0 < d
  · exact (S.defSet_pos hd _).mpr (S.boolean hd
      ((S.defSet_pos hd _).mp hp) ((S.defSet_pos hd _).mp hq)).1
  · obtain rfl : d = 0 := by omega
    exact S.all_zero _

theorem neg (hp : Test S P) : Test S (fun x ↦ ¬P x) := S.complement hp

theorem disj (hp : Test S P) (hq : Test S Q) : Test S (fun x ↦ P x ∨ Q x) := by
  by_cases hd : 0 < d
  · exact (S.defSet_pos hd _).mpr (S.boolean hd
      ((S.defSet_pos hd _).mp hp) ((S.defSet_pos hd _).mp hq)).2.1
  · obtain rfl : d = 0 := by omega
    exact S.all_zero _

theorem cmp (S : OMinimal) (i j : Fin d) :
    Test S (fun x : Point d ↦ x i < x j) ∧ Test S (fun x : Point d ↦ x i = x j) := by
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  let p : MvPolynomial (Fin d) ℝ := MvPolynomial.X i - MvPolynomial.X j
  constructor
  · apply (S.defSet_pos hd _).mpr
    simpa [p, sub_neg] using S.polynomial hd p (Iio 0) (convex_Iio _)
  · apply (S.defSet_pos hd _).mpr
    simpa [p, sub_eq_zero] using S.polynomial hd p {0} (convex_singleton _)

theorem true_test (S : OMinimal) (d : ℕ) : Test S (fun _ : Point d ↦ True) := by
  by_cases hd : 0 < d
  · apply (S.defSet_pos hd _).mpr
    simpa using S.polynomial hd 0 univ convex_univ
  · obtain rfl : d = 0 := by omega
    exact S.all_zero _

theorem all {ι : Type*} [Finite ι] (f : ι → Point d → Prop) (h : ∀ i, Test S (f i)) :
    Test S (fun x ↦ ∀ i, f i x) := by
  classical
  let inst := Fintype.ofFinite ι
  have aux (s : Finset ι) : Test S (fun x ↦ ∀ i ∈ s, f i x) := by
    induction s using Finset.induction_on with
    | empty => simpa using true_test S d
    | insert i s _ ih => simpa using (h i).conj ih
  simpa using aux Finset.univ

theorem ex {ι : Type*} [Finite ι] (f : ι → Point d → Prop) (h : ∀ i, Test S (f i)) :
    Test S (fun x ↦ ∃ i, f i x) := by
  simpa only [not_forall, not_not] using
    (all (fun i x ↦ ¬ f i x) (fun i ↦ (h i).neg)).neg

/-- The coordinate selections forming a vector. -/
def vec (v : Fin n → Fin d) (x : Point d) : Point n := toLp 2 fun i ↦ x (v i)

theorem same (S : OMinimal) (v w : Fin n → Fin d) :
    Test S (fun x ↦ vec v x = vec w x) := by
  have he (x : Point d) : vec v x = vec w x ↔ ∀ i, x (v i) = x (w i) := by
    constructor
    · intro h i
      exact congrArg (fun y : Point n ↦ y i) h
    · intro h
      ext i
      exact h i
  simp only [he]
  exact all _ (fun i ↦ (cmp S (v i) (w i)).2)

theorem lex (S : OMinimal) (v w : Fin n → Fin d) :
    Test S (fun x ↦ ProfileLex (vec v x) (vec w x)) := by
  apply (same S v w).disj
  apply ex
  intro i
  apply (cmp S (v i) (w i)).1.conj
  apply all
  intro j
  by_cases h : j < i
  · simpa [h, vec] using (cmp S (v j) (w j)).2
  · simpa [h] using true_test S d

theorem pair (S : OMinimal) (v w : Fin n → Fin d) (a b : Fin d) :
    Test S (fun x ↦ PairLe (x a) (vec v x) (x b) (vec w x)) :=
  (cmp S a b).1.disj ((cmp S a b).2.conj (lex S v w))

#print axioms conj
#print axioms neg
#print axioms disj
#print axioms cmp
#print axioms true_test
#print axioms all
#print axioms ex
#print axioms vec
#print axioms same
#print axioms lex
#print axioms pair
end Test
#print axioms Test

/-- A point on the graph of the objective (base, position, value). -/
def tag (f : Point (p + n) → ℝ) (t : Point p) (v : Point n) :=
  concatenate (concatenate t v) (singletonCoord (f (concatenate t v)))

/-- A pair of graph points witnessing failure of the comparison. -/
def loses (p n : ℕ) (z : Point (p + n + 1 + (p + n + 1))) : Prop :=
  let d := p + n + 1
  let base := fun i : Fin p ↦ (i.castAdd n).castAdd 1
  let pos := fun i : Fin n ↦ (i.natAdd p).castAdd 1
  let val := (0 : Fin 1).natAdd (p + n)
  Test.vec (fun i ↦ (base i).castAdd d) z = Test.vec (fun i ↦ (base i).natAdd d) z ∧
    ¬ PairLe (z (val.castAdd d)) (Test.vec (fun i ↦ (pos i).castAdd d) z)
      (z (val.natAdd d)) (Test.vec (fun i ↦ (pos i).natAdd d) z)

theorem loses_def (S : OMinimal) (p n : ℕ) : Test S (loses p n) := by
  unfold loses
  exact (Test.same S _ _).conj (Test.pair S _ _ _ _).neg

theorem loses_tag (f : Point (p + n) → ℝ) (t u : Point p) (v w : Point n) :
    loses p n (concatenate (tag f t v) (tag f u w)) ↔
    t = u ∧ ¬PairLe (f (concatenate t v)) v (f (concatenate u w)) w := by
  simp only [loses, tag, Test.vec, concatenate, singletonCoord, WithLp.ofLp_toLp,
    Fin.append_left, Fin.append_right, WithLp.toLp_ofLp]

/-- The defining property of the selected point, without any restriction
on the values of the ambient function off T. -/
def Selects (T : Set (Point p)) (L : Set (Point (p + n))) (f : Point (p + n) → ℝ)
    (Z : Point p → Point n) : Prop :=
  ∀ t ∈ T, concatenate t (Z t) ∈ L ∧
    ∀ w : Point n, concatenate t w ∈ L →
      PairLe (f (concatenate t (Z t))) (Z t) (f (concatenate t w)) w

/-- Equation profile-min-graph in Lemma 3.19. Remove all first graph points
for which a second point in the same fiber violates the comparison, then project. -/
theorem selection_def (S : OMinimal) {T : Set (Point p)} {L : Set (Point (p + n))}
    {f : Point (p + n) → ℝ} (hsub : L ⊆ Set.image2 concatenate T (univ : Set (Point n)))
    (hf : S.DefScalar L f) {Z : Point p → Point n} (hz : Selects T L f Z) :
    S.DefMap T Z := by
  let d := p + n + 1
  let G := (fun y ↦ concatenate y (singletonCoord (f y))) '' L
  have hG : S.DefSet G := hf
  have decode {y : Point d} (hy : y ∈ G) :
      ∃ t ∈ T, ∃ v : Point n, concatenate t v ∈ L ∧ y = tag f t v := by
    obtain ⟨l, hl, rfl⟩ := hy
    obtain ⟨t, ht, v, _, rfl⟩ := Set.mem_image2.mp (hsub hl)
    exact ⟨t, ht, v, hl, rfl⟩
  have enc {t : Point p} {v : Point n} (h : concatenate t v ∈ L) : tag f t v ∈ G :=
    ⟨_, h, rfl⟩
  let pairs := Set.image2 concatenate G G
  have hd : 0 < d := Nat.succ_pos _
  have hpairs : Test S (fun y ↦ y ∈ pairs) :=
    (S.defSet_pos (Nat.add_pos_left hd d) _).mpr
      (S.product hd hd ((S.defSet_pos hd _).mp hG) ((S.defSet_pos hd _).mp hG))
  let bad := {y ∈ pairs | loses p n y}
  have hbad : S.DefSet bad := hpairs.conj (loses_def S p n)
  let B := OMinimal.fstCoord d d '' bad
  have hb : S.DefSet B := S.project hbad
  have he : (fun t ↦ concatenate t (Z t)) '' T =
      OMinimal.fstCoord (p + n) 1 '' (G \ B) := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨tag f t (Z t), ⟨enc (hz t ht).1, ?_⟩, OMinimal.fstCoord_concat _ _⟩
      rintro ⟨y, ⟨hy, hfail⟩, he⟩
      obtain ⟨w, hw, v, hv, rfl⟩ := Set.mem_image2.mp hy
      rw [OMinimal.fstCoord_concat] at he
      obtain ⟨u, hu, b, hb, rfl⟩ := decode hv
      rw [he, loses_tag] at hfail
      obtain ⟨rfl, hf'⟩ := hfail
      exact hf' ((hz t ht).2 b hb)
    · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
      obtain ⟨t, ht, v, hv, rfl⟩ := decode hy
      have hcmp : PairLe (f (concatenate t v)) v (f (concatenate t (Z t))) (Z t) := by
        by_contra hfail
        exact hn ⟨_, ⟨Set.mem_image2.mpr
          ⟨_, enc hv, _, enc (hz t ht).1, rfl⟩, (loses_tag _ _ _ _ _).mpr ⟨rfl, hfail⟩⟩,
          OMinimal.fstCoord_concat _ _⟩
      have hu := pair_unique hcmp ((hz t ht).2 v hv)
      subst v
      exact ⟨t, ht, (OMinimal.fstCoord_concat _ _).symm⟩
  unfold OMinimal.DefMap
  rw [he]
  exact S.project (S.difference hG hb)

#print axioms tag
#print axioms loses
#print axioms loses_def
#print axioms loses_tag
#print axioms Selects
#print axioms selection_def

/-- Lemma 3.19 (lem:minimum). Existence and uniqueness on the prescribed domain
T. Uniqueness of the ambient representatives means equality on T. -/
theorem selection_on_compact_sublevel (S : OMinimal) (p n : ℕ+) (T : Set (Point p))
    (_hT : S.DefSet T) (L : Set (Point (p.val + n.val)))
    (hsub : L ⊆ Set.image2 concatenate T (univ : Set (Point n))) (_hL : S.DefSet L)
    (f : Point (p.val + n.val) → ℝ) (hf : S.DefScalar L f)
    (hne : ∀ t ∈ T, {w : Point n | concatenate t w ∈ L}.Nonempty)
    (hc : ∀ t ∈ T, ∀ b : ℝ,
      IsCompact {w : Point n | concatenate t w ∈ L ∧ f (concatenate t w) ≤ b}) :
    ∃ Z : Point p → Point n, S.DefMap T Z ∧ Selects T L f Z ∧
      ∀ Y : Point p → Point n, S.DefMap T Y → Selects T L f Y → EqOn Y Z T := by
  classical
  have hsel (t : Point p) (ht : t ∈ T) :=
    compact_minimum _ (fun w ↦ f (concatenate t w)) (hne t ht) (hc t ht)
  choose! Z hz using hsel
  have hZ : Selects T L f Z := hz
  refine ⟨Z, selection_def S hsub hf hZ, hZ, ?_⟩
  intro Y _ hY t ht
  exact pair_unique ((hY t ht).2 _ (hZ t ht).1) ((hZ t ht).2 _ (hY t ht).1)

#print axioms selection_on_compact_sublevel

end DefinableGradient.Minimum
