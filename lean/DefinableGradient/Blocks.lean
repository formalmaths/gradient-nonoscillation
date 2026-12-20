module

public import DefinableGradient.DecayAtEndpoint
public import DefinableGradient.TimeFilters
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Set.Card

/-!
# Alternating chains, partitions and incidence

The paper numbers coordinates of a chain from 1. Here the indices run from 0
to r − 1. Functions on J are extended arbitrarily to ℝ. Every evaluation in
a statement is at a point of J, because the chain is required to lie in I ⊆ J.
-/

@[expose] public section

noncomputable section
namespace DefinableGradient.Blocks

open Set

variable {d : ℕ}

/-- Definition 2.12(i) (def:blocks). A closed time block, including singletons. -/
def IsBlock (J I : Set ℝ) : Prop :=
  ∃ s ∈ J, ∃ t ∈ J, s ≤ t ∧ I = Icc s t

/-- Definition 2.12(ii) (def:blocks). The natural-valued indicator along the path. -/
def hit (x : ℝ → Point d) (A : Set (Point d)) (t : ℝ) : ℕ := by
  classical
  exact A.indicator (fun _ ↦ 1) (x t)

/-- Definition 2.12(ii,iii) (def:blocks). Chain membership expresses alternation
on adjacent indices. The order condition is equivalent to adjacent strict increase. -/
def chains (x : ℝ → Point d) (A : Set (Point d)) (D : Set ℝ) (r : ℕ) :
    Set (Fin r → ℝ) :=
  {t | (∀ i, t i ∈ D) ∧ StrictMono t ∧
    ∀ i j, i.val + 1 = j.val → hit x A (t i) ≠ hit x A (t j)}

/-- Definition 2.13(i) (def:partition). Every part is a nonempty subset and
each element belongs to exactly one part. -/
def IsPartition {α : Type*} (E : Set α) (P : Set (Set α)) : Prop :=
  (∀ K ∈ P, K ⊆ E ∧ K.Nonempty) ∧ ∀ t ∈ E, ∃! K, K ∈ P ∧ t ∈ K

/-- Definition 2.13(ii) (def:partition). Family of partitions of a given set. -/
def Part {α : Type*} (E : Set α) : Set (Set (Set α)) :=
  {P | IsPartition E P}

/-- Definition 2.18 (def:unbounded). The ambient time filter hypothesis is
supplied separately. The length is always positive. -/
def UnboundedAlternation (J : Set ℝ) (𝓕 : Set (Set ℝ)) (x : ℝ → Point d)
    (A : Set (Point d)) : Prop :=
  ∀ D ∈ 𝓕, ∀ r : ℕ, 0 < r → ∃ I, IsBlock J I ∧ I ⊆ D ∧ (chains x A I r).Nonempty

#print axioms IsBlock
#print axioms hit
#print axioms chains
#print axioms IsPartition
#print axioms Part
#print axioms UnboundedAlternation

variable {x : ℝ → Point d} {A : Set (Point d)} {I J : Set ℝ} {M n : ℕ} {s u : ℝ}

/-- The last step of a chain. A prefix of length zero gives a singleton. -/
theorem chain_snoc {t : Fin n → ℝ} (ht : t ∈ chains x A I n) (hu : u ∈ I)
    (hlt : ∀ i, t i < u) (hdiff : ∀ i, i.val + 1 = n → hit x A (t i) ≠ hit x A u) :
    ∃ q ∈ chains x A I (n + 1), q (Fin.last n) = u := by
  let q : Fin (n + 1) → ℝ := fun i ↦ if h : i.val < n then t ⟨i.val, h⟩ else u
  have step (i j : Fin (n + 1)) (h : i < j) :
      q i < q j ∧ (i.val + 1 = j.val → hit x A (q i) ≠ hit x A (q j)) := by
    have hi : i.val < n := by omega
    dsimp [q]
    simp only [hi, dite_true]
    by_cases hj : j.val < n
    · simp only [hj, dite_true]
      exact ⟨ht.2.1 (show (⟨i.val, hi⟩ : Fin n) < ⟨j.val, hj⟩ from h),
        ht.2.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩⟩
    · simp only [hj, dite_false]
      exact ⟨hlt _, fun he ↦ hdiff _ (by simp; omega)⟩
  refine ⟨q, ⟨?_, fun i j hij ↦ (step i j hij).1,
    fun i j hij ↦ (step i j (by omega)).2 hij⟩, by simp [q]⟩
  intro i
  dsimp [q]
  split
  · exact ht.1 _
  · exact hu

/-- The singleton witness for the length sets in Lemmas 2.14 and 2.24. -/
theorem chain_singleton (hu : u ∈ I) :
    ∃ q ∈ chains x A I (0 + 1), q (Fin.last 0) = u :=
  chain_snoc (t := fun _ ↦ u) ⟨fun _ ↦ hu, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    hu (fun i ↦ i.elim0) (fun i ↦ i.elim0)

/-- Truncate a chain to the first m entries. -/
theorem chain_prefix {m : ℕ} {t : Fin n → ℝ} (ht : t ∈ chains x A I n) (hm : m ≤ n) :
    (fun i : Fin m ↦ t (i.castLE hm)) ∈ chains x A I m :=
  ⟨fun _ ↦ ht.1 _, fun _ _ hij ↦ ht.2.1 hij, fun _ _ hij ↦ ht.2.2 _ _ hij⟩

/-- Append a point with opposite membership, as in both length arguments. -/
theorem chain_append {t : Fin (n + 1) → ℝ} (ht : t ∈ chains x A I (n + 1))
    (hu : u ∈ I) (hlt : t (Fin.last n) < u)
    (hdiff : hit x A (t (Fin.last n)) ≠ hit x A u) :
    ∃ q ∈ chains x A I (n + 2), q (Fin.last (n + 1)) = u := by
  apply chain_snoc ht hu (fun i ↦ (ht.2.1.monotone (Fin.le_last i)).trans_lt hlt)
  intro i hi
  have hi' : i = Fin.last n := Fin.ext (by simp; omega)
  rwa [hi']

/-- Replace the final point by a later point with the same membership. -/
theorem chain_replace {t : Fin (n + 1) → ℝ} (ht : t ∈ chains x A I (n + 1))
    (hu : u ∈ I) (hlt : t (Fin.last n) < u)
    (heq : hit x A (t (Fin.last n)) = hit x A u) :
    ∃ q ∈ chains x A I (n + 1), q (Fin.last n) = u := by
  apply chain_snoc (chain_prefix ht (Nat.le_succ n)) hu
  · intro i
    exact (ht.2.1.monotone (Fin.le_last _)).trans_lt hlt
  · intro i hi
    rw [← heq]
    exact ht.2.2 _ _ hi

/-- Keep the last n terms, used when the truncated length would overflow. -/
theorem chain_drop_first {t : Fin (n + 1) → ℝ} (ht : t ∈ chains x A I (n + 1)) :
    (fun i : Fin n ↦ t i.succ) ∈ chains x A I n :=
  ⟨fun _ ↦ ht.1 _, fun _ _ hij ↦ ht.2.1 (Fin.succ_lt_succ_iff.mpr hij),
    fun i j hij ↦ ht.2.2 _ _ (by simp [hij])⟩

#print axioms chain_snoc
#print axioms chain_singleton
#print axioms chain_prefix
#print axioms chain_append
#print axioms chain_replace
#print axioms chain_drop_first

/-- Lemma 2.14 (lem:pieces), first argument. Two different chain positions
cannot belong to the same convex piece of constant membership. -/
theorem no_chain_of_partition {P : Set (Set ℝ)} (hP : P ∈ Part I)
    (hf : P.Finite) (hc : P.ncard ≤ M)
    (hparts : ∀ K ∈ P, Convex ℝ K ∧ (hit x A '' K).ncard = 1) :
    chains x A I (M + 1) = ∅ := by
  classical
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have chooseK (i : Fin (M + 1)) : ∃ K ∈ P, t i ∈ K := (hP.2 _ (ht.1 i)).exists
  choose K hK hmem using chooseK
  have hne (i j : Fin (M + 1)) (hij : i < j) : K i ≠ K j := by
    intro heq
    let k : Fin (M + 1) := ⟨i.val + 1, by omega⟩
    have hki : t k ∈ K i := by
      have hconn := convex_iff_ordConnected.mp (hparts _ (hK i)).1
      exact hconn.out (hmem i) (heq.symm ▸ hmem j : t j ∈ K i)
        ⟨ht.2.1.monotone (show i ≤ k from Nat.le_succ _),
          ht.2.1.monotone (show k ≤ j from hij)⟩
    obtain ⟨a, ha⟩ := ncard_eq_one.mp (hparts _ (hK i)).2
    have he (s : ℝ) (hs : s ∈ K i) : hit x A s = a :=
      mem_singleton_iff.mp (ha ▸ mem_image_of_mem (hit x A) hs : hit x A s ∈ {a})
    exact ht.2.2 i k rfl ((he _ (hmem i)).trans (he _ hki).symm)
  have hinj : Function.Injective K := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact (hne i j h he).elim
    · exact h
    · exact (hne j i h he.symm).elim
  have h := (ncard_le_ncard_of_injOn K (s := univ) (fun i _ ↦ hK i) hinj.injOn hf).trans hc
  rw [ncard_univ, Nat.card_fin] at h
  omega

/-- Lemma 2.14 (lem:pieces), end-lengths L(t). A value n stands for length n+1. -/
def Ends (x : ℝ → Point d) (A : Set (Point d)) (I : Set ℝ) (s : ℝ) (n : ℕ) : Prop :=
  ∃ t ∈ chains x A I (n + 1), t (Fin.last n) = s

/-- The truncated maximal length a(t) minus one. -/
def rank (x : ℝ → Point d) (A : Set (Point d)) (I : Set ℝ) (M : ℕ) (s : ℝ) : ℕ := by
  classical
  exact Nat.findGreatest (Ends x A I s) M

/-- The maximum is attained by a chain because a singleton is available. -/
theorem rank_attained (hs : s ∈ I) :
    Ends x A I s (rank x A I M s) ∧ rank x A I M s ≤ M := by
  classical
  exact ⟨Nat.findGreatest_spec (Nat.zero_le M) (chain_singleton hs : Ends x A I s 0),
    Nat.findGreatest_le _⟩

/-- Lemma 2.14 (lem:pieces), piece-count inequality with lengths shifted by one.
For a change of membership its increment is one, capped at M. -/
theorem rank_step (hs : s ∈ I) (hu : u ∈ I) (h : s < u) :
    rank x A I M s ≤ rank x A I M u ∧
    (hit x A s ≠ hit x A u → min M (rank x A I M s + 1) ≤ rank x A I M u) := by
  classical
  obtain ⟨⟨t, ht, he⟩, hle⟩ := rank_attained (x := x) (A := A) (M := M) hs
  have ht' : t (Fin.last _) < u := he.trans_lt h
  by_cases heq : hit x A s = hit x A u
  · have hq := chain_replace ht hu ht' (by rw [he, heq])
    exact ⟨Nat.le_findGreatest hle hq, fun hn ↦ (hn heq).elim⟩
  obtain ⟨q, hq, hu'⟩ := chain_append ht hu ht' (by rwa [he])
  have hi : min M (rank x A I M s + 1) ≤ rank x A I M u := by
    by_cases hlt : rank x A I M s + 1 ≤ M
    · rw [min_eq_right hlt]
      exact Nat.le_findGreatest hlt (show Ends x A I u _ from ⟨q, hq, hu'⟩)
    · have h' : M = rank x A I M s := by omega
      rw [min_eq_left (by omega)] -- use the suffix of length M+1
      have ha : Ends x A I u (rank x A I M s) :=
        ⟨_, chain_drop_first hq, hu'⟩
      exact h'.le.trans (Nat.le_findGreatest hle ha)
  exact ⟨(le_min hle (Nat.le_succ _)).trans hi, fun _ ↦ hi⟩

#print axioms no_chain_of_partition
#print axioms Ends
#print axioms rank
#print axioms rank_attained
#print axioms rank_step

/-- Lemma 2.14 (lem:pieces). The fibers of the longest length form the required partition. -/
theorem partition_of_no_chain (hI : I.OrdConnected) (h : chains x A I (M + 1) = ∅) :
    ∃ P ∈ Part I, P.Finite ∧ P.ncard ≤ M ∧
      ∀ K ∈ P, Convex ℝ K ∧ (hit x A '' K).ncard = 1 := by
  classical
  let a := rank x A I M
  have hlt (s : ℝ) (hs : s ∈ I) : a s < M := by
    obtain ⟨ha, hle⟩ := rank_attained (x := x) (A := A) (M := M) hs
    refine lt_of_le_of_ne hle ?_
    intro he
    change Ends x A I s (a s) at ha
    rw [he] at ha
    obtain ⟨t, ht, _⟩ := ha
    rw [h] at ht
    exact ht
  have mono : MonotoneOn a I := by
    intro s hs t ht hst
    rcases hst.eq_or_lt with rfl | hst
    · exact le_rfl
    · exact (rank_step hs ht hst).1
  have same (s t : ℝ) (hs : s ∈ I) (ht : t ∈ I) (hst : s < t) (he : a s = a t) :
      hit x A s = hit x A t := by
    by_contra hd
    have hstep : min M (a s + 1) ≤ a t := (rank_step hs ht hst).2 hd
    have hsm := hlt s hs
    omega
  let fiber := fun i : Fin M ↦ {s ∈ I | a s = i.val}
  let P := {K ∈ Set.range fiber | K.Nonempty}
  have hfin : (Set.range fiber).Finite := finite_range _
  have hcard : (Set.range fiber).ncard ≤ M := by
    rw [← image_univ]
    simpa only [ncard_univ, Nat.card_fin] using
      (ncard_image_le (f := fiber) (s := univ))
  have hsub : P ⊆ Set.range fiber := fun _ hK ↦ hK.1
  refine ⟨P, ⟨?_, ?_⟩, hfin.subset hsub, (ncard_le_ncard hsub hfin).trans hcard, ?_⟩
  · rintro _ ⟨⟨i, rfl⟩, hn⟩
    exact ⟨fun _ hs ↦ hs.1, hn⟩
  · intro t ht
    let i : Fin M := ⟨a t, hlt t ht⟩
    have hi : t ∈ fiber i := ⟨ht, rfl⟩
    refine ⟨fiber i, ⟨⟨⟨i, rfl⟩, t, hi⟩, hi⟩, ?_⟩
    rintro _ ⟨⟨⟨j, rfl⟩, _⟩, hj⟩
    exact congrArg fiber (Fin.ext hj.2.symm)
  · rintro _ ⟨⟨i, rfl⟩, u, hu⟩
    constructor
    · refine convex_iff_ordConnected.mpr ⟨?_⟩
      intro s hs t ht z hz
      have hzi := hI.out hs.1 ht.1 hz
      exact ⟨hzi, le_antisymm ((mono hzi ht.1 hz.2).trans ht.2.le)
        (hs.2.ge.trans (mono hs.1 hzi hz.1))⟩
    · apply ncard_eq_one.mpr
      refine ⟨hit x A u, Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_image_of_mem _ hu))⟩
      rintro _ ⟨t, ht, rfl⟩
      apply mem_singleton_iff.mpr
      rcases lt_trichotomy t u with htu | rfl | hut
      · exact same t u ht.1 hu.1 htu (ht.2.trans hu.2.symm)
      · rfl
      · exact (same u t hu.1 ht.1 hut (hu.2.trans ht.2.symm)).symm

/-- Lemma 2.14 (lem:pieces), counting constant pieces. The explicit finiteness
condition ensures that ncard is interpreted only for finite partitions. -/
theorem counting_constant_pieces (d M : ℕ+) (J : Set ℝ) (_hJ : J.Nonempty)
    (_hc : J.OrdConnected) (x : ℝ → Point d) (A : Set (Point d))
    (I : Set ℝ) (_hsub : I ⊆ J) (hblock : IsBlock J I) :
    chains x A I (M.val + 1) = ∅ ↔
    ∃ P ∈ Part I, P.Finite ∧ P.ncard ≤ M.val ∧
      ∀ K ∈ P, Convex ℝ K ∧ (hit x A '' K).ncard = 1 := by
  obtain ⟨s, _, t, _, _, rfl⟩ := hblock
  exact ⟨partition_of_no_chain ordConnected_Icc,
    fun ⟨_, hp, hf, hcard, hc⟩ ↦ no_chain_of_partition hp hf hcard hc⟩

#print axioms partition_of_no_chain
#print axioms counting_constant_pieces

/-- Lemma 2.24 (lem:tail-chain). Take a longest alternating chain on the open
tail. Any later point of opposite membership would extend that chain. -/
theorem incidence_on_tail (d M : ℕ+) (J : Set ℝ) (_hne : J.Nonempty)
    (ho : IsOpen J) (hc : J.OrdConnected) (s : ℝ) (hs : s ∈ J)
    (x : ℝ → Point d) (A : Set (Point d))
    (h : ∀ I, IsBlock J I → I ⊆ J ∩ Ioi s → chains x A I (M.val + 1) = ∅) :
    ∃ u ∈ J, ∀ v ∈ J ∩ Ioi u, ∀ w ∈ J ∩ Ioi u, hit x A v = hit x A w := by
  classical
  let D := J ∩ Ioi s
  let L := fun n : ℕ ↦ (chains x A D (n + 1)).Nonempty
  have h₀ : L 0 := by
    obtain ⟨l, r, hsr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hs)
    obtain ⟨t, hst, htr⟩ := exists_between hsr.2
    have ht : t ∈ D := ⟨hsub ⟨hsr.1.trans hst, htr⟩, hst⟩
    obtain ⟨q, hq, _⟩ := chain_singleton (x := x) (A := A) ht
    exact ⟨q, hq⟩
  have bound (n : ℕ) (hn : L n) : n < M.val := by
    by_contra! hi
    obtain ⟨t, ht⟩ := hn
    let q : Fin (M.val + 1) → ℝ := fun i ↦ t (i.castLE (Nat.succ_le_succ hi))
    have hq : q ∈ chains x A D (M.val + 1) := chain_prefix ht _
    let I := Icc (q 0) (q (Fin.last M.val))
    have hb : IsBlock J I :=
      ⟨_, (hq.1 0).1, _, (hq.1 (Fin.last M.val)).1, hq.2.1.monotone (Fin.le_last _), rfl⟩
    have hsub : I ⊆ D := (hc.inter ordConnected_Ioi).out (hq.1 0) (hq.1 _)
    have hqi : q ∈ chains x A I (M.val + 1) :=
      ⟨fun i ↦ ⟨hq.2.1.monotone (Fin.zero_le _), hq.2.1.monotone (Fin.le_last i)⟩, hq.2⟩
    rw [h I hb hsub] at hqi
    exact hqi
  let r := Nat.findGreatest L M.val
  obtain ⟨t, ht⟩ := (show L r from Nat.findGreatest_spec (Nat.zero_le M.val) h₀)
  let u := t (Fin.last r)
  have hu : u ∈ D := ht.1 _
  have same (v : ℝ) (hv : v ∈ J ∩ Ioi u) : hit x A u = hit x A v := by
    by_contra hdiff
    have hv' : v ∈ D := ⟨hv.1, lt_trans hu.2 hv.2⟩
    obtain ⟨q, hq, _⟩ := chain_append ht hv' hv.2 hdiff
    have hlong : L (r + 1) := ⟨q, hq⟩
    have hmax : r + 1 ≤ r := Nat.le_findGreatest (bound _ hlong).le hlong
    omega
  exact ⟨u, hu.1, fun v hv w hw ↦ (same v hv).symm.trans (same w hw)⟩

#print axioms incidence_on_tail

/-- Corollary 2.23 (cor:block-partition). The nonempty intersections of the
individual partitions give a common refinement, bounded by their product. -/
theorem common_refinement {𝓐 : Set (Set (Point d))} [Fintype 𝓐]
    (hpart : 𝓐 ∈ Part univ) (P : 𝓐 → Set (Set ℝ))
    (hp : ∀ a, P a ∈ Part I) (hf : ∀ a, (P a).Finite)
    (hconst : ∀ a, ∀ K ∈ P a, Convex ℝ K ∧ (hit x a.val '' K).ncard = 1) :
    ∃ Q ∈ Part I, Q.Finite ∧ Q.ncard ≤ ∏ a, (P a).ncard ∧
      ∀ K ∈ Q, Convex ℝ K ∧ ∃ A ∈ 𝓐, x '' K ⊆ A := by
  classical
  let instP : ∀ a : 𝓐, Fintype ↥(P a) := fun a ↦ (hf a).fintype
  let inters := fun f : (a : 𝓐) → ↥(P a) ↦ ⋂ a : 𝓐, (f a).val
  let Q := {K ∈ Set.range inters | K.Nonempty}
  have hfin : (Set.range inters).Finite := finite_range _
  have hsub : Q ⊆ Set.range inters := fun _ hK ↦ hK.1
  have hcard : (Set.range inters).ncard ≤ ∏ a, (P a).ncard := by
    rw [← image_univ]
    simpa only [ncard_univ, Nat.card_pi, Nat.card_coe_set_eq] using
      (ncard_image_le (f := inters) (s := univ))
  refine ⟨Q, ⟨?_, ?_⟩, hfin.subset hsub, (ncard_le_ncard hsub hfin).trans hcard, ?_⟩
  · rintro _ ⟨⟨f, rfl⟩, hn⟩
    obtain ⟨A, ha, _⟩ := (hpart.2 0 (mem_univ _)).exists
    let a : 𝓐 := ⟨A, ha⟩
    exact ⟨fun t ht ↦ ((hp a).1 _ (f a).property).1 (mem_iInter.mp ht a), hn⟩
  · intro t ht
    have hchoose (a : 𝓐) : ∃ k : ↥(P a), t ∈ k.val := by
      obtain ⟨k, hk, htk⟩ := ((hp a).2 _ ht).exists
      exact ⟨⟨k, hk⟩, htk⟩
    choose f hmem using hchoose
    have ht' : t ∈ inters f := mem_iInter.mpr hmem
    refine ⟨inters f, ⟨⟨⟨f, rfl⟩, t, ht'⟩, ht'⟩, ?_⟩
    rintro _ ⟨⟨⟨g, rfl⟩, _⟩, hg⟩
    have hgf : g = f := by
      funext a
      apply Subtype.ext
      exact ((hp a).2 _ ht).unique ⟨(g a).property, mem_iInter.mp hg a⟩
        ⟨(f a).property, hmem a⟩
    exact congrArg inters hgf
  · rintro _ ⟨⟨f, rfl⟩, s, hs⟩
    refine ⟨convex_iInter (fun a ↦ (hconst a _ (f a).property).1), ?_⟩
    obtain ⟨A, ha, hsa⟩ := (hpart.2 (x s) (mem_univ _)).exists
    let a : 𝓐 := ⟨A, ha⟩
    obtain ⟨b, hb⟩ := ncard_eq_one.mp (hconst a _ (f a).property).2
    have he (t : ℝ) (ht : t ∈ inters f) : hit x A t = b := by
      have hm := mem_image_of_mem (hit x a.val) (mem_iInter.mp ht a)
      rw [hb] at hm
      exact mem_singleton_iff.mp hm
    refine ⟨A, ha, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    by_contra hta
    have hh := (he s hs).trans (he t ht).symm
    simp [hit, hsa, hta] at hh

/-- Corollary 2.23 (cor:block-partition), finite partitions on a single restriction.
The lower-rank induction is not needed here. -/
theorem block_partition (d : ℕ+) (J : Set ℝ) (x : ℝ → Point d) (𝓕 : Set (Set ℝ))
    (h𝓕 : Time.IsTimeFilter J 𝓕) (𝓐 : Set (Set (Point d)))
    (hpart : 𝓐 ∈ Part univ) (hfin : 𝓐.Finite)
    (h : ∀ A ∈ 𝓐, ¬UnboundedAlternation J 𝓕 x A) :
    ∃ D ∈ 𝓕, ∃ M : ℕ+, ∀ I, IsBlock J I → I ⊆ D →
    ∃ P ∈ Part I, P.Finite ∧ P.ncard ≤ M.val ∧
      ∀ K ∈ P, Convex ℝ K ∧ ∃ A ∈ 𝓐, x '' K ⊆ A := by
  classical
  let instA := hfin.fintype
  have hA (a : 𝓐) : ∃ V ∈ 𝓕, ∃ N : ℕ+, ∀ I, IsBlock J I → I ⊆ V →
      chains x a.val I (N.val + 1) = ∅ := by
    have ha := h a.val a.property
    unfold UnboundedAlternation at ha
    push Not at ha
    obtain ⟨V, hv, r, hr, hno⟩ := ha
    refine ⟨V, hv, ⟨r, hr⟩, ?_⟩
    intro I hb hi
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    have hn := chain_prefix ht (Nat.le_succ r)
    have hempty := hno I hb hi
    exact (Set.not_nonempty_iff_eq_empty.mpr hempty) ⟨_, hn⟩
  choose V hv N hn using hA
  obtain ⟨D, hd, hDJ, hdv⟩ := h𝓕.restrictFinite h𝓕.self_mem V hv Finset.univ
  refine ⟨D, hd, ⟨∏ a : 𝓐, (N a).val, Finset.prod_pos (fun a _ ↦ (N a).property)⟩, ?_⟩
  intro I hb hi
  have hpieces (a : 𝓐) :=
    (counting_constant_pieces d (N a) J h𝓕.nonempty h𝓕.ordConnected x a.val I
      (hi.trans hDJ) hb).mp (hn a I hb (hi.trans (hdv _ (Finset.mem_univ _))))
  choose P hp hf hc hconst using hpieces
  obtain ⟨Q, hQ, hQf, hQc, hQp⟩ := common_refinement hpart P hp hf hconst
  exact ⟨Q, hQ, hQf, hQc.trans (Finset.prod_le_prod (fun a _ ↦ hc a)), hQp⟩

#print axioms common_refinement
#print axioms block_partition

end DefinableGradient.Blocks
