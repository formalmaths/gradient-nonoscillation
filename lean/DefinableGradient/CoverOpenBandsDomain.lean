module

public import DefinableGradient.CoverOpenBandsPair
public import DefinableGradient.CoverBands

/-! # Definability of the base of each candidate band -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cover
open Formula Minimum OMinimal
variable {m : ℕ} {S : OMinimal} {U : Set (Point (m + 1))} {V : Set (Point m)}

/-- Lemma 2.37 (pre:cover), the tests for one pair of candidate endpoints.
Only the finite endpoints need to lie in the frontier. -/
def AdmissibleInterval (U : Set (Point (m + 1))) (a b : Bool)
    (x : Point m) (u v : ℝ) : Prop :=
  (a = true → b = true → u < v) ∧
  (a = true → concatenate x (singletonCoord u) ∈ frontier U) ∧
  (b = true → concatenate x (singletonCoord v) ∈ frontier U) ∧
  ∀ t : ℝ, (a = true → u < t) → (b = true → t < v) → concatenate x (singletonCoord t) ∈ U

/-- Lemma 2.37 (pre:cover), use a universally quantified scalar to check
that the open interval between the two endpoints is contained in the fiber. -/
theorem admissible_interval_test (hd : S.DefSet U) (a b : Bool)
    {k : ℕ} (hk : 0 < k) {x : Point k → Point m} {u v : Point k → ℝ}
    (hx : Tuple x) (hu : Term u) (hv : Term v) :
    Test S (fun z ↦ AdmissibleInterval U a b (x z) (u z) (v z)) := by
  have hflag (q : Bool) (n : ℕ) : Test S (fun _ : Point n ↦ q = true) := by
    cases q
    · simpa using (Test.true_test S n).neg
    · simpa using Test.true_test S n
  have hfr := OMinimal.frontier_def hd
  apply Test.conj (both (hflag a k) (both (hflag b k) (hu.lt hv S)))
  apply Test.conj (both (hflag a k) ((hx.cat hu.single).mem hk (Nat.succ_pos _) hfr))
  apply Test.conj (both (hflag b k) ((hx.cat hv.single).mem hk (Nat.succ_pos _) hfr))
  apply all_reals hk
  have ht := second k 1 0
  exact both (both (hflag a _) ((hu.lift 1).lt ht S))
    (both (both (hflag b _) (ht.lt (hv.lift 1) S))
      (((hx.lift 1).cat ht.single).mem (Nat.succ_pos _) (Nat.succ_pos _) hd))

/-- Lemma 2.37 (pre:cover), substitute total definable endpoint functions
into the interval test, then intersect with the good open domain. -/
theorem band_domain_def (hm : 0 < m) (hd : S.DefSet U) (hV : S.DefSet V) (a b : Bool)
    {f g : Point m → ℝ} (hf : S.DefScalar univ f) (hg : S.DefScalar univ g) :
    S.DefSet {x ∈ V | AdmissibleInterval U a b x (f x) (g x)} := by
  have h : Test S (fun x ↦ ∃ u v : ℝ, u = f x ∧ v = g x ∧ AdmissibleInterval U a b x u v) := by
    apply exists_real hm
    apply exists_real (Nat.succ_pos _)
    have hx := (first m 1).lift 1
    have hu := (second m 1 0).lift 1
    have hv := second (m + 1) 1 0
    have h1 := scalar hf (Nat.succ_pos _) hm hx hu
    have h2 := scalar hg (Nat.succ_pos _) hm hx hv
    simp only [mem_univ,true_and] at h1 h2
    exact h1.conj (h2.conj (admissible_interval_test hd a b (Nat.succ_pos _) hx hu hv))
  apply Test.conj (show Test S (fun x ↦ x ∈ V) from hV)
  exact iff_test h fun _ ↦ by simp

/-- Lemma 2.37 (pre:cover), restricting the domain to its interior gives
a band with smooth endpoint functions and the required frontier condition. -/
theorem interior_band (hm : 0 < m) (hd : S.DefSet U) (hV : S.DefSet V) (a b : Bool)
    {f g : Point m → ℝ} (hf : S.DefScalar univ f) (hg : S.DefScalar univ g)
    (hcf : ContDiffOn ℝ 1 f V) (hcg : ContDiffOn ℝ 1 g V) :
    let D := {x ∈ V | AdmissibleInterval U a b x (f x) (g x)}
    let W := band (interior D) a b f g
    W ⊆ U ∧ OpenBand S U W := by
  intro D W
  have hs : interior D ⊆ V := fun _ h ↦ (interior_subset h).1
  constructor
  · rintro _ ⟨x,hx,t,ht,ht',rfl⟩
    exact (interior_subset hx).2.2.2.2 t ht ht'
  refine ⟨interior D,a,b,f,g,S.interior_def (band_domain_def hm hd hV a b hf hg),
    isOpen_interior,hf,hg,hcf.mono hs,hcg.mono hs,?_,?_,?_,rfl⟩
  · exact fun ha hb _ hx ↦ (interior_subset hx).2.1 ha hb
  · exact fun ha _ hx ↦ (interior_subset hx).2.2.1 ha
  · exact fun hb _ hx ↦ (interior_subset hx).2.2.2.1 hb

#print axioms interior_band
#print axioms AdmissibleInterval
#print axioms admissible_interval_test
#print axioms band_domain_def

end DefinableGradient.Cover
