module

public import DefinableGradient.KPArcs
public import DefinableGradient.KPSelection

/-! # The Kurdyka–Parusiński application in Lemma 2.37 -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped NNReal
namespace DefinableGradient.KP
open OMinimal Formula Minimum

variable {S : OMinimal} {m r : ℕ} {E : Set (Point m)} {B : Point m → Set ℝ}
  {C : ℝ≥0}
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => singletonCoord '' (Icc (0 : ℝ) 1)

/-- Lemma 2.37 (pre:cover). A band adds one free
coordinate. Every other coordinate retains the required projected arc. -/
theorem Standard.arcs (hs : Standard C E r) (hd : S.DefSet E) :
    ∃ F : Finset (Fin m), F.card ≤ r ∧ ∀ i ∉ F, ∀ x ∈ E, ∀ y ∈ E,
      FullArc S (max 1 (C : ℝ)) (((C : ℝ) + 1) ^ m) E x y i := by
  induction hs with
  | point => exact ⟨∅, by simp, fun i ↦ Fin.elim0 i⟩
  | @graph m r E f base hf ih =>
    have hdf : S.DefScalar E f := hd
    obtain ⟨F,hF,h⟩ := ih (S.domain hdf)
    refine ⟨F.map Fin.castSuccEmb, by simpa using hF, ?_⟩
    intro i
    induction i using Fin.lastCases with
    | last =>
      rintro _ _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact base.graph_arc hf hdf hx hy
    | cast i =>
      rintro hi _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      have h' := h i (fun hit ↦ hi (Finset.mem_map.mpr ⟨i,hit,rfl⟩)) x hx y hy
      refine h'.inherit (pow_le_pow_right₀ (le_add_of_nonneg_left C.coe_nonneg)
        (Nat.le_succ m)) ?_ (f x) (f y)
      exact fun w hw ↦ ⟨f w,w,hw,rfl⟩
  | @band m r E B _ hi ih =>
    obtain ⟨F,hF,h⟩ := ih (hi.base_def hd)
    have hb (x : Point m) (hx : x ∈ E) : (B x).Nonempty := by
      cases hi with
      | full => exact univ_nonempty
      | above => exact nonempty_Ioi
      | below => exact nonempty_Iio
      | between _ _ hlt => exact nonempty_Ioo.mpr (hlt x hx)
    refine ⟨insert (Fin.last m) (F.map Fin.castSuccEmb),
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simpa using hF)), ?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => exact fun h ↦ (h (Finset.mem_insert_self _ _)).elim
    | cast i =>
      rintro hn _ ⟨x,hx,u,_,rfl⟩ _ ⟨y,hy,v,_,rfl⟩
      have h' := h i (fun hit ↦ hn (Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨i,hit,rfl⟩))) x hx y hy
      refine h'.inherit (pow_le_pow_right₀ (le_add_of_nonneg_left C.coe_nonneg)
        (Nat.le_succ m)) ?_ u v
      intro w hw
      obtain ⟨t,ht⟩ := hb w hw
      exact ⟨t,w,hw,t,ht,rfl⟩

/-- Lemma 2.37 (pre:cover). This is the implication
from the cited external decomposition to the exact family and all the
projected arcs. It does not assert that Proposition 1.4 has been proved. -/
theorem graph_pieces (h : Proposition14) (S : OMinimal) (n : ℕ+) (j : ℕ)
    (E : Set (Point n)) (hd : S.DefSet E) (he : dimension E ≤ (j : EReal))
    (hj : j < n.val) :
    ∃ P : Set ((Point n ≃ₗᵢ[ℝ] Point n) × Set (Point n)),
      P.Finite ∧ P.Nonempty ∧
      (∀ x, x ∈ insert 0 E ↔ ∃ q ∈ P, q.1 x ∈ q.2) ∧
      ∀ q ∈ P, S.DefSet q.2 ∧ q.2.Nonempty ∧
        ∃ (F : Finset (Fin n)) (A M : ℝ), F.card ≤ j ∧ 1 ≤ A ∧ 1 ≤ M ∧
          ∀ i ∉ F, ∀ x ∈ q.2, ∀ y ∈ q.2, FullArc S A M q.2 x y i := by
  obtain ⟨C,P,hP,hne,hcov,hc⟩ := select_cells h S n j E hd he hj
  refine ⟨P,hP,hne,hcov,?_⟩
  intro q hq
  obtain ⟨hdef,hn,r,hr,hs⟩ := hc q hq
  obtain ⟨F,hF,ha⟩ := hs.arcs hdef
  exact ⟨hdef,hn,F,_,_,hF.trans hr,le_max_left _ _,
    one_le_pow₀ (le_add_of_nonneg_left C.coe_nonneg),ha⟩

/-- Lemma 2.37 (pre:cover), eq:graph-K. Keep the arc in the projection
and both inequalities before replacing the product by K. -/
theorem FullArc.graphK {A M : ℝ} {x y : Point m} {i : Fin m}
    (harc : FullArc S A M E x y i) (hA : 1 ≤ A) :
    ∃ α : ℝ → Point i.val, ContinuousOn α I ∧ S.DefMap J (fun t ↦ α (t 0)) ∧
      MapsTo α I (before i '' E) ∧ eVariationOn α I < ⊤ ∧
      |x i - y i| ≤ A * (eVariationOn α I).toReal ∧
      A * (eVariationOn α I).toReal ≤ A * M * ‖before i (x - y)‖ := by
  obtain ⟨α,g,hα,hg,hdα,hdg,_,_,_,h₀,h₁,hm,hfin,hl,hs⟩ := harc
  have ha := zero_le_one.trans hA
  have hk := graph_arc_original S i.val A ha α g hα hg hdα hdg hfin hs
  rw [h₁,h₀,abs_sub_comm] at hk
  refine ⟨α,hα,hdα,?_,hfin,hk,?_⟩
  · intro t ht
    obtain ⟨w,hw,hw',_⟩ := hm t ht
    exact ⟨w,hw,hw'⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hl ha

/-- Lemma 2.37 (pre:cover). Verification of the
application of KP Proposition 1.4. The proof in `GraphCoverOriginal` instead
uses the single-set result `proposition14_needed` from `KPNonparametric`. -/
theorem application : Proposition14 → GraphCoverStatement := by
  intro h S n j E hd he hj
  obtain ⟨P,hP,hne,hcov,hc⟩ := graph_pieces h S n j E hd he hj
  have piece (q) (hq : q ∈ P) :
      ∃ (R : Point n ≃ₗᵢ[ℝ] Point n) (H : Point j → Point (n.val - j)),
        (S.DefMap univ H ∧ ∃ C, LipschitzWith C H) ∧
        ∀ x, q.1 x ∈ q.2 → ∃ u, SplitCoords (R x) u (H u) := by
    obtain ⟨hdef,hn,F,A,M,hF,hA,hM,harc⟩ := hc q hq
    let K := A * M
    have hp : Cover.PrefixBound q.2 F K := by
      intro x hx y hy i hi
      obtain ⟨_,_,_,_,_,hk,hl⟩ := (harc i hi x hx y hy).graphK hA
      exact hk.trans hl
    -- Enlarge F, telescope, permute, take the graph and apply 2.35.
    exact Cover.one_piece hj q.1 hdef hn hF
      (mul_nonneg (zero_le_one.trans hA) (zero_le_one.trans hM)) hp
  let _ : Fintype P := hP.fintype
  let _ : Nonempty P := hne.to_subtype
  let p : ℕ+ := ⟨Fintype.card P, Fintype.card_pos⟩
  let e : P ≃ Fin p := Fintype.equivFin P
  choose R H hH hR using (fun i : Fin p ↦ piece _ (e.symm i).property)
  refine ⟨p,R,H,hH,?_⟩
  intro x hx
  obtain ⟨q,hq,hxq⟩ := (hcov x).mp (mem_insert_of_mem _ hx)
  refine ⟨e ⟨q,hq⟩,hR _ x ?_⟩
  rwa [e.symm_apply_apply]

#print axioms Standard.arcs
#print axioms graph_pieces
#print axioms FullArc.graphK
#print axioms application

end DefinableGradient.KP
