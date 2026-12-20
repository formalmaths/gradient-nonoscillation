module

public import DefinableGradient.WorkPrimitiveLength

/-! # Definable endpoints and the fixed positive strip -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkPrimitive
open Matrix OMinimal Formula Minimum NormalChart

open Cover

variable {S : OMinimal} {m : ℕ+} {U V : Set (Point m)} {T : Set (Set (Point m))}
  {M : ℝ} {f D : Point m × ℝ → ℝ}

/-- Lemma 3.29 (lem:work-primitive, it:primitive-strip), choose the two
endpoints simultaneously in the definable family of closed subintervals. -/
theorem endpoints {A : Point m → Set ℝ} {δ : ℝ}
    (hd : ScalarFamily S A) (hv : S.DefSet V)
    (he : ∀ y ∈ V, ∃ a b : ℝ, δ ≤ b - a ∧ Icc a b ⊆ A y) :
    ∃ a b : Point m → ℝ, S.DefScalar V a ∧ S.DefScalar V b ∧
      ∀ y ∈ V, δ ≤ b y - a y ∧ Icc (a y) (b y) ⊆ A y := by
  let P := fun y ↦ {z : Point 2 | δ ≤ z 1 - z 0 ∧ ∀ v : ℝ, v ∈ Icc (z 0) (z 1) → v ∈ A y}
  have hp : Fibers S P := by
    let ha := second m.val 2 0
    let hb := second m.val 2 1
    let hx := second (m.val + 2) 1 0
    refine Test.conj ((Formula.const δ).le (hb.sub ha) S) ?_
    apply all_reals (by omega)
    exact both ((((ha.lift 1).le hx S).conj (hx.le (hb.lift 1) S)))
      (hd.test (Nat.succ_pos _) ((first m.val 2).lift 1) hx)
  have hn (y) (hy : y ∈ V) : (P y).Nonempty := by
    obtain ⟨a,b,hab,hs⟩ := he y hy
    exact ⟨WithLp.toLp 2 ![a,b],hab,fun _ h ↦ hs h⟩
  obtain ⟨w,hw,hh⟩ := hp.choice m.pos (by decide) hv hn
  exact ⟨fun y ↦ w y 0,fun y ↦ w y 1,RankAux.coord_def m.pos (by decide) hw 0,
    RankAux.coord_def m.pos (by decide) hw 1,fun y hy ↦
      ⟨(hh y hy).1,fun _ h ↦ (hh y hy).2 _ h⟩⟩

/-- Lemma 3.29 (lem:work-primitive, it:primitive-strip), apply 3.5 to
both bounded endpoints. A common member on which each moves by at most
δ/4 leaves a fixed interval of positive length. -/
theorem common_interval {A : Point m → Set ℝ} {s t δ : ℝ}
    (hT : CompleteOpenFamily S U T) (hv : V ∈ T) (hs : 0 ≤ s) (ht : t ≤ 1)
    (hδ : 0 < δ) (hd : ScalarFamily S A) (hsub : ∀ y ∈ V, A y ⊆ Ioo s t)
    (he : ∀ y ∈ V, ∃ a b : ℝ, δ ≤ b - a ∧ Icc a b ⊆ A y) :
    ∃ l ∈ Ioo s t, ∃ h ∈ Ioo s t, ∃ E ∈ T, l < h ∧ E ⊆ V ∧ ∀ y ∈ E, Icc l h ⊆ A y := by
  obtain ⟨a,b,ha,hb,hh⟩ := endpoints hd (hT.members V hv).2 he
  have hv' (y) (hy : y ∈ V) : |a y| ≤ 1 ∧ |b y| ≤ 1 := by
    obtain ⟨hle,hi⟩ := hh y hy
    have hab : a y ≤ b y := by linarith
    have h := (hi.trans (hsub y hy)).trans (Ioo_subset_Ioo hs ht)
    have h1 := h (left_mem_Icc.mpr hab)
    have h2 := h (right_mem_Icc.mpr hab)
    rw [abs_of_pos h1.1,abs_of_pos h2.1]
    exact ⟨h1.2.le,h2.2.le⟩
  have hp : 0 < δ/4 := by positivity
  obtain ⟨F,hF,hf',hf⟩ := scalar_cauchy hT hv (fun y hy ↦ (hv' y hy).1) ha hp
  obtain ⟨G,hG,_,hg⟩ := scalar_cauchy hT hv (fun y hy ↦ (hv' y hy).2) hb hp
  obtain ⟨u,hu⟩ := hT.member_nonempty (hT.inter_mem hF hG)
  let l := a u + δ/4
  let h := b u - δ/4
  have hlt : l < h := by unfold l h; linarith [(hh u (hf' hu.1)).1]
  have hin (y) (hy : y ∈ F ∩ G) : Icc l h ⊆ A y := by
    have hl : a y ≤ l := by unfold l; linarith [(abs_le.mp (hf _ hy.1 _ hu.1)).2]
    have hr : h ≤ b y := by unfold h; linarith [(abs_le.mp (hg _ hy.2 _ hu.2)).1]
    exact (Icc_subset_Icc hl hr).trans (hh y (hf' hy.1)).2
  have hi := (hin u hu).trans (hsub u (hf' hu.1))
  exact ⟨l,hi (left_mem_Icc.mpr hlt.le),h,hi (right_mem_Icc.mpr hlt.le),
    _,hT.inter_mem hF hG,hlt,inter_subset_left.trans hf',hin⟩

#print axioms endpoints
#print axioms common_interval

end DefinableGradient.Levels.WorkPrimitive
