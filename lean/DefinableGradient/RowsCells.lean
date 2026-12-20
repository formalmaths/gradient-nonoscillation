module

public import DefinableGradient.RowsChoice
public import DefinableGradient.FrameSmooth
public import DefinableGradient.ScalarBaseCell

/-! # Full-dimensional C² cells for row selection -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Rows
open OMinimal Formula Minimum

open Generic Cover

/-- Lemma 3.10 (lem:rows). Shape of a full-dimensional cylindrical
C² cell. Nonemptiness is established for the selected member by the filter. -/
inductive SmoothCell (S : OMinimal) : {m : ℕ} → Set (Point m) → Prop
  | point : SmoothCell S (univ : Set (Point 0))
  | interval {I : Set (Point 1)} (hc : Convex ℝ I) (ho : IsOpen I) : SmoothCell S I
  | strip {m : ℕ} {D : Set (Point m)} (base : SmoothCell S D)
      (a b : Bool) {f g : Point m → ℝ} (hf : S.DefScalar univ f) (hg : S.DefScalar univ g)
      (hc : ContDiffOn ℝ 2 f D) (he : ContDiffOn ℝ 2 g D)
      (hlt : a = true → b = true → ∀ x ∈ D, f x < g x) : SmoothCell S (band D a b f g)

/-- Lemma 3.10 (lem:rows), one-dimensional open base cells. -/
theorem line_pieces {S : OMinimal} {U : Set (Point 1)} (hd : S.DefSet U) (ho : IsOpen U) :
    DensePieces (fun W ↦ S.DefSet W ∧ IsOpen W ∧ SmoothCell S W) U := by
  obtain ⟨T,hT,hc,heq⟩ := S.line ((S.defSet_pos one_pos _).mp hd)
  let _ := hT.to_subtype
  let F (I : T) := singletonCoord '' I.val
  have hdef (I : T) : S.DefSet (F I) := Arc.real_range S (hc _ I.property)
  have hconv (I : T) : Convex ℝ (F I) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    exact ⟨_,hc _ I.property hx hy ha hb hab,rfl⟩
  have hs (I : T) : F I ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact (show x ∈ singletonCoord ⁻¹' U by rw [← heq]; exact ⟨I.val,I.property,hx⟩)
  have hcover (x : Point 1) (hx : x ∈ U) : ∃ I : T, x ∈ F I := by
    have he : singletonCoord (x 0) = x := by ext i; rw [Fin.fin_one_eq_zero i]; rfl
    have h : x 0 ∈ ⋃₀ T := by rw [heq,mem_preimage,he]; exact hx
    obtain ⟨I,hI,ht⟩ := h
    exact ⟨⟨I,hI⟩,x 0,ht,he⟩
  obtain ⟨P,hP,h,hdense⟩ := interior_cover ho hdef hs hcover
  refine ⟨P,hP,?_,hdense⟩
  intro W hW
  obtain ⟨hsub,I,rfl⟩ := h W hW
  exact ⟨hsub,S.interior_def (hdef I),isOpen_interior,
    .interval (hconv I).interior isOpen_interior⟩

/-- Lemma 3.10 (lem:rows), construct a finite family of open
cylindrical C² cells dense in any open definable base. -/
theorem smooth_cells (S : OMinimal) (m : ℕ) (U : Set (Point m))
    (hd : S.DefSet U) (ho : IsOpen U) :
    DensePieces (fun W ↦ S.DefSet W ∧ IsOpen W ∧ SmoothCell S W) U := by
  induction m with
  | zero =>
    rcases U.eq_empty_or_nonempty with rfl | h
    · exact ⟨∅,finite_empty,by simp,empty_subset _⟩
    rw [h.eq_univ] at *
    refine ⟨{univ},finite_singleton _,?_,by simp⟩
    rintro _ (rfl : _ = univ)
    exact ⟨Subset.rfl,S.all_zero _,isOpen_univ,.point⟩
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact line_pieces hd ho
    refine (open_bands hm hd ho).bind ?_
    rintro _ _ ⟨D,a,b,f,g,hD,hopen,hf,hg,hc,he,hlt,_,_,rfl⟩
    obtain ⟨D₁,h₁,hf'⟩ := scalar_smooth hm hopen hD (RankAux.restrict_def hD hf) 2
    obtain ⟨D₂,h₂,hg'⟩ := scalar_smooth hm hopen hD (RankAux.restrict_def hD hg) 2
    have h₃ := h₁.inter h₂
    have hp : DensePieces (fun W ↦ W ⊆ D₁ ∩ D₂ ∧ S.DefSet W ∧ IsOpen W ∧ SmoothCell S W) D := by
      obtain ⟨T,hT,h,hdense⟩ := ih _ h₃.defSet h₃.op
      exact ⟨T,hT,fun W hw ↦ ⟨(h W hw).1.trans h₃.sub,h W hw⟩,
        h₃.dense.trans (closure_minimal hdense isClosed_closure)⟩
    apply lift_band hp hc.continuousOn he.continuousOn
    rintro W hw ⟨hs,hdw,how,hcell⟩
    exact ⟨band_def hm hdw _ _ hf hg,
      band_open how _ _ (hc.continuousOn.mono hw) (he.continuousOn.mono hw),
      .strip hcell a b hf hg (hf'.mono (hs.trans inter_subset_left))
        (hg'.mono (hs.trans inter_subset_right)) (fun ha hb x hx ↦ hlt ha hb x (hw hx))⟩

/-- Lemma 3.10 (lem:rows), the full-dimensional part of C² cell decomposition
for a definable map, restricted to the complete open family. -/
theorem smooth_cell {S : OMinimal} {m : ℕ+} {p : ℕ} {U V : Set (Point m)}
    {𝓣 : Set (Set (Point m))} {g : Point m → Point p}
    (hT : CompleteOpenFamily (m := m) S U 𝓣) (hv : V ∈ 𝓣) (hp : 0 < p) (hg : S.DefMap V g) :
    ∃ W ∈ 𝓣, W ⊆ V ∧ S.DefSet W ∧ IsOpen W ∧ SmoothCell S W ∧ ContDiffOn ℝ 2 g W := by
  have hi := hT.interior_mem hv
  have hd := (hT.members _ hi).2
  obtain ⟨A,ha,hs⟩ := FrameSmooth.smooth m.pos hp isOpen_interior hd
    (S.defMap_subset m.pos hp hg hd interior_subset) 2
  obtain ⟨T,ht,h,hdense⟩ := smooth_cells S m.val A ha.defSet ha.op
  let _ := ht.to_subtype
  have hd' : S.DefSet (⋃₀ T) := by
    have ht' : Test S (fun x ↦ ∃ C : T, x ∈ C.val) :=
      Test.ex _ (fun C ↦ (h _ C.property).2.1)
    exact iff_test ht' (fun x ↦ by simp)
  have hgood : Good S A (⋃₀ T) := ⟨sUnion_subset (fun _ hw ↦ (h _ hw).1),
    isOpen_sUnion (fun _ hw ↦ (h _ hw).2.2.1),hd',hdense⟩
  have hsub := (ha.trans hgood).sub.trans (hT.members _ hi).1
  have hu := (hT.choice _ hsub hd').resolve_right (fun hc ↦ by
    have he := hT.inter_mem hi hc
    have eq : interior V ∩ (U \ ⋃₀ T) = interior V \ ⋃₀ T := by
      ext x
      exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,(hT.members _ hi).1 h.1,h.2⟩⟩
    rw [eq] at he
    exact (ha.trans hgood).exceptional.ne (hT.full _ he))
  obtain ⟨W,hw⟩ := finite_case hT hu (A := fun W : T ↦ W.val)
    (fun W ↦ (subset_sUnion_of_mem W.property).trans hsub)
    (fun W ↦ (h _ W.property).2.1) (by simp)
  obtain ⟨hwA,hw'⟩ := h _ W.property
  exact ⟨_,hw,hwA.trans (ha.sub.trans interior_subset),hw'.1,hw'.2.1,hw'.2.2,
    hs.mono hwA⟩

#print axioms SmoothCell
#print axioms line_pieces
#print axioms smooth_cells
#print axioms smooth_cell

end DefinableGradient.NormalChart.Rows
