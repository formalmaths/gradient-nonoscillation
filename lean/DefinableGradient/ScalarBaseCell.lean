module
public import DefinableGradient.CoverBandLift
public import DefinableGradient.CoverOpenBands
public import DefinableGradient.ScalarCollar
public import DefinableGradient.ArcDef

/-! # Cylindrical decomposition for alternation over a scalar fiber -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.ScalarCounts
open OMinimal Formula Minimum Generic

open Cover

/-- Lemma 2.39 (lem:scalar-crossing). Shape of a full-dimensional cylindrical
C¹ cell. Nonemptiness is established for the selected member by the filter. -/
inductive OpenCellShape (S : OMinimal) : {m : ℕ} → Set (Point m) → Prop
  | point : OpenCellShape S (univ : Set (Point 0))
  | interval {I : Set (Point 1)} (hc : Convex ℝ I) (ho : IsOpen I) : OpenCellShape S I
  | strip {m : ℕ} {D : Set (Point m)} (base : OpenCellShape S D)
      (a b : Bool) {f g : Point m → ℝ} (hf : S.DefScalar univ f) (hg : S.DefScalar univ g)
      (hc : ContDiffOn ℝ 1 f D) (he : ContDiffOn ℝ 1 g D)
      (hlt : a = true → b = true → ∀ x ∈ D, f x < g x) : OpenCellShape S (band D a b f g)

/-- Lemma 2.39 (lem:scalar-crossing), one-dimensional open base cells. -/
theorem line_cells {S : OMinimal} {U : Set (Point 1)} (hd : S.DefSet U) (ho : IsOpen U) :
    DensePieces (fun W ↦ S.DefSet W ∧ IsOpen W ∧ OpenCellShape S W) U := by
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

/-- Lemma 2.39 (lem:scalar-crossing), construct a finite family of open
cylindrical C¹ cells dense in any open definable base. -/
theorem open_base_cells (S : OMinimal) (m : ℕ) (U : Set (Point m))
    (hd : S.DefSet U) (ho : IsOpen U) :
    DensePieces (fun W ↦ S.DefSet W ∧ IsOpen W ∧ OpenCellShape S W) U := by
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
    · exact line_cells hd ho
    refine (open_bands hm hd ho).bind ?_
    rintro _ _ ⟨D,a,b,f,g,hD,hopen,hf,hg,hc,he,hlt,_,_,rfl⟩
    apply lift_band (ih D hD hopen) hc.continuousOn he.continuousOn
    rintro W hw ⟨hdw,how,hcell⟩
    exact ⟨band_def hm hdw _ _ hf hg,
      band_open how _ _ (hc.continuousOn.mono hw) (he.continuousOn.mono hw),
      .strip hcell a b hf hg (hc.mono hw) (he.mono hw) (fun ha hb x hx ↦ hlt ha hb x (hw hx))⟩

/-- Lemma 2.39 (lem:scalar-crossing), completeness selects a full-dimensional
base cell. The discarded subset has empty interior and hence smaller dimension. -/
theorem late_base_cell {S : OMinimal} {m : ℕ} {J : Set ℝ} {𝓓 : Set (Set ℝ)}
    {b : ℝ → Point m} {U : Set (Point m)} (ht : Time.IsTimeFilter J 𝓓)
    (hb : CompleteOpenType S J 𝓓 J b) (hd : S.DefSet U) (ho : IsOpen U)
    (hl : J ∩ b ⁻¹' U ∈ 𝓓) :
    ∃ W ⊆ U, S.DefSet W ∧ IsOpen W ∧ W.Nonempty ∧ OpenCellShape S W ∧ J ∩ b ⁻¹' W ∈ 𝓓 := by
  obtain ⟨T,hT,hh,hdense⟩ := open_base_cells S m U hd ho
  let _ := hT.to_subtype
  have hdef : S.DefSet (⋃₀ T) := by
    have h : Test S (fun x ↦ ∃ W : T, x ∈ W.val) :=
      Test.ex (fun W : T ↦ fun x ↦ x ∈ W.val) (fun W ↦ (hh W.val W.property).2.1)
    exact iff_test h (fun x ↦ by simp)
  have hthin : interior (U \ ⋃₀ T) = ∅ := by
    rw [Set.sdiff_eq,interior_inter,interior_compl]
    exact eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.2 (hdense (interior_subset h.1))
  have hlate := late_remove ht hb hd hdef hl hthin
  have hs : ∃ W : T, J ∩ b ⁻¹' W.val ∈ 𝓓 := by
    by_contra! h
    have havoid (W : T) := (hb W.val (hh _ W.property).2.1).1.resolve_left (h W)
    classical
    let _ := Fintype.ofFinite T
    obtain ⟨H,hH,hsub,hdis⟩ := ht.restrictFinite hlate _ havoid Finset.univ
    obtain ⟨t,htH⟩ := ne_empty_iff_nonempty.mp (show H ≠ ∅ from fun e ↦ ht.proper (e ▸ hH))
    obtain ⟨htJ,W,hW,htW⟩ := hsub htH
    exact (hdis ⟨W,hW⟩ (Finset.mem_univ _) htH).2 ⟨htJ,htW⟩
  obtain ⟨W,hlW⟩ := hs
  obtain ⟨t,_,hx⟩ := ne_empty_iff_nonempty.mp
    (show J ∩ b ⁻¹' W.val ≠ ∅ from fun e ↦ ht.proper (e ▸ hlW))
  obtain ⟨hsub,hD,hO,hC⟩ := hh _ W.property
  exact ⟨W.val,hsub,hD,hO,⟨b t,hx⟩,hC,hlW⟩

#print axioms OpenCellShape
#print axioms line_cells
#print axioms open_base_cells
#print axioms late_base_cell

end DefinableGradient.ScalarCounts
