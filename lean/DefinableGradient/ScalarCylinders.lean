module
public import DefinableGradient.ScalarPointSections
public import DefinableGradient.ScalarSections
public import DefinableGradient.ScalarBaseCell
public import DefinableGradient.ScalarCompatible
public import DefinableGradient.ScalarStack
public import DefinableGradient.RankJacobian

/-! # Cylindrical decomposition for alternation over a scalar fiber -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.ScalarCounts
open OMinimal Formula Minimum Generic

variable {S : OMinimal} {m p : ℕ} {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m}
    {U V : Set (Point m)} {h : Fin p → Point m → ℝ} {A : Set (Point (m + 1))}

/-- Lemma 2.39 (lem:scalar-crossing), restrict a total definable section
to a definable base, including the point base. -/
theorem scalar_on_base {f : Point m → ℝ} (hf : S.DefScalar univ f) (hU : S.DefSet U) :
    S.DefScalar U f := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact NormalChart.RankAux.point_def S U _
  exact S.defMap_subset hm one_pos hf hU (subset_univ _)

/-- Lemma 2.39 (lem:scalar-crossing), cylindrical compatibility persists
on a smaller base. -/
theorem StackCompatible.restrict (hA : StackCompatible U h A) (hs : V ⊆ U) :
    StackCompatible V h A := by
  constructor
  · intro i
    have hsub : stackSection V h i ⊆ stackSection U h i := image_mono hs
    exact (hA.1 i).imp (hsub.trans ·) (Disjoint.mono_left hsub)
  · intro k
    have hsub : stackBand V h k ⊆ stackBand U h k := by
      rintro _ ⟨x,hx,v,hv,rfl⟩
      exact ⟨x,hs hx,v,hv,rfl⟩
    exact (hA.2 k).imp (hsub.trans ·) (Disjoint.mono_left hsub)

/-- Lemma 2.39 (lem:scalar-crossing), the instance of cylindrical C¹
decomposition used at eq:scalar-signs. Both A and the zero section are
compatible with every section and intervening interval over the chosen cell. -/
theorem compatible_cylinder (ht : Time.IsTimeFilter J 𝓓)
    (hb : CompleteOpenType S J 𝓓 J b) (hA : S.DefSet A) :
    ∃ (U : Set (Point m)) (p : ℕ+) (h : Fin p → Point m → ℝ),
      S.DefSet U ∧ IsOpen U ∧ U.Nonempty ∧ OpenCellShape S U ∧ J ∩ b ⁻¹' U ∈ 𝓓 ∧
      (∀ i, S.DefScalar univ (h i)) ∧ (∀ i, ContDiffOn ℝ 1 (h i) U) ∧
      (∀ x ∈ U, StrictMono (fun i ↦ h i x)) ∧ StackCompatible U h A ∧
        StackCompatible U h {z | z (Fin.last m) = 0} := by
  have sections : ∃ (D : Set (Point m)) (p : ℕ+) (h : Fin p → Point m → ℝ),
      IsOpen D ∧ S.DefSet D ∧ J ∩ b ⁻¹' D ∈ 𝓓 ∧ (∀ i, S.DefScalar univ (h i)) ∧
      (∀ i, ContDiffOn ℝ 1 (h i) D) ∧ ∀ x ∈ D, StrictMono (fun i ↦ h i x) ∧
        range (fun i ↦ h i x) =
          insert 0 (frontier {t : ℝ | concatenate x (singletonCoord t) ∈ A}) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨p,h,hd,hc,he⟩ := ordered_point_sections hA
      exact ⟨univ,p,h,isOpen_univ,S.all_zero _,by simpa using ht.self_mem,hd,hc,fun x _ ↦ he x⟩
    exact ordered_sections hm ht hb hA
  obtain ⟨D,p,h,_,hD,hl,hd,hc,he⟩ := sections
  obtain ⟨W,hW,_,hdW,hlW,ha⟩ := compatible_stack ht hb hA hD hl
    (fun i ↦ scalar_on_base (hd i) hD) (fun x hx ↦ (he x hx).1) (by
      intro x hx v hv
      change v ∈ range (fun i ↦ h i x)
      rw [(he x hx).2]
      exact mem_insert_of_mem 0 hv)
  let Z : Set (Point (m + 1)) := {z | z (Fin.last m) = 0}
  have hZ : S.DefSet Z := (coord (Fin.last m)).eq (Formula.const 0) S
  obtain ⟨V,hV,hoV,hdV,hlV,hz⟩ := compatible_stack ht hb hZ hdW hlW
    (fun i ↦ scalar_on_base (hd i) hdW) (fun x hx ↦ (he x (hW hx)).1) (by
      intro x hx v hv
      have e : {t : ℝ | concatenate x (singletonCoord t) ∈ Z} = {0} := by
        ext t
        have he : concatenate x (singletonCoord t) (Fin.last m) = t :=
          Fin.append_right _ _ (0 : Fin 1)
        exact (congrArg (· = 0) he).to_iff
      rw [e] at hv
      have h0 : v ∈ ({0} : Set ℝ) := by simpa using frontier_subset_closure hv
      rw [mem_singleton_iff] at h0
      subst v
      change 0 ∈ range (fun i ↦ h i x)
      rw [(he x (hW hx)).2]
      exact mem_insert _ _)
  obtain ⟨B,hB,hdB,hoB,hne,hcell,hlB⟩ := late_base_cell ht hb hdV hoV hlV
  have hBD := (hB.trans hV).trans hW
  exact ⟨B,p,h,hdB,hoB,hne,hcell,hlB,hd,fun i ↦ (hc i).mono hBD,
    fun x hx ↦ (he x (hBD hx)).1,ha.restrict (hB.trans hV),hz.restrict hB⟩

/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-signs follows from the
ordered cells, their compatibility and the common late open base. -/
theorem sign_graphs : SignGraphsStatement := by
  intro S m J 𝓓 ht A hA b hb
  obtain ⟨U,p,h,hd,ho,_,_,hl,hh,hc,hord,ha,_⟩ := compatible_cylinder ht hb hA
  exact sign_graphs_of_stack ho hd hl (fun i ↦ scalar_on_base (hh i) hd) hc hord ha

#print axioms scalar_on_base
#print axioms StackCompatible.restrict
#print axioms compatible_cylinder
#print axioms sign_graphs

end DefinableGradient.ScalarCounts
