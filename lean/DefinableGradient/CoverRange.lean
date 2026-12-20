module

public import DefinableGradient.CoverFamily
public import DefinableGradient.SliceCoordinates

/-! # Finite ranges by sampling vertical intervals over a dense open base -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

open Formula OMinimal Minimum
variable {m : ℕ} {S : OMinimal} {U : Set (Point (m + 1))} {V : Set (Point m)}

/-- Lemma 2.37 (pre:cover), take a section through an open definable set.
Restrict the base to the points where that section lies in the set. -/
theorem section_domain (hm : 0 < m) (hd : S.DefSet U) (ho : IsOpen U)
    (hv : Generic.Good S univ V) {f : Point m → ℝ} (hf : S.DefScalar univ f)
    (hc : ContinuousOn f V) :
    let φ (x : Point m) := concatenate x (singletonCoord (f x))
    IsOpen (V ∩ φ ⁻¹' U) ∧ S.DefSet (V ∩ φ ⁻¹' U) ∧ ContinuousOn φ V := by
  intro φ
  have hφ : ContinuousOn φ V :=
    (splitHomeo m).continuous.comp_continuousOn (continuousOn_id.prodMk hc)
  have hop : IsOpen (V ∩ φ ⁻¹' U) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact inter_mem (hv.op.mem_nhds hx.1)
      ((hφ.continuousAt (hv.op.mem_nhds hx.1)) (ho.mem_nhds hx.2))
  have htest : Test S (fun x ↦ ∃ t : ℝ, (x ∈ (univ : Set (Point m)) ∧ t = f x) ∧
      concatenate x (singletonCoord t) ∈ U) :=
    exists_real hm ((scalar hf (Nat.succ_pos _) hm (first m 1) (second m 1 0)).conj
      (((first m 1).cat (second m 1 0).single).mem (Nat.succ_pos _) (Nat.succ_pos _) hd))
  have hpre : Test S (fun x ↦ φ x ∈ U) := iff_test htest (by
    intro x
    constructor
    · rintro ⟨t,⟨_,rfl⟩,h⟩
      exact h
    · exact fun h ↦ ⟨f x,⟨trivial,rfl⟩,h⟩)
  exact ⟨hop,(show Test S (fun x ↦ x ∈ V) from hv.defSet).conj hpre,hφ⟩

/-- Lemma 2.37 (pre:cover), every value of a continuous natural-valued
function on an open set occurs over any dense set of base points. -/
theorem dense_values (ho : IsOpen U) (hv : Dense V)
    {g : Point (m + 1) → ℕ} (hg : ContinuousOn g U) (z) (hz : z ∈ U) :
    ∃ x ∈ V, ∃ t : ℝ, concatenate x (singletonCoord t) ∈ U ∧
      g (concatenate x (singletonCoord t)) = g z := by
  let p := (splitHomeo m).symm z
  have hp : splitHomeo m p = z := (splitHomeo m).apply_symm_apply z
  let φ (x : Point m) := splitHomeo m (x,p.2)
  have hc : Continuous φ := (splitHomeo m).continuous.comp
    (continuous_id.prodMk (continuous_const (y := p.2)))
  have ht : Tendsto φ (𝓝 p.1) (𝓝 z) := by
    rw [← hp]
    exact hc.continuousAt
  have hn : ∀ᶠ x in 𝓝 p.1, φ x ∈ U ∧ g (φ x) = g z := by
    have hg' := (hg.continuousAt (ho.mem_nhds hz)).tendsto.comp ht
    exact (ht.eventually (ho.eventually_mem hz)).and
      (hg'.eventually ((isOpen_discrete {g z}).eventually_mem (mem_singleton _)))
  obtain ⟨x,hx,h⟩ := mem_closure_iff_nhds.mp (hv p.1) _ hn
  exact ⟨x,h,p.2,hx⟩

/-- Lemma 2.37 (pre:cover), the finite-range induction step. The sample
heights only have to hit each interval component of each fiber over V. -/
theorem range_step (hm : 0 < m) (hd : S.DefSet U) (ho : IsOpen U)
    (hv : Generic.Good S univ V) {N : ℕ} {f : Fin N → Point m → ℝ}
    (hf : ∀ i, S.DefScalar univ (f i)) (hc : ∀ i, ContinuousOn (f i) V)
    (hs : ∀ x ∈ V, ∀ t : ℝ, concatenate x (singletonCoord t) ∈ U →
      ∃ i, ∀ y ∈ uIcc t (f i x), concatenate x (singletonCoord y) ∈ U)
    (ih : ∀ D : Set (Point m), S.DefSet D → IsOpen D →
      ∀ g : Point m → ℕ, ContinuousOn g D → (g '' D).Finite)
    (g : Point (m + 1) → ℕ) (hg : ContinuousOn g U) : (g '' U).Finite := by
  let φ (i : Fin N) (x : Point m) := concatenate x (singletonCoord (f i x))
  have hfin (i : Fin N) : ((g ∘ φ i) '' (V ∩ φ i ⁻¹' U)).Finite := by
    obtain ⟨hop,hdef,hφ⟩ := section_domain hm hd ho hv (hf i) (hc i)
    exact ih _ hdef hop _ (hg.comp (hφ.mono inter_subset_left) (fun _ hx ↦ hx.2))
  apply (finite_iUnion hfin).subset
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,hx,t,ht,he⟩ := dense_values ho (fun x ↦ hv.dense (mem_univ x)) hg z hz
  obtain ⟨i,hi⟩ := hs x hx t ht
  let L : ℝ → Point (m + 1) := fun y ↦ splitHomeo m (x,y)
  have hl : Continuous L := (splitHomeo m).continuous.comp (continuous_const.prodMk continuous_id)
  have hgl : ContinuousOn (g ∘ L) (uIcc t (f i x)) := hg.comp hl.continuousOn hi
  refine mem_iUnion.mpr ⟨i,x,⟨hx,hi _ right_mem_uIcc⟩,?_⟩
  exact (isPreconnected_uIcc.constant hgl right_mem_uIcc left_mem_uIcc).trans he

#print axioms section_domain
#print axioms dense_values
#print axioms range_step

end DefinableGradient.Cover
