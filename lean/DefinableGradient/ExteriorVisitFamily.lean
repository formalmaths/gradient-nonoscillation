module

public import DefinableGradient.ExteriorVisitWidth
public import DefinableGradient.ClearanceOriginal

/-! # The trace family on the smooth open restriction -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.WidthVisits
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits

variable (C : Data) {a : Point C.m → ℝ} {W O : Set (Point C.m)}
    {K : ℝ} {u : ℝ → Point C.k}

/-- Lemma 4.2 (lem:exterior-visits). The family induced by the
restricted chart is precisely the trace of the original base family.
The two visit preimages coincide for every subset of W. -/
theorem family_eq (ha : a ∈ C.accessed) (hm : 1 ≤ C.m)
    (hW : W ∈ C.baseFamily) (ho : IsOpen W)
    (hc : ContDiffOn ℝ 3 a W)
    (hcol : ∀ y ∈ W, ∀ v : Point C.k, ‖v‖ < C.η * Metric.infDist y Wᶜ → (y,v) ∈ tube C W) :
    (width C ha hm hW ho hc hcol).family = {E ∈ C.baseFamily | E ⊆ W} := by
  ext E
  have he (hs : E ⊆ W) : (C.𝓙 ∩ C.B ⁻¹' W) ∩ C.B ⁻¹' E = C.𝓙 ∩ C.B ⁻¹' E :=
    Subset.antisymm (fun _ ht ↦ ⟨ht.1.1,ht.2⟩) (fun _ ht ↦ ⟨⟨ht.1,hs ht.2⟩,ht.2⟩)
  change (E ⊆ W ∧ C.S.DefSet E ∧ (C.𝓙 ∩ C.B ⁻¹' W) ∩ C.B ⁻¹' E ∈ C.𝓓) ↔
    E ∈ C.baseFamily ∧ E ⊆ W
  exact ⟨fun h ↦ ⟨⟨h.1.trans hW.1,h.2.1,he h.1 ▸ h.2.2⟩,h.1⟩,
    fun h ↦ ⟨h.2,h.1.2.1,by rw [he h.2]; exact h.1.2.2⟩⟩

/-- Lemma 4.2 (lem:exterior-visits), the invocation of 3.8 between
eq:exterior-smooth and eq:exterior-diameter. -/
theorem family_data (ha : a ∈ C.accessed) (hm : 1 ≤ C.m)
    (hW : W ∈ C.baseFamily) (ho : IsOpen W)
    (hc : ContDiffOn ℝ 3 a W)
    (hcol : ∀ y ∈ W, ∀ v : Point C.k, ‖v‖ < C.η * Metric.infDist y Wᶜ → (y,v) ∈ tube C W) :
    let F := {E ∈ C.baseFamily | E ⊆ W}
    CompleteOpenFamily (m := ⟨C.m,hm⟩) C.S W F ∧
    FamilyLittleO (m := ⟨C.m,hm⟩) (n := 0) F W a (fun y ↦ Metric.infDist y Wᶜ) := by
  dsimp only
  rw [← family_eq C ha hm hW ho hc hcol]
  have h := clearance_original (width C ha hm hW ho hc hcol)
  exact ⟨h.1,h.2.2.1.1⟩

#print axioms family_eq
#print axioms family_data

end DefinableGradient.Excursions.WidthVisits
