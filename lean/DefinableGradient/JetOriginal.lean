module

public import DefinableGradient.JetData

/-! # Dependence of the profile on the width -/

@[expose] public section
noncomputable section
namespace DefinableGradient.NormalChart

/-- Lemma 3.15 (lem:disk-jet). Combine the two
graph tests with the lift and its implicit derivative. -/
theorem disk_jet_original : DiskJetStatement := by
  intro C
  exact ⟨ProfileJet.family_def C.toDisk,ProfileJet.data_def C.toDisk,
    ProfileJet.admissible C,ProfileJet.data_identity C⟩

#print axioms disk_jet_original
end DefinableGradient.NormalChart
