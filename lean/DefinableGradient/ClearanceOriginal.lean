module

public import DefinableGradient.ClearanceVector

/-! # Persistence on balls of the width scale -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.NormalChart

/-- Lemma 3.8 (lem:clearance), the four conclusions in the order of the manuscript. -/
theorem clearance_original : PersistenceStatement := by
  intro C
  have hp := C.persistence_original
  obtain ⟨hδ,hn⟩ := C.ratios_of_persistence hp
  refine ⟨C.complete_family,hp,⟨hδ,hn,C.small_derivative⟩,?_⟩
  intro R ε hr hε q E he ho f hb hd hf
  exact C.observation hr hε he ho hf hb hd

#print axioms clearance_original
end DefinableGradient.NormalChart
