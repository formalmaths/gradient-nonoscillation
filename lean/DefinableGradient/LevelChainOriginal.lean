module

public import DefinableGradient.LevelChainDense

/-! # The chain rule for selected limits -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels
open Matrix OMinimal Formula Minimum

/-- Lemma 3.23 (lem:level-chain), the chain rule for selected limits.
All derivatives are tested on arbitrary directions at every point of O. -/
theorem level_chain_original : LevelChainStatement := by
  intro C p O ho hO Y f hY hm hYd hf hfd b hb he
  dsimp only
  intro hc
  have hd := ChainRule.parameter_def C hYd hfd he
  have ht := ChainRule.selected_def C C.definitions.1 hd hb
  obtain ⟨v,hv,ha⟩ := ChainRule.choose C hO hd hb
  obtain ⟨V,hs,_,_,W,hw,hwo,_,hdim,hv',hl⟩ :=
    ChainRule.differentiate C ho hO hb hv ht ha
  exact ChainRule.extend_chain C ho hY hm hf hb hc hs hdim fun z hz ↦
    ChainRule.on_generic C ho hY hb he ha hw hwo hv' (hs hz) (hl z hz)

#print axioms level_chain_original

end DefinableGradient.Levels
