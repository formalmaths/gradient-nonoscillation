module

public import DefinableGradient.Recover
public import DefinableGradient.BandGradient
public import DefinableGradient.BandMetric

/-! # Joint endpoint recovery on an energy band -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Bands

/-- Lemma 5.6 (lem:cap-limits). All three clauses. The coercivity step
uses a separate weighted Cauchy–Schwarz proof in Coercive.lean. -/
theorem recover_band : RecoveryStatement := by
  intro B y hy r hr
  refine ⟨recover_label B hy hr, recover_bound B hy hr, recover_infinite B hy hr, ?_⟩
  intro hn
  obtain ⟨hv, hp⟩ := recover_finite B hy hr hn
  refine ⟨hv.prodMk_nhds (hp.prodMk_nhds ?_), band_gradient B hy hr hv hp⟩
  rw [(B.trace r hr y hy).2.2]
  exact band_cost B hy hv hp

#print axioms recover_band

end DefinableGradient.Bands
