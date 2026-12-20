module

public import DefinableGradient.BlockOriginal
public import DefinableGradient.OpenClusterOriginal
public import DefinableGradient.AnnularIncidence

/-! # Annular, ambient, Euclidean and local incidence -/

@[expose] public section
noncomputable section
namespace DefinableGradient

/-- Proposition 7.3 (nri:annular). On each oriented end apply 7.2
and then 7.1 to the transformed trajectory. Join the tails to the
compact-time incidence pieces in part (iii). -/
theorem annular_original : AnnularIncidenceStatement :=
  annular_of_open open_limit_original open_cluster_original

/-- Theorem 1.3 (nri:unified). Apply 7.3(iii) on the single oriented
end with the conformally transformed metric. -/
theorem ambient_original : AmbientIncidenceStatement :=
  ambient_of_annular annular_original

/-- Theorem 1.1 (thm:finite-union). Use the identity metric, choose
the chart separately on each side and take the finite union. -/
theorem euclidean_original : EuclideanIncidenceStatement :=
  euclidean_of_ambient ambient_original

/-- Corollary 1.2 (cor:locally-definable). Use 7.2 to obtain convergence
and restrict to a finite definable cover of the compact image closure.
Apply 1.1 to this restriction. -/
theorem local_original : LocalIncidenceStatement :=
  local_of_cluster_euclidean open_cluster_original euclidean_original

#print axioms annular_original
#print axioms ambient_original
#print axioms euclidean_original
#print axioms local_original

end DefinableGradient
