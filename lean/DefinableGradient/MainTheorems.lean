module

public import DefinableGradient.Ambient
public import DefinableGradient.AmbientMetric
public import DefinableGradient.AmbientTail
public import DefinableGradient.AmbientConformal

/-!
# Reductions of the three introductory results

These reductions take Proposition 7.3 as input; Corollary 1.2 also uses Lemma 7.2.
`IncidenceOriginal` assembles the proofs of the introductory results.
-/

@[expose] public section
noncomputable section
open Set
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient

/-- Theorem 1.3 (nri:unified), proof.
Every input to the application of Proposition 7.3(iii) is constructed here. -/
theorem ambient_of_annular (hann : AnnularIncidenceStatement) : AmbientIncidenceStatement := by
  intro S n U ho F hF hf A hA hda M hm hdm hl I hI ε hε s hs T hT z v hz hv p θ hθ hmap hd
    ι hc hi B Ω j Q hj hlim a ha _haDef N hN hNd hNl he hn
  have hneg := ambient_neg S (n := n) hf
  obtain ⟨hchart, hcluster⟩ := ambient_tail hz hv hc hi hlim hn
  obtain ⟨δ, hδ, L, hL, hcont, hdef, hannular⟩ := ambient_metric S hε N hNd hNl
  have hsub : Metric.ball (0 : Point n) δ ⊆ B := Metric.ball_subset_ball hδ.2.le
  let d : AnnularEnd S (n := n) U M (interior I) θ z :=
    { p := p
      v := v
      hv := hv
      T := T
      hT := hT
      L := L
      ε := δ
      β := 1
      hL := hL
      hε := hδ.1
      hβ := ⟨zero_lt_one, le_rfl⟩
      φ := fun y ↦ ‖y‖ ^ (v - 1) • y
      Q := fun y ↦ 1 + ((v - 1) * ‖y‖ ^ (v - 1)) • Matrix.vecMulVec y.ofLp y.ofLp
      chartRange := ambient_chart_range v
      chart := fun _ _ ↦ ⟨rfl, rfl⟩
      N := N
      cont := hcont
      defN := hdef
      metric := fun y hy ↦ hN y (hsub hy)
      annular := hannular
      conformal := fun y hy hy0 hyU ↦ ambient_conformal hv hi hj ha he y (hsub hy) hy0 hyU
      inChart := hchart
      cluster := hcluster }
  exact ambient_singleton hann S ho hF hf hneg hA hda hm hdm hl hI hθ hmap hd hs hz d

/-- Theorem 1.1 (thm:finite-union) through Theorem 1.3, with only
Proposition 7.3 remaining as an explicit input. -/
theorem euclidean_of_annular (hann : AnnularIncidenceStatement) : EuclideanIncidenceStatement :=
  euclidean_of_ambient (ambient_of_annular hann)

/-- Corollary 1.2 (cor:locally-definable) through Theorems 1.1 and 1.3.
Lemma 7.2 and Proposition 7.3 are the remaining explicit inputs. -/
theorem local_of_cluster_annular (hcluster : OpenClusterStatement)
    (hann : AnnularIncidenceStatement) : LocalIncidenceStatement :=
  local_of_cluster_ambient hcluster (ambient_of_annular hann)

#print axioms ambient_of_annular
#print axioms euclidean_of_annular
#print axioms local_of_cluster_annular

end DefinableGradient
