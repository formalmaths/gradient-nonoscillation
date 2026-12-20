module

public import DefinableGradient.RankFrame
public import DefinableGradient.RankTube
public import DefinableGradient.RankTrace
public import DefinableGradient.RankBounds
public import DefinableGradient.MinimalGraph
public import DefinableGradient.BlockTheorem

/-! # From the exact graph through the chart to the block assertion -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient
open NormalChart Time Blocks Polar ScalarCounts

/-- Proposition 2.52 (nri:s2:blocks), conditional on 2.44, 2.46 and 2.47. -/
theorem rank_of_graph_frame_transfer (hmin : MinimalGraphStatement) (hframe : FrameStatement)
    (htransfer : NormalChart.TransferStatement) : RankReductionStatement := by
  intro S m k L ε β M Ω F X J x 𝓕 hf E γ Q ξ href A ha h2 halt hprev p hp
  have hr : Reference S (dim m k) J x Ω 𝓕 m k := ⟨⟨L,ε,β,M,F,X,hf⟩,rfl, E,γ,Q,ξ,href⟩
  obtain ⟨C⟩ := rank_exact hmin hf hr ha h2 halt hprev
  obtain ⟨G,hG,hin⟩ := C.frame_input hf
  obtain ⟨H,hH,U,hU,ho,hu,hb,δ,hδ,hδm,hδe,N,g,D,Φ,hbounds,hP,hM,hMc,hg,hge,hframe',
    hcontrol,h0,hder⟩ := rank_bounds hin hframe p hp
  obtain ⟨η,hη,A',V,hvo,hvd,_,Y,hY,hYc,hYm,B,n,_,hD,he,hBn,hcol,hcomp,hzero,_,hBc,hcl,
    _,_,_,hdir⟩ := htransfer S m p k H J C.𝓓 C.original.toIsTimeFilter U δ C.h N C.Γ D Φ
      ho hu hδe hbounds (C.R ∘ x) C.b C.w hb (fun t ht ↦ ⟨_,C.vertical t ht⟩)
      (fun t ht ↦ C.shifted t ht.1) C.complete C.clearance C.limitW
  obtain ⟨hot,ht,hdt,hchart,hreg,hmp,hmi,hleft,hright⟩ := rank_tube ho hbounds hvo hY hYc hYm he
  let T := Y '' V
  let D' := J ∩ (C.R ∘ x) ⁻¹' V
  have hlim := C.chart_limit hD hH hcomp
  obtain ⟨hbc,hcl',hnz⟩ := C.chart_restrict hD hBc hcl hzero
  have hcx : ContDiffOn ℝ 1 (C.R ∘ x) J := C.R.contDiff.comp_contDiffOn hf.path
  have h1 : (1 : WithTop ℕ∞) ≤ (p.val : WithTop ℕ∞) := by
    exact_mod_cast (show 1 ≤ p.val from p.pos)
  have hxy : MapsTo (C.R ∘ x) D' V := fun _ h ↦ h.2
  have hreg' : ContDiffOn ℝ 1 (fun t ↦ (B t,n t)) D' :=
    ((hYc.of_le h1).comp (hcx.mono inter_subset_left) hxy).congr hBn
  exact ⟨{
    𝓓 := C.𝓓, R := C.R, H := H, η := η, bounds := ⟨hH,hη⟩, U := U, T := T, V := V
    domains := ⟨ho,hu,hot,ht,hdt,hvo,hvd⟩, h := C.h, P := C.Γ, N := N, Φ := Φ, invΦ := Y
    M := G ∘ C.Γ, g := g, δ := δ
    graph := ⟨hbounds.definableH, by simpa only [Nat.cast_add,Nat.cast_one] using hbounds.regularH,
      C.lipschitz.imp (fun _ h ↦ h.lipschitzOnWith)⟩
    position := ⟨hP, by rw [← Nat.cast_succ]; exact hbounds.regularP,
      fun _ h ↦ hU h⟩
    frame := ⟨hbounds.definableN,hbounds.regularN⟩
    chart := ⟨hchart,hreg⟩, metrics := ⟨hM,hMc,hg⟩, distance := ⟨hδ,hδm⟩
    larger := C.larger, maximal := C.maximal, graph_eq := hbounds.graph
    metric_eq := fun _ h ↦ hG _ (hU h), base_eq := hge, dist_eq := fun u _ ↦ hδe u
    frame_eq := hframe', control := hcontrol, origin := h0, derivative := hder
    inverse := ⟨hmp,hmi,hleft,hright,hYc⟩, affine := fun z hz ↦ hbounds.chart z.1 (ht hz).1 z.2
    collar := fun u h v hv ↦ ⟨_, (hcol u h v hv).1, (hcol u h v hv).2⟩
    failure := ⟨D',hD,B,n,rfl,hreg',fun t h ↦ ⟨_,h.2,(hBn t h).symm⟩, hBn,hbc,hcl',hlim,hnz,
      fun hl ↦ C.direction (hdir D' hD hl)⟩ }⟩

/-- Theorem 2.22 (nri:block), conditional on six earlier geometric and analytic inputs. -/
theorem block_of_geometric_inputs (hcov : GraphCoverStatement) (hsg : SignGraphsStatement)
    (hf : FrameStatement) (ht : NormalChart.TransferStatement) (ho : OrderStatement)
    (he : ExclusionStatement) : BlockAssertionStatement :=
  let hg := minimal_of_graphs hcov hsg
  block_of_four hg (rank_of_graph_frame_transfer hg hf ht) ho he

/-- Proposition 7.3 (nri:annular), Theorem 1.3 (nri:unified),
Theorem 1.1 (thm:finite-union) and Corollary 1.2 (cor:locally-definable),
with the same six explicit inputs. -/
theorem main_of_geometric_inputs (hcov : GraphCoverStatement) (hsg : SignGraphsStatement)
    (hf : FrameStatement) (ht : NormalChart.TransferStatement) (ho : OrderStatement)
    (he : ExclusionStatement) : AnnularIncidenceStatement ∧ AmbientIncidenceStatement ∧
      EuclideanIncidenceStatement ∧ LocalIncidenceStatement := by
  have h := block_of_geometric_inputs hcov hsg hf ht ho he
  exact ⟨annular_of_block h, ambient_of_block h, euclidean_of_block h, local_of_block h⟩

#print axioms rank_of_graph_frame_transfer
#print axioms block_of_geometric_inputs
#print axioms main_of_geometric_inputs
end DefinableGradient
