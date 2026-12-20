module

public import DefinableGradient.RankAssembly
public import DefinableGradient.RankVisit

/-! # The original reduction to the normal direction -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient
open NormalChart Time Blocks

/-- Proposition 2.52 (nri:s2:blocks), the manuscript’s reduction applying 2.44,
2.46 and 2.47. Use the separate base comparison and normal limit from
the chart, and restrict the resulting failures to the open visit set. -/
theorem rank_of_original_steps (hmin : MinimalGraphStatement) (hframe : FrameStatement)
    (htransfer : NormalChart.TransferStatement) : RankReductionStatement := by
  intro S m k L ε β M Ω F X J x 𝓕 hf E γ Q ξ href A ha h2 halt hprev p hp
  have hr : Reference S (dim m k) J x Ω 𝓕 m k := ⟨⟨L,ε,β,M,F,X,hf⟩,rfl, E,γ,Q,ξ,href⟩
  obtain ⟨C⟩ := rank_exact hmin hf hr ha h2 halt hprev
  obtain ⟨G,hG,hin⟩ := C.frame_input hf
  obtain ⟨H,hH,U,hU,ho,hu,hb,δ,hδ,hδm,hδe,N,g,D,Φ,hbounds,hP,hM,hMc,hg,hge,hframe',
    hcontrol,h0,hder⟩ := rank_bounds hin hframe p hp
  obtain ⟨η,hη,A',V,hvo,hvd,_,Y,hY,hYc,hYm,B,n,_,hD,he,hBn,hcol,hcomp,hzero,_,hBc,hcl,
    hnlim,_,_,hdir⟩ := htransfer S m p k H J C.𝓓 C.original.toIsTimeFilter U δ C.h N C.Γ D Φ
      ho hu hδe hbounds (C.R ∘ x) C.b C.w hb (fun t ht ↦ ⟨_,C.vertical t ht⟩)
      (fun t ht ↦ C.shifted t ht.1) C.complete C.clearance C.limitW
  let D' := J ∩ (C.R ∘ x) ⁻¹' V
  have htJ := C.original.toIsTimeFilter
  have hnormal : NoLimitingDirection C.𝓓 J n :=
    fun hn ↦ C.direction (hdir J htJ.self_mem hn)
  have hnzJ := C.chart_nonzero_global hD hzero
  have hbase (t : ℝ) (ht : t ∈ D') : ‖B t - C.b t‖ ≤ 2 * H * ‖C.w t‖ :=
    (Fourth.norm_first _ _).trans (hcomp t ht)
  have hlimJ := rank_chart_joint_limit htJ hD hH hbase C.limit hnlim
  let T := Y '' V
  obtain ⟨hot,ht,hdt,hchart,hreg,hmp,hmi,hleft,hright⟩ := rank_tube ho hbounds hvo hY hYc hYm he
  obtain ⟨_,hreg'⟩ := rank_visit_open_regular C.R htJ.isOpen hf.path hvo hYc hBn
  obtain ⟨hbc,hcl',_⟩ := C.chart_restrict hD hBc hcl hzero
  obtain ⟨hlim,hnz,hndir⟩ := rank_restrict_failure htJ hD hlimJ hnzJ hnormal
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
    failure := ⟨D',hD,B,n,rfl,hreg',fun t h ↦ ⟨_,h.2,(hBn t h).symm⟩,
      hBn,hbc,hcl',hlim,hnz,hndir⟩ }⟩

#print axioms rank_of_original_steps
end DefinableGradient
