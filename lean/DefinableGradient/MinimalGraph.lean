module

public import DefinableGradient.GraphSlice
public import DefinableGradient.GraphAvoid
public import DefinableGradient.GraphLower
public import DefinableGradient.RestrictedField
public import DefinableGradient.ScalarCollar

/-! # The least bad graph and the first rank -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient
open Blocks Time ScalarCounts

/-- Lemma 2.44 (lem:minimal-graph), the wall argument. Obtain the complete
base type before using it for the quotient limit. -/
theorem minimum_wall (hcov : GraphCoverStatement)
    {S : OMinimal} {d : ℕ+} {l n : ℕ} (hd : d.val = l + n)
    {J : Set ℝ} {𝓓 : Set (Set ℝ)} {x : ℝ → Point d} {A : Set (Point d)}
    (hmax : MaximalTimeFilter (d := d) J 𝓓 x A)
    (hlo : LowerDirections S d J x 𝓓 l) (R : Point d ≃ₗᵢ[ℝ] Point d)
    {h : Point l → Point n} {b : ℝ → Point l} {w : ℝ → Point n}
    (hh : S.DefMap univ h) (hlip : ∃ L, LipschitzWith L h) (hc : ContinuousOn b J)
    (hcoord : ∀ t ∈ J, SplitCoords (R (x t)) (b t) (h (b t) + w t))
    (hn : NoLimitingDirection 𝓓 J w) :
    CompleteOpenType S J 𝓓 J b ∧ (0 < n → Clearance S 𝓓 J b (fun t ↦ ‖w t‖)) := by
  have ht := hmax.toIsTimeFilter
  have hv := wall_visits_of_maximal hmax
  cases l with
  | zero =>
    refine ⟨Boundary.avoidance S 0 J 𝓓 b ht hc hv ?_, ?_⟩
    · exact fun H hH ↦ (SliceLimit.no_wall H hH).elim
    · exact fun _ H hH ↦ (SliceLimit.no_wall H hH).elim
  | succ j =>
    have hs := SliceLimit.one_graph ht hd hlo R hh hlip hcoord hn
    have ha := wall_avoid (S := S) (b := b) ht hcov
      (fun U η hη hL ↦ (hs U η hη hL).1)
    have hb := Boundary.avoidance S _ J 𝓓 b ht hc hv ha
    exact ⟨hb, fun hp ↦ wall_estimate ht hcov (fun U η hη hL ↦ (hs U η hη hL).2 hp hb)⟩

/-- Lemma 2.44 (lem:minimal-graph). All proof steps conditional on 2.37 and 2.39. -/
theorem minimal_of_cover_crossing (hcov : GraphCoverStatement) (hcross : ScalarCrossingStatement) :
    MinimalGraphStatement := by
  intro S d J x Ω 𝓕 m k A 𝓓 f
  obtain ⟨l, hl, R, h, b, w, hh, hlip, hc, hw, hml, h0, hcoord, hn, hlo⟩ :=
    f.minimum graph_lower
  have he : d.val = l + (d.val - l) := (Nat.add_sub_of_le hl).symm
  obtain ⟨hb, hcl⟩ := minimum_wall hcov he f.maximal hlo R hh hlip hc hcoord hn
  obtain ⟨hz, hld⟩ := f.graph_nonzero hl R hh hcoord hb
  have hclear := hcl (Nat.sub_pos_of_lt hld)
  obtain ⟨_, _, _, _, _, _, hf⟩ := f.reference.1
  have h2 := hf.graph_codim_two hcross f.maximal.toIsTimeFilter f.target
    f.maximal.unbounded R hld hb (fun t ht ↦ ⟨_, hcoord t ht⟩)
  exact ⟨l, hl, R, h, b, w, hh, hlip, hc, hw, hml, h2, h0, hcoord, hb, hclear, hz, hn⟩

/-- Lemma 2.44 (lem:minimal-graph), explicit geometric inputs, the second
one being the first decomposition in Lemma 2.39. -/
theorem minimal_of_graphs (hcov : GraphCoverStatement) (hsg : SignGraphsStatement) :
    MinimalGraphStatement :=
  minimal_of_cover_crossing hcov (scalar_crossing_of_graphs hsg)

/-- Corollary 2.48 (cor:start), remaining geometric inputs. -/
theorem start_of_graphs (hcov : GraphCoverStatement) (hsg : SignGraphsStatement) :
    StartStatement :=
  start_of_minimal_graph (minimal_of_graphs hcov hsg)

#print axioms minimum_wall
#print axioms minimal_of_cover_crossing
#print axioms minimal_of_graphs
#print axioms start_of_graphs
end DefinableGradient
