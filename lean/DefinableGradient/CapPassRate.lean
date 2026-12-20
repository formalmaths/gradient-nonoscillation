module

public import DefinableGradient.CapPassTests

/-! # The endpoint difference and the zero-cost alternative -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Passage
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : ComparisonData) {y : Point (D.C.m + 1)} {r a b c : ℝ}
local notation "μ" => D.C.m + 1
local notation "κ₀" => D.C.k.val
local notation "V₀" => D.vEnd r y
local notation "P₀" => D.pEnd r y
local notation "t₀" => D.L.a y
local notation "L₀" => toEuclideanLin (D.R y)
local notation "R₀" => jacobian (D.σEnd r) y
local notation "Δ₀" => D.diff (D.E r)

/-- Lemma 5.15 (nri:cap:end, eq:cap-path). The endpoint difference
is C¹ on the open time preimage. -/
theorem regular (hr : r ∈ ({0,D.radius} : Set ℝ)) :
    IsOpen (times D.C D.O) ∧ ContDiffOn ℝ 1 Δ₀ (times D.C D.O) :=
  Threshold.regular D.C D.base.2.1 ((D.ends r hr).1.of_le (by norm_num)) (fun _ _ ↦ rfl)

/-- Lemma 5.15 (nri:cap:end, eq:cap-path).
Compute the physical derivative of Δ at any time in the passage region. -/
theorem rate (hr : r ∈ ({0,D.radius} : Set ℝ)) (ht : c ∈ D.J) :
    deriv Δ₀ c = D.rate (D.C.Q c) (D.C.ω c) -
      fderiv ℝ (D.E r) (D.C.Q c) (D.L.Y (D.C.Q c,D.C.ω c)) ∧
    D.rate (D.C.Q c) (D.C.ω c) ≤ 0 := by
  have hc : c ∈ times D.C D.O := ⟨ht.1.1,D.restriction.2.2.1 ht.1.2⟩
  have hg : D.E r ∈ D.graphs := Or.inr ⟨r,hr,rfl⟩
  obtain ⟨he,hn,hd⟩ := (decisions_original D.toSections).2 _ hg c hc
  obtain ⟨hp,_,hq⟩ := Comparison.path_smooth D.C
  have hE : ContDiffOn ℝ 1 D.C.energy D.C.J :=
    D.C.flow.regular.comp D.C.flow.path D.C.flow.range
  have h₁ := ((hE.mono (show D.C.positiveTimes ⊆ D.C.J from
    fun _ h ↦ D.C.time.domain D.C.visits.1 h.1)).contDiffAt
      (hp.mem_nhds hc.1)).differentiableAt one_ne_zero
  have h₂ : DifferentiableAt ℝ (D.E r ∘ D.C.Q) c :=
    (((D.ends r hr).1.contDiffAt (D.base.2.1.mem_nhds hc.2)).differentiableAt
      (by norm_num)).comp c ((hq.contDiffAt (hp.mem_nhds hc.1)).fst.differentiableAt one_ne_zero)
  exact ⟨(deriv_sub h₁ h₂).trans (by rw [he,hd]),hn⟩

/-- Lemma 5.15 (nri:cap:end, eq:cap-passage). The mean value theorem
forces Δ to be nonincreasing in the zero-cost case. Either sign
condition for a passage contradicts this. -/
theorem exclude_zero (hr : r ∈ ({0,D.radius} : Set ℝ)) (hab : a < b)
    (hi : Icc a b ⊆ D.J)
    (hs : ((r = 0 ∧ Δ₀ a ≤ 0 ∧ 0 < Δ₀ b) ∨ (r = D.radius ∧ Δ₀ a < 0 ∧ 0 ≤ Δ₀ b))) :
    ¬ D.W ⊆ D.zeroEnd r := by
  intro hz
  have hj : Icc a b ⊆ times D.C D.O :=
    fun _ h ↦ ⟨(hi h).1.1,D.restriction.2.2.1 (hi h).1.2⟩
  have hc := (regular D hr).2.mono hj
  have hm : AntitoneOn Δ₀ (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn
      ((hc.differentiableOn one_ne_zero).mono interior_subset)
    intro t ht
    have ht' := hi (interior_subset ht)
    obtain ⟨he,hn⟩ := rate D hr ht'
    rw [he,zero_rate D hr (hz ht'.1.2),sub_zero]
    exact hn
  have h := hm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  rcases hs with ⟨_,hl,hu⟩|⟨_,hl,hu⟩
  · exact hu.not_ge (h.trans hl)
  · exact hl.not_ge (hu.trans h)

#print axioms regular
#print axioms rate
#print axioms exclude_zero

end DefinableGradient.Bands.Passage
