module

public import DefinableGradient.ReturnExclusionAtlasData
public import DefinableGradient.FootLocalInverse
public import DefinableGradient.EnergyBandsChain

/-! # The positive smooth domain of the cap parameter -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable {ℓ : ℕ} {Z : Set (Point ℓ × ℝ)} {V : Set (Point ℓ)} {ρ : ℝ}
  {F S : Point ℓ × ℝ → ℝ} {y : Point ℓ} {s E : ℝ}

/-- Proposition 6.8 (prop:return, eq:return-balls). Ambient Euclidean
balls lying in the attained set, with centers in that set. -/
def energyBalls (Z : Set (Point ℓ × ℝ)) : Set (Set (Point ℓ × ℝ)) :=
  {G | G ⊆ Z ∧ ∃ z ∈ Z, ∃ r : ℝ, 0 < r ∧
    G = Cap.pair ⁻¹' Metric.ball (Cap.pair z) r}

/-- Proposition 6.8 (prop:return, eq:return-smooth-domain). On the
balls supporting a C² inverse label, retain the points where its
energy derivative is positive. -/
def smoothDomain (Z : Set (Point ℓ × ℝ)) (S : Point ℓ × ℝ → ℝ) :=
  ⋃ G ∈ {G ∈ energyBalls Z | ContDiffOn ℝ 2 S G},
    {z ∈ G | 0 < deriv (fun t ↦ S (z.1, t)) z.2}

/-- Proposition 6.8 (prop:return, eq:return-balls). The Euclidean
balls in the definition are open in the product coordinates. -/
theorem energyBall_open {G : Set (Point ℓ × ℝ)} (h : G ∈ energyBalls Z) : IsOpen G := by
  obtain ⟨z,_,r,_,rfl⟩ := h.2
  exact Metric.isOpen_ball.preimage (splitHomeo ℓ).continuous

/-- Proposition 6.8 (prop:return, eq:return-smooth-domain). A positive
derivative in any open smooth neighborhood contained in the attained
set supplies a ball centered at the given point, and conversely. -/
theorem smoothDomain_mem {z : Point ℓ × ℝ} :
    z ∈ smoothDomain Z S ↔ (∃ O ⊆ Z, IsOpen O ∧ z ∈ O ∧ ContDiffOn ℝ 2 S O) ∧
      0 < deriv (fun t ↦ S (z.1, t)) z.2 := by
  constructor
  · intro h
    obtain ⟨G,⟨hg,hc⟩,hz,hp⟩ := mem_iUnion₂.mp h
    exact ⟨⟨G,hg.1,energyBall_open hg,hz,hc⟩,hp⟩
  · rintro ⟨⟨O,hs,ho,hz,hc⟩,hp⟩
    have hb : IsOpen (Cap.pair '' O) := (splitHomeo ℓ).isOpenMap _ ho
    obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hb (Cap.pair z) (mem_image_of_mem _ hz)
    let G := Cap.pair ⁻¹' Metric.ball (Cap.pair z) r
    have hg : G ⊆ O := by
      intro w hw
      obtain ⟨x,hx,he⟩ := hsub hw
      exact (splitHomeo ℓ).injective (show splitHomeo ℓ x = splitHomeo ℓ w from he) ▸ hx
    exact mem_iUnion₂.mpr ⟨G,⟨⟨hg.trans hs,z,hs hz,r,hr,rfl⟩,hc.mono hg⟩,
      Metric.mem_ball_self hr,hp⟩

/-- Proposition 6.8 (prop:return, eq:return-smooth-domain). Openness,
regularity and positivity used for the row family. -/
theorem smoothDomain_data (Z : Set (Point ℓ × ℝ)) (S : Point ℓ × ℝ → ℝ) :
    smoothDomain Z S ⊆ Z ∧ IsOpen (smoothDomain Z S) ∧
    ContDiffOn ℝ 2 S (smoothDomain Z S) ∧
    ∀ z ∈ smoothDomain Z S, 0 < deriv (fun t ↦ S (z.1, t)) z.2 := by
  refine ⟨?_,?_,?_,fun _ h ↦ (smoothDomain_mem.mp h).2⟩
  · intro z hz
    obtain ⟨⟨O,hs,_,h,_⟩,_⟩ := smoothDomain_mem.mp hz
    exact hs h
  · apply isOpen_biUnion
    rintro G ⟨hg,hc⟩
    have ho := energyBall_open hg
    have hd := (hc.continuousOn_fderiv_of_isOpen ho (by norm_num)).clm_apply
      (continuousOn_const (c := ((0 : Point ℓ),(1 : ℝ))))
    have hh : ContinuousOn (fun z : Point ℓ × ℝ ↦ deriv (fun t ↦ S (z.1,t)) z.2) G := by
      apply hd.congr
      intro z hz
      exact (Levels.EnergyBands.vertical
        ((hc.contDiffAt (ho.mem_nhds hz)).differentiableAt (by norm_num))).symm
    exact hh.isOpen_inter_preimage ho isOpen_Ioi
  · intro z hz
    obtain ⟨⟨O,_,ho,h,hc⟩,_⟩ := smoothDomain_mem.mp hz
    exact (hc.contDiffAt (ho.mem_nhds h)).contDiffWithinAt

#print axioms energyBalls
#print axioms smoothDomain
#print axioms energyBall_open
#print axioms smoothDomain_mem
#print axioms smoothDomain_data

end DefinableGradient.Polar.Exclusion
