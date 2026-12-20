module

public import DefinableGradient.ReturnExclusionSmoothDomain

/-! # Joint definability of the base gradient on the smooth slices -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (D : CapData) {S : AtlasInput D → ℝ}
local notation "κ" => D.C.k.val
local notation "μ" => (D.C.m + 1)
local notation "ρ" => (κ + 1 + (μ + 1))
local notation "A₀" => (Atlas.read D ⁻¹' D.attained)

/-- Proposition 6.8 (prop:return, eq:return-smooth-domain). The
base gradient is jointly definable with the cap and energy parameters
held fixed in the coordinate-line tests. -/
theorem smoothSlice_gradient (hS : AtlasGraph D (singletonCoord ∘ S)) :
    D.C.S.DefSet ((fun z : AtlasInput D ↦ concatenate
      (concatenate (Cap.pair z.1) (Cap.pair z.2))
      (gradient (fun y ↦ S (z.1, y, z.2.2)) z.2.1)) ''
        {z | z.2 ∈ smoothSlice D S z.1}) := by
  obtain ⟨f,hf,he⟩ := label_extension D hS
  let A := {z : AtlasInput D | z.2 ∈ smoothSlice D S z.1}
  let G := fun z : AtlasInput D ↦ gradient (fun y ↦ S (z.1,y,z.2.2)) z.2.1
  have hd : D.C.S.DefSet (Atlas.input D '' A) := smoothSlice_def D hS
  have hn : 0 < ρ := Nat.add_pos_right _ (Nat.succ_pos _)
  have hg : D.C.S.DefMap (Atlas.input D '' A) (G ∘ Atlas.read D) := by
    apply Levels.BandCells.array_def hn hd
    intro i
    let b : Point μ := EuclideanSpace.single i 1
    let d := Cap.pair (b,(0 : ℝ))
    let v := concatenate (0 : Point (κ+1)) d
    have hj := (Smooth.directional hn hf v).2
    have hc := D.C.S.defMap_subset hn one_pos hj hd (subset_univ _)
    have heq : EqOn (fun x ↦ (G ∘ Atlas.read D) x i)
        (fun x ↦ deriv (fun t : ℝ ↦ f (x + t • v)) 0) (Atlas.input D '' A) := by
      rintro _ ⟨⟨ν,z⟩,hz,rfl⟩
      simp only [Function.comp_apply,Atlas.read_input]
      have hm : z ∈ smoothSlice D S ν := hz
      obtain ⟨⟨O,hs,ho,h,hc⟩,_⟩ := smoothDomain_mem.mp hm
      let g := fun u : Point (μ+1) ↦ f (concatenate (Cap.pair ν) u)
      have he' : ∀ w ∈ {w | (ν,w) ∈ D.attained}, g (Cap.pair w) = S (ν,w) :=
        fun w hw ↦ he _ hw
      have hl := Smooth.along (z := z) (S := fun w ↦ S (ν,w)) (f := g) he' hs ho h hc (b,0)
      have hD := (hc.contDiffAt (ho.mem_nhds h)).differentiableAt (by norm_num)
      rw [Levels.EnergyBands.at_fixed hD b] at hl
      simp only [Atlas.input,v,Smooth.translate]
      refine Eq.trans ?_ hl.symm
      change gradient (fun x ↦ S (ν,x,z.2)) z.1 i =
        fderiv ℝ (fun x ↦ S (ν,x,z.2)) z.1 (EuclideanSpace.single i 1)
      rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
      simp
    unfold OMinimal.DefScalar OMinimal.DefMap
    unfold OMinimal.DefMap at hc
    convert hc using 1
    exact image_congr fun x hx ↦ congrArg (fun r ↦ concatenate x (singletonCoord r)) (heq hx)
  unfold OMinimal.DefMap at hg
  rw [image_image] at hg
  simp only [Function.comp_apply,Atlas.read_input] at hg
  exact hg

#print axioms smoothSlice_gradient

end DefinableGradient.Polar.Exclusion
