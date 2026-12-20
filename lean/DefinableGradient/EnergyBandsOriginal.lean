module

public import DefinableGradient.EnergyBandsSolve

/-! # Increasing energy coordinates and exceptional graphs -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels
open Matrix OMinimal Formula Minimum NormalChart Cover

open EnergyBands

/-- Lemma 3.25 (lem:bands), increasing energy coordinates and exceptional
graphs. All changes of variable are made separately on their original
open intervals. The exceptional graphs are kept in the final family. -/
theorem bands_original : BandsStatement := by
  classical
  intro C
  obtain ⟨F,hF,hd,hpair,h⟩ := band_cover C
  refine ⟨F,hF,hd,hpair,?_⟩
  intro V hv
  obtain ⟨hs,ho,hv,r,s,a,c,g,ε,l,u,hε,ha,hc,hg,hl,hu,hp,hgraph,hbands⟩ := h V hv
  have hE (j) (y) (hy : y ∈ V) : (y,g j y) ∈ C.E := by
    change g j y ∈ {t | (y,t) ∈ C.E}
    rw [(hp y hy).2.2.2.2]
    exact Or.inr (mem_range_self j)
  choose τ hτ hτm hτd hchain using fun j ↦
    exceptional C hs ho hv (hg j).1 (hg j).2 (hE j) (hgraph j)
  choose B hBE hBo hBd hBe hBf using fun i ↦ (hbands i).1
  have hcoord (i) := solve C ho hv (fun y hy ↦ (hp y hy).1 i) (hε i) (hl i) (hu i)
    (hBE i) (hBo i) (hBd i) (hBe i) (hBf i) (hbands i).2
  dsimp only at hcoord
  choose e he hed hm heo hspeed using hcoord
  let σ := fun i z ↦ C.σ (z.1,e i z)
  have hσ (i) := profile_data C hv (he i) (hed i) (hBE i) (hBf i) (hm i)
  refine ⟨hs,ho,hv,r,s,a,c,g,e,σ,τ,?_,?_,hp,fun y hy i ↦ heo i y hy,?_,?_⟩
  · exact fun i ↦ ⟨(ha i).1,(hc i).1,(ha i).2,(hc i).2,he i,(hσ i).2.1,
      (hσ i).2.2.1,hed i,(hσ i).2.2.2⟩
  · exact fun j ↦ ⟨(hg j).1,hτ j,hτm j,(hg j).2,hτd j⟩
  · intro i
    refine ⟨(hσ i).1,?_⟩
    intro y hy v hv'
    refine ⟨rfl,(hspeed i y hy v hv').2,?_⟩
    rintro _ rfl
    exact reparametrized C ho hv (he i) (hed i) (fun z hz ↦ hBE i (hm i z hz))
      (hσ i).1 (hσ i).2.1 hy hv' (hspeed i y hy v hv').1
  · exact fun j ↦ ⟨hgraph j,hchain j⟩

#print axioms bands_original

end DefinableGradient.Levels
