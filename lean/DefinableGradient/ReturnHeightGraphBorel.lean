module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import DefinableGradient.ReturnHeightSetup
public import DefinableGradient.ReturnCentralGraph

/-! # Measurability via the cylindrical decomposition -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Height
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands
open WithLp Central

open BandCells ScalarCounts

/-- Lemma 6.6 (nri:height, eq:height-domain). Every cell of the
cylindrical decomposition is Borel. The section is a continuous graph
and each strip is cut out by finitely many strict inequalities. -/
theorem cylinder_measurable {S : OMinimal} {d : ℕ} {A : Set (Point d)}
    (h : Cylinder S A) : MeasurableSet A := by
  classical
  induction h with
  | point => exact MeasurableSet.univ
  | @sectionCell d q U f _ _ hs _ j ih =>
    have hc : ContinuousOn (fun x ↦ Cap.pair (x,f j x)) U :=
      (splitHomeo d).continuous.comp_continuousOn (continuousOn_id.prodMk (hs j).continuousOn)
    have hi : InjOn (fun x ↦ Cap.pair (x,f j x)) U := by
      intro x hx y hy h
      exact congrArg Prod.fst ((read_pair _).symm.trans
        ((congrArg readPair h).trans (read_pair _)))
    exact ih.image_of_continuousOn_injOn hc hi
  | @stripCell d q U f _ _ hs _ k ih =>
    let g := fun i ↦ U.piecewise (f i) 0
    have hg (i) : Measurable (g i) :=
      (hs i).continuousOn.measurable_piecewise continuous_zero.continuousOn ih
    let T := Cover.patchSplit d
    have hl : MeasurableSet {z : Point (d+1) |
        ∀ i : Fin q, i.val + 1 = k.val → g i (T z).1 < (T z).2} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt ((hg i).comp T.continuous.fst.measurable) T.continuous.snd.measurable
    have hr : MeasurableSet {z : Point (d+1) |
        ∀ i : Fin q, i.val = k.val → (T z).2 < g i (T z).1} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt T.continuous.snd.measurable ((hg i).comp T.continuous.fst.measurable)
    have hm := (ih.preimage T.continuous.fst.measurable).inter (hl.inter hr)
    refine Eq.mp (congrArg MeasurableSet (Set.ext fun z ↦ ?_)) hm
    change ((T z).1 ∈ U ∧ InBand g k (T z).1 (T z).2) ↔ _
    have he (x) (hx : x ∈ U) (t) : InBand g k x t ↔ InBand f k x t := by
      simp only [InBand,g,piecewise_eq_of_mem _ _ _ hx]
    constructor
    · rintro ⟨hz,hb⟩
      exact ⟨_,hz,_,(he _ hz _).mp hb,(T.symm_apply_apply z).symm⟩
    · rintro ⟨x,hx,t,ht,rfl⟩
      change (T (T.symm (x,t))).1 ∈ U ∧ InBand g k (T (T.symm (x,t))).1 (T (T.symm (x,t))).2
      rw [T.apply_symm_apply]
      exact ⟨hx,(he _ hx _).mpr ht⟩

/-- Lemma 6.6 (nri:height, eq:height-domain). Definable sets are Borel
by their finite compatible decomposition into cells from Lemma 3.24. -/
theorem measurable_from_def {S : OMinimal} {d : ℕ} {A : Set (Point d)}
    (hd : S.DefSet A) : MeasurableSet A := by
  obtain ⟨F,hF,hp,hc⟩ := cylindrical_partition S d (fun _ : Unit ↦ A) (fun _ ↦ hd)
  have he : A = ⋃₀ {V ∈ F | V ⊆ A} := by
    ext x
    constructor
    · intro hx
      obtain ⟨V,⟨hv,hxv⟩,_⟩ := hp.2 x (mem_univ _)
      exact ⟨V,⟨hv,((hc V hv).2.2 ()).resolve_right
        (fun h ↦ disjoint_left.mp h hxv hx)⟩,hxv⟩
    · rintro ⟨_,⟨_,hs⟩,hx⟩
      exact hs hx
  rw [he]
  exact (hF.subset (sep_subset _ _)).measurableSet_sUnion
    (fun V hv ↦ cylinder_measurable (hc V hv.1).2.1)

#print axioms cylinder_measurable
#print axioms measurable_from_def

end DefinableGradient.Return.Height
