module

public import DefinableGradient.FootPolynomial

/-! # Graphs of the three coordinate functions -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ψ : Point C.m × Point C.k → Point C.m)

/-- Lemma 3.13 (nri:glorder:dual). The graphs of
b and θ, followed by composition with the definable normal chart. -/
theorem coordinate_graphs
    {W : Set (Point C.m)} (hw : W ⊆ C.U)
    (hψ : DefPairMap C.S (W ×ˢ enlarged C) ψ)
    {A} (ha : A ∈ C.family) (hs : A ⊆ W)
    (hm : MapsTo (theta C ψ) (A ×ˢ C.D) C.T) :
    DefPairMap C.S (A ×ˢ C.D) (phi C ψ) ∧
    DefPairMap C.S (A ×ˢ C.D) (fun x ↦ concatenate (theta C ψ x).1 (theta C ψ x).2) ∧
    DefPairMap C.S (A ×ˢ C.D) (C.Φ ∘ theta C ψ) := by
  have h₁ := polynomial_graph C ψ hw hψ ha hs (fun y _ r s ↦ y + r • s)
    (fun hy _ hr hs i ↦ (hy i).add (hr.mul (hs i)))
  have h₂ := polynomial_graph C ψ hw hψ ha hs
    (fun y z r s ↦ concatenate (y + r • s) (r • z))
    (by
      intro n y z r s hy hz hr hs
      have h : Tuple (fun x ↦ y x + r x • s x) := fun i ↦ (hy i).add (hr.mul (hs i))
      exact h.cat (fun i ↦ hr.mul (hz i)))
  refine ⟨h₁,h₂,?_⟩
  let t := fun x ↦ concatenate (theta C ψ x).1 (theta C ψ x).2
  let d := C.m + C.k.val
  let G := fun p : Point C.m × Point C.k ↦ concatenate (concatenate p.1 p.2) (C.Φ (theta C ψ p))
  let F := Barrier.NoReturn.chartMap C.toNormal ∘ Rows.joint t
  have ht : MapsTo (Rows.joint t) (Rows.packed (A ×ˢ C.D))
      (Barrier.NoReturn.chartTube C.toNormal) := by
    intro x hx
    change unpack C.m C.k.val (t (unpack C.m C.k.val x)) ∈ C.T
    simp only [t,unpack_cat,Prod.mk.eta]
    exact hm hx
  have hd : C.S.DefMap (Rows.packed (A ×ˢ C.D)) F := RankAux.compose_def
    (dim C.m C.k).pos (Rows.packed_def h₂) (Barrier.NoReturn.chart C.toNormal).2 ht
  have he (x : Point d) : F x = C.Φ (theta C ψ (unpack C.m C.k.val x)) := by
    simp only [F,Barrier.NoReturn.chartMap,Rows.joint,t,Function.comp_apply,unpack_cat,Prod.mk.eta]
  have hg : (fun x ↦ concatenate x (F x)) '' Rows.packed (A ×ˢ C.D) = G '' (A ×ˢ C.D) := by
    ext w
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨unpack _ _ x,hx,by simp only [G,cat_unpack,he]⟩
    · rintro ⟨⟨y,z⟩,hx,rfl⟩
      exact ⟨concatenate y z,by simpa only [Rows.packed,mem_preimage,unpack_cat] using hx,
        by simp only [G,he,unpack_cat]⟩
  unfold OMinimal.DefMap at hd
  rw [hg] at hd
  exact hd

#print axioms coordinate_graphs

end DefinableGradient.NormalChart.Foot
