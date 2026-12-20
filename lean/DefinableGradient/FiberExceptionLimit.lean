module

public import DefinableGradient.FiberExceptionPrepare
public import DefinableGradient.FiberSlice
public import DefinableGradient.FiberDiscard
public import DefinableGradient.FiberCoordinatesDeriv

/-! # The tangential limit on the complement of both signed exceptional sets -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Unary

variable {S : OMinimal} {m k : ℕ} {U W : Set (Point m)} {Q : Set (Point (m + 1))}
  {width : Point m → ℝ}

/-- Lemma 2.53 (nri:s2:diff). The open continuity locus
of the two thresholds is empty by the coordinate-segment contradiction. -/
theorem exceptional_small (g d : Point (m + 1) → ℝ) (j : Fin m)
    (hwdef : S.DefScalar W width) (hp : ∀ x ∈ W, 0 < width x)
    (hQ : ∀ x ∈ W, ∀ s ∈ Ioo 0 (width x), concatenate x (singletonCoord s) ∈ Q)
    (hd : S.DefScalar Q d) (hg : ∀ z ∈ Q, DifferentiableAt ℝ g z)
    (heq : ∀ z ∈ Q, d z =
      fderiv ℝ g z (concatenate (EuclideanSpace.basisFun (Fin m) ℝ j) (0 : Point 1)))
    (hl : ∀ x ∈ W, Tendsto (fun s ↦ g (concatenate x (singletonCoord s))) (𝓝[>] 0) (𝓝 0))
    (σ : ℝ) : S.DefSet (exceptional W σ d) ∧ dimension (exceptional W σ d) < (m : EReal) := by
  obtain ⟨hdE,A,hA,ho,_,hs,ε,γ,_,_,hcε,hcγ,hε⟩ :=
    exceptional_prepare (Nat.zero_lt_of_lt j.isLt) hwdef hp hQ hd σ
  have has (x) (hx : x ∈ A) : x ∈ W := (hA hx).1
  let e := EuclideanSpace.basisFun (Fin m) ℝ j
  have hnorm : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin m) ℝ).norm_eq_one j
  have hempty := exceptional_cell_empty ho hcγ hcε
    (fun x hx ↦ ⟨(hε x hx).2.1,(hε x hx).1⟩) (σ := σ) e hnorm
    (fun x s ↦ g (concatenate x (singletonCoord s))) (fun x hx s hs' ↦ ?_)
    (fun x hx ↦ hl x (has x hx))
  · exact ⟨hdE,by rwa [hempty,sdiff_empty] at hs⟩
  have hbound := (hε x hx).2.2 s hs'
  have hmem := hQ x (has x hx) s ⟨hs'.1,hbound.1⟩
  have hreg := hg _ hmem
  refine ⟨hreg.comp x ((horizontal_smooth s).differentiable one_ne_zero x),?_⟩
  rw [← horizontal_direction hreg e,← heq _ hmem]
  exact hbound.2

/-- Lemma 2.53 (nri:s2:diff), nri:s2:opposite-signs. Off both exceptional
sets the derivative has arbitrarily small upper bounds and lower bounds
arbitrarily close to zero. Apply the unary monotonicity theorem to its germ. -/
theorem tangential_outside {d : Point (m + 1) → ℝ} (hd : S.DefScalar Q d)
    {x : Point m} (hx : x ∈ W) {b : ℝ} (hb : 0 < b)
    (hQ : ∀ s ∈ Ioo 0 b, concatenate x (singletonCoord s) ∈ Q)
    (hn : x ∉ exceptional W (-1) d) (hp : x ∉ exceptional W 1 d) :
    Tendsto (fun s ↦ d (concatenate x (singletonCoord s))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨F,hF,he⟩ := slice_germ hd x hb hQ
  refine (definable_squeeze hF ?_ ?_).congr' he
  · intro ε hε h
    apply hn
    refine ⟨hx,ε,hε,?_⟩
    filter_upwards [h,he] with s hs hs'
    rw [← hs',neg_one_mul]
    linarith [not_lt.mp hs]
  · intro ε hε h
    apply hp
    refine ⟨hx,ε,hε,?_⟩
    filter_upwards [h,he] with s hs hs'
    simpa only [← hs',one_mul] using not_lt.mp hs

/-- Lemma 2.53 (nri:s2:diff). Remove the closures of the
finite family indexed by the output coordinate, base coordinate and sign.
This family is empty when there are no base coordinates. -/
theorem tangential_good_locus (g : Fin k → Point (m + 1) → ℝ)
    (d : Fin k → Fin m → Point (m + 1) → ℝ) (ho : IsOpen U) (hWU : W ⊆ U)
    (hWo : IsOpen W) (hw : S.DefSet W) (hsmall : dimension (U \ W) < (m : EReal))
    (hwdef : S.DefScalar W width) (hp : ∀ x ∈ W, 0 < width x)
    (hQ : ∀ x ∈ W, ∀ s ∈ Ioo 0 (width x), concatenate x (singletonCoord s) ∈ Q)
    (hd : ∀ i j, S.DefScalar Q (d i j)) (hg : ∀ i, ∀ z ∈ Q, DifferentiableAt ℝ (g i) z)
    (heq : ∀ i j, ∀ z ∈ Q, d i j z =
      fderiv ℝ (g i) z (concatenate (EuclideanSpace.basisFun (Fin m) ℝ j) (0 : Point 1)))
    (hl : ∀ i, ∀ x ∈ W, Tendsto (fun s ↦ g i (concatenate x (singletonCoord s))) (𝓝[>] 0) (𝓝 0)) :
    ∃ V ⊆ W, IsOpen V ∧ S.DefSet V ∧ dimension (U \ V) < (m : EReal) ∧
      ∀ x ∈ V, ∀ i j,
        Tendsto (fun s ↦ d i j (concatenate x (singletonCoord s))) (𝓝[>] 0) (𝓝 0) := by
  let E := fun p : Fin k × Fin m × Bool ↦ exceptional W (if p.2.2 then 1 else -1) (d p.1 p.2.1)
  have hex (p) : S.DefSet (E p) ∧ dimension (E p) < (m : EReal) :=
    exceptional_small (g p.1) (d p.1 p.2.1) p.2.1 hwdef hp hQ (hd _ _) (hg _) (heq _ _) (hl _) _
  let V := W \ ⋃ p, closure (E p)
  obtain ⟨hV,hs⟩ := discard_exceptions ho hWU hWo hw hsmall E (fun p ↦ (hex p).1)
    (fun p ↦ (hex p).2)
  refine ⟨V,hV.sub,hV.op,hV.defSet,hs,?_⟩
  intro x hx i j
  have hwx := hV.sub hx
  have hoff (b : Bool) : x ∉ E (i,j,b) := fun h ↦ hx.2 (mem_iUnion.mpr ⟨(i,j,b),subset_closure h⟩)
  exact tangential_outside (hd i j) hwx (hp x hwx) (hQ x hwx) (hoff false) (hoff true)

#print axioms exceptional_small
#print axioms tangential_outside
#print axioms tangential_good_locus

end DefinableGradient.Unary
