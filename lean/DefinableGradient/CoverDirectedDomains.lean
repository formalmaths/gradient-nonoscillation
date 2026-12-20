module

public import DefinableGradient.CoverDirections
public import DefinableGradient.CoverTransverseDef
public import DefinableGradient.CoverVerticalPiece
public import DefinableGradient.CoverDense
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Positivity

/-! # Open families of directions for both boundary graphs over a dense cover -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cover
open Minimum

/-- Lemma 2.37 (pre:cover). A finite family of definable open subsets
covers the base up to closure. On each subset a common nonempty open set
of directions works for the two graph faces with a uniform constant. -/
theorem directed_domains {m : ℕ} {S : OMinimal} {D : Set (Point m)}
    {Ω : Set (Point (m + 1))} {f g : Point m → ℝ}
    (hm : 0 < m) (hd : S.DefSet D) (ho : IsOpen D)
    (hf : S.DefScalar univ f) (hg : S.DefScalar univ g)
    (hc : ContDiffOn ℝ 1 f D) (he : ContDiffOn ℝ 1 g D)
    (hop : IsOpen Ω) (hn : Ω.Nonempty) :
    DensePieces (fun W ↦ S.DefSet W ∧ IsOpen W ∧
      ∃ (V : Set (Point (m + 1))) (K : ℝ),
        IsOpen V ∧ V.Nonempty ∧ V ⊆ Ω ∧ 0 < K ∧
        ∀ v ∈ V, ∀ x ∈ W,
          Transverse ((fun y ↦ concatenate y (singletonCoord (f y))) '' W) v K
            (concatenate x (singletonCoord (f x))) ∧
          Transverse ((fun y ↦ concatenate y (singletonCoord (g y))) '' W) v K
            (concatenate x (singletonCoord (g x)))) D := by
  obtain ⟨P,K,hP,hΩ,hK,hpair⟩ := directions hop hn
  let _ := hP.to_subtype
  let φ := fun (p : Point m → ℝ) x ↦ concatenate x (singletonCoord (p x))
  let B := fun p (v : P) ↦ {x ∈ D | φ p x ∈
    {z ∈ φ p '' D | Transverse (φ p '' D) v.val K z}}
  have hb (p : Point m → ℝ) (hp : S.DefScalar univ p) (v : P) : S.DefSet (B p v) := by
    have hφ : S.DefSet (φ p '' D) := S.defMap_subset hm one_pos hp hd (subset_univ _)
    exact section_base_def hm (transverse_def (Nat.succ_pos _) hφ v.val hK.le) hd hp
  let A := fun v : P ↦ B f v ∩ B g v
  have ha (v : P) : S.DefSet (A v) :=
    (show Test S (fun x ↦ x ∈ B f v) from hb f hf v).conj
      (show Test S (fun x ↦ x ∈ B g v) from hb g hg v)
  have hsub (v : P) : A v ⊆ D := fun _ h ↦ h.1.1
  have hcov (x) (hx : x ∈ D) : ∃ v : P, x ∈ A v := by
    obtain ⟨v,hv,h₁,h₂⟩ := hpair D x hx ho f g
      ((hc.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hx))
      ((he.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hx))
    exact ⟨⟨v,hv⟩,⟨hx,mem_image_of_mem _ hx,h₁⟩,hx,mem_image_of_mem _ hx,h₂⟩
  obtain ⟨T,hT,ht,hD⟩ := interior_cover ho ha hsub hcov
  refine ⟨T,hT,?_,hD⟩
  intro W hw
  obtain ⟨hWD,v,hW⟩ := ht W hw
  have hwA : W ⊆ A v := hW ▸ interior_subset
  let r := 1 / (2 * K)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨hWD,hW.symm ▸ S.interior_def (ha v),hW.symm ▸ isOpen_interior,
    Ω ∩ Metric.ball v.val r,2 * K,hop.inter Metric.isOpen_ball,
    ⟨v.val,hΩ v.property,Metric.mem_ball_self hr⟩,inter_subset_left,by positivity,?_⟩
  intro u hu x hx
  have hdist : ‖u - v.val‖ ≤ 1 / (2 * K) := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hu.2).le
  have hp (p : Point m → ℝ) (h : x ∈ B p v) :
      Transverse (φ p '' W) u (2 * K) (φ p x) := by
    have h₀ : Transverse (φ p '' D) v.val K (φ p x) := h.2.2
    exact Filter.Eventually.filter_mono (nhdsWithin_mono _ (image_mono hWD))
      (h₀.perturb hK hdist)
  exact ⟨hp f (hwA hx).1,hp g (hwA hx).2⟩

#print axioms directed_domains

end DefinableGradient.Cover
