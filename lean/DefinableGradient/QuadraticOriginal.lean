module

public import DefinableGradient.QuadraticBounds
public import DefinableGradient.QuadraticSelector
public import DefinableGradient.QuadraticContradiction

/-! # The quadratic bound for the base derivative -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Barrier
open OMinimal Formula

/-- Lemma 2.55 (nri:s2:quadratic). Choose closed fiber balls and form
the bad set for the base-derivative quotient. On its interior choose the
minimum-norm selector, apply the two differentiation steps, and conclude
that the interior is empty. Select the positive bound and radius on the
full-dimensional regular part of the complement. -/
theorem quadratic_original : QuadraticStatement := by
  intro S m k U D G h ε he
  obtain ⟨width,hw,hball⟩ := closed_radius h.base.2 h.domain.1 h.domain.2.1 h.section_mem
  obtain ⟨hHC,hH,hpC,hp⟩ := h.fields
  let E := bad U width ε (baseNorm G) (vertGrad G)
  let W := interior E
  let F := selectorDomain W width ε (baseNorm G) (vertGrad G)
  obtain ⟨hE,hW,hF,u,hu,hmin,hgerm⟩ := quadratic_selector h.base.2 hw he.1 he.2.2
    (fun b hb ↦ (hball b hb).1.1) (fun b hb ↦ (hball b hb).2) hH hp hHC hpC h.baseNorm_zero
  have hWU : W ⊆ U := fun _ hb ↦ (interior_subset hb : _ ∈ E).1
  have hFW (z) (hz : z ∈ F) : fstCoord m 1 z ∈ W ∧ 0 < last m 1 z 0 := ⟨hz.1,hz.2.1⟩
  have hmap (z) (hz : z ∈ F) : concatenate (fstCoord m 1 z) (u z) ∈ D :=
    (hball _ (hWU (hFW z hz).1)).2 _ (hmin z hz).1.1
  have hbound (z) (hz : z ∈ F) : baseNorm G (concatenate (fstCoord m 1 z) (u z)) =
      (last m 1 z 0) ^ 2 ∧ ε (fstCoord m 1 z) *
        ‖vertGrad G (concatenate (fstCoord m 1 z) (u z))‖ ^ 2 ≤ (last m 1 z 0) ^ 2 :=
    (hmin z hz).1.2
  have hempty : W = ∅ := contradiction h he hWU isOpen_interior hW hF hFW hu hmap hbound
    (fun x hx ↦ (hgerm x hx).1) (fun x hx ↦ (hgerm x hx).2)
  exact quadratic_of_bad_small h he hw hball hE (Boundary.small_of_interior E hempty)

#print axioms quadratic_original

end DefinableGradient.Barrier
