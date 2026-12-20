module

public import DefinableGradient.GenericPartial

/-! # Generic finite-order differentiability of a definable scalar function -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Generic
open Formula Minimum OMinimal
variable {m k : ℕ} {S : OMinimal} {U V W : Set (Point m)} {f : Point m → ℝ}

/-- Lemma 3.6(ii) (lem:width-restriction), the consequence of definable
smooth cell decomposition used for the width. For each prescribed finite
order the restriction is smooth on a definable dense open subset. -/
theorem scalar_smooth (hm : 0 < m) (ho : IsOpen U) (hu : S.DefSet U)
    (hf : S.DefScalar U f) (n : ℕ) : ∃ V, Good S U V ∧ ContDiffOn ℝ n f V := by
  induction n generalizing U f with
  | zero =>
    obtain ⟨V, hv, hc⟩ := generic_continuous hm ho hf
    exact ⟨V, hv, by simpa using hc⟩
  | succ n ih =>
    let e := EuclideanSpace.basisFun (Fin m) ℝ
    let P := fun (i : Fin m) (V : Set (Point m)) ↦
      ∃ d : Point m → ℝ, ContDiffOn ℝ n d V ∧
        ∀ x ∈ V, HasDerivAt (fun t : ℝ ↦ f (x + t • e i)) (d x) 0
    have h (i) : ∃ V, Good S U V ∧ P i V := by
      obtain ⟨V, hv, d, hdef, hd⟩ := generic_line hm ho hf (e i)
      obtain ⟨W, hw, hs⟩ := ih hv.op hv.defSet hdef
      exact ⟨W, hv.trans hw, d, hs, fun x hx ↦ hd x (hw.sub hx)⟩
    have hmono (i V W) (hs : W ⊆ V) : P i V → P i W := by
      rintro ⟨d, hc, hd⟩
      exact ⟨d, hc.mono hs, fun x hx ↦ hd x (hs hx)⟩
    obtain ⟨V, hv, hp⟩ := good_finite ho hu h hmono
    unfold P at hp
    choose d hc hd using hp
    exact ⟨V, hv, by simpa only [Nat.cast_succ] using smooth_succ hv.op hc hd⟩

/-- Lemma 3.6(ii) (lem:width-restriction), a dense open restriction
leaves an exceptional set strictly below full dimension. -/
theorem Good.exceptional (h : Good S U V) : dimension (U \ V) < (m : EReal) := by
  apply Boundary.small_of_interior
  by_contra hne
  obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.mp hne
  obtain ⟨y, hy, hyv⟩ := mem_closure_iff.mp (h.dense (interior_subset hx).1)
    _ isOpen_interior hx
  exact (interior_subset hy).2 hyv

#print axioms scalar_smooth
#print axioms Good.exceptional

end DefinableGradient.Generic
