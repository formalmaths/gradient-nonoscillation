module

public import DefinableGradient.AnnularCover
import Mathlib.Tactic.Linarith

/-!
# Proposition 7.3, the finite union of incidence times

The two hypotheses used from earlier arguments are Lemma 7.1 and the exact
tail conclusion (ii). Both are explicit inputs to the last theorem.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient
namespace Annular

variable {I P : Set ℝ} {z s d T : ℝ} {e : ℕ} {m : ℕ} {θ : ℝ → Point m} {A : Set (Point m)}

/-- Proposition 7.3(iii) (nri:annular). The oriented compact interval from
zs to max(zs,d), expressed via the inverse of multiplication by z. -/
theorem middle_interval (hi : Convex ℝ I) (hs : s ∈ interior I) (hz : IsSign z)
    (hd : d ∈ OrientedTail (interior I) z T) :
    let H := (fun t ↦ z * t) ⁻¹' Icc (z * s) (max (z * s) d)
    H ⊆ interior I ∧ IsCompact H ∧ Convex ℝ H := by
  intro H
  have hsd : z * s ∈ orientedInterior I z := by
    change z * (z * s) ∈ interior I
    rwa [sign_twice hz]
  have hd' : d ∈ orientedInterior I z := by
    obtain ⟨t, ht, he⟩ := hd.1
    change z * d ∈ interior I
    rwa [← he, sign_twice hz]
  have hmax : max (z * s) d ∈ orientedInterior I z := by
    rcases le_total (z * s) d with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hcv : Convex ℝ (orientedInterior I z) :=
    hi.interior.linear_preimage (LinearMap.mul ℝ ℝ z)
  refine ⟨?_, ?_, (convex_Icc _ _).linear_preimage (LinearMap.mul ℝ ℝ z)⟩
  · intro t ht
    have h : z * (z * t) ∈ interior I := hcv.ordConnected.out hsd hmax ht
    rwa [sign_twice hz] at h
  · let p := fun t : ℝ ↦ z * t
    have hinv : Function.LeftInverse p p := sign_twice hz
    have him : image p = preimage p := image_eq_preimage_of_inverse hinv hinv
    change IsCompact (p ⁻¹' Icc (z * s) (max (z * s) d))
    rw [← him]
    exact isCompact_Icc.image (continuous_const.mul continuous_id)

/-- Proposition 7.3(iii) (nri:annular). An oriented side through an interior
time contains at most one point of I outside its interior. -/
theorem at_most_one_endpoint (hi : Convex ℝ I) (hs : s ∈ interior I) (hz : IsSign z) :
    ({t ∈ I | 0 ≤ z * (t - s)} \ interior I).Subsingleton := by
  have maximal {t : ℝ} (ht : t ∈ {t ∈ I | 0 ≤ z * (t - s)} \ interior I)
      {u : ℝ} (hu : u ∈ I) : z * u ≤ z * t := by
    by_contra! hlt
    have hst : 0 < z * (t - s) := by
      refine lt_of_le_of_ne ht.1.2 ?_
      intro he
      have heq : t = s := by rcases hz with rfl | rfl <;> linarith
      exact ht.2 (heq.symm ▸ hs)
    apply ht.2
    rw [mem_interior_iff_mem_nhds]
    rcases hz with rfl | rfl
    · exact mem_of_superset (Ioo_mem_nhds (show u < t by linarith) (show t < s by linarith))
        (Ioo_subset_Icc_self.trans (hi.ordConnected.out hu (interior_subset hs)))
    · exact mem_of_superset (Ioo_mem_nhds (show s < t by linarith) (show t < u by linarith))
        (Ioo_subset_Icc_self.trans (hi.ordConnected.out (interior_subset hs) hu))
  intro t ht u hu
  have he := le_antisymm (maximal hu ht.1.1) (maximal ht hu.1.1)
  rcases hz with rfl | rfl <;> linarith

/-- Proposition 7.3(iii) (nri:annular). The indicator on the remaining open
tail is constant by (ii), including when the compact interval is a singleton. -/
theorem tail_decision (hz : IsSign z) (hd : d ∈ OrientedTail (interior I) z T)
    (htail : ∀ r ∈ OrientedTail (interior I) z T ∩ Ici d, Blocks.hit θ A (z * r) = e)
    (s : ℝ) :
    let P := I ∩ θ ⁻¹' A
    let R := {t ∈ interior I | max (z * s) d < z * t}
    P ∩ R = ∅ ∨ P ∩ R = R := by
  intro P R
  apply constant_inter (p := e = 1)
  intro t ht
  have hdt := (max_lt_iff.mp ht.2).2
  have hzt : z * t ∈ OrientedTail (interior I) z T ∩ Ici d :=
    ⟨⟨mem_image_of_mem _ ht.1, lt_trans hd.2 hdt⟩, hdt.le⟩
  have he := htail (z * t) hzt
  rw [sign_twice hz] at he
  exact (mem_target (θ := θ) (A := A) (interior_subset ht.1)).trans (by rw [he])

#print axioms middle_interval
#print axioms at_most_one_endpoint
#print axioms tail_decision


/-- Proposition 7.3(iii) (nri:annular). For one sign, split off a compact
piece in the interior, the open tail of constant incidence and a possible endpoint. -/
theorem one_side (hi : Convex ℝ I) (hs : s ∈ interior I) (hz : IsSign z)
    (hd : d ∈ OrientedTail (interior I) z T)
    (htail : ∀ r ∈ OrientedTail (interior I) z T ∩ Ici d, Blocks.hit θ A (z * r) = e)
    (hlocal : ∀ q ∈ interior I, ∀ η : ℝ, IsSign η →
      ∃ b : ℝ, 0 < b ∧ ∃ g ∈ ({0, 1} : Set ℕ), ∀ t : ℝ,
        0 < η * (q - t) → η * (q - t) < b → (t ∈ I ∩ θ ⁻¹' A ↔ g = 1)) :
    FiniteConvexUnion ((I ∩ θ ⁻¹' A) ∩ {t ∈ I | 0 ≤ z * (t - s)}) := by
  let P := I ∩ θ ⁻¹' A
  let K := {t ∈ I | 0 ≤ z * (t - s)}
  let a := max (z * s) d
  let H := (fun t ↦ z * t) ⁻¹' Icc (z * s) a
  let R := {t ∈ interior I | a < z * t}
  obtain ⟨hsub, hcomp, hcv⟩ := middle_interval hi hs hz hd
  have hp : FiniteConvexUnion (P ∩ H) :=
    compact_pieces hcomp hcv (fun q hq ↦ hlocal q (hsub hq))
  have hr : Convex ℝ R :=
    hi.interior.inter ((convex_Ioi a).linear_preimage (LinearMap.mul ℝ ℝ z))
  have hpr : Convex ℝ (P ∩ R) := by
    rcases tail_decision hz hd htail s with h | h
    · change P ∩ R = ∅ at h
      rw [h]
      exact convex_empty
    · change P ∩ R = R at h
      rwa [h]
  have hendpoint : Convex ℝ (P ∩ (K \ interior I)) :=
    ((at_most_one_endpoint hi hs hz).anti inter_subset_right).convex
  have he : K ∩ interior I = H ∪ R := by
    ext t
    constructor
    · rintro ⟨⟨_, ht⟩, hti⟩
      rw [mul_sub] at ht
      rcases le_or_gt (z * t) a with h | h
      · exact Or.inl ⟨sub_nonneg.mp ht, h⟩
      · exact Or.inr ⟨hti, h⟩
    · intro ht
      have hti : t ∈ interior I := ht.elim (fun h ↦ hsub h) (fun h ↦ h.1)
      refine ⟨⟨interior_subset hti, ?_⟩, hti⟩
      rw [mul_sub]
      apply sub_nonneg.mpr
      exact ht.elim (fun h ↦ h.1) (fun h ↦ (le_max_left _ _).trans h.2.le)
  have hk : K = (H ∪ R) ∪ (K \ interior I) := by
    rw [← he]
    exact (inter_union_sdiff K (interior I)).symm
  have hfull : P ∩ K = ((P ∩ H) ∪ (P ∩ R)) ∪ (P ∩ (K \ interior I)) := by
    conv_lhs => rw [hk, inter_union_distrib_left, inter_union_distrib_left]
  change FiniteConvexUnion (P ∩ K)
  rw [hfull]
  exact union_pieces (union_pieces hp (single_piece hpr)) (single_piece hendpoint)

#print axioms one_side

end Annular

open Annular

/-- Proposition 7.3(iii) (nri:annular, eq:end-union), conditional on Lemma 7.1
and the tail conclusion 7.3(ii). The finite family consists of convex subsets
of the original time interval. -/
theorem annular_union (hlim : OpenLimitStatement) (S : OMinimal) (n : ℕ+)
    (U : Set (Point n)) (ho : IsOpen U) (hu : S.DefSet U)
    (F : Point n → ℝ) (hf : ContDiffOn ℝ 1 F U) (hdf : S.DefScalar U F)
    (A : Set (Point n)) (hAU : A ⊆ U) (ha : S.DefSet A)
    (M : Point n → Mat n) (hm : MetricValues U M) (I : Set ℝ) (hi : Convex ℝ I)
    (θ : ℝ → Point n) (hc : ContDiffOn ℝ 1 θ I) (hmap : MapsTo θ I U)
    (hd : ∀ t ∈ interior I, HasDerivAt θ (-metricGradient M F (θ t)) t)
    (Z : Set ℝ) (hz : ∀ z ∈ Z, IsSign z)
    (D : ∀ z : Z, AnnularEnd S (n := n) U M (interior I) θ z.val)
    (htail : ∀ z : Z, ∃ d ∈ OrientedTail (interior I) z.val (D z).T,
      ∃ e ∈ ({0, 1} : Set ℕ), ∀ r ∈ OrientedTail (interior I) z.val (D z).T ∩ Ici d,
        Blocks.hit θ A (z.val * r) = e) :
    ∀ s ∈ interior I, S.DefMatrix U M → LocallyLipschitzOn U M →
      ∃ H : Set (Set ℝ), (∀ C ∈ H, C ⊆ I ∧ Convex ℝ C) ∧ H.Finite ∧
        (I ∩ θ ⁻¹' A) ∩ (⋃ z ∈ Z, {t ∈ I | 0 ≤ z * (t - s)}) = ⋃₀ H := by
  intro s hs hmdef hl
  let P := I ∩ θ ⁻¹' A
  let K := fun z : ℝ ↦ {t ∈ I | 0 ≤ z * (t - s)}
  have hlocal (q : ℝ) (hq : q ∈ interior I) (η : ℝ) (hη : IsSign η) :
      ∃ b : ℝ, 0 < b ∧ ∃ g ∈ ({0, 1} : Set ℕ), ∀ t : ℝ,
        0 < η * (q - t) → η * (q - t) < b → (t ∈ P ↔ g = 1) := by
    obtain ⟨b, hb, g, hg, hconst⟩ :=
      interior_side hlim ho hu hf hdf hAU ha hm hmdef hl hi hc hmap hd hq hη
    refine ⟨b, hb, g, hg, ?_⟩
    intro t ht ht'
    obtain ⟨hti, he⟩ := hconst t ht ht'
    exact (mem_target (θ := θ) (A := A) (interior_subset hti)).trans (by rw [he])
  have hzfin : Z.Finite := ((finite_singleton (1 : ℝ)).insert (-1)).subset
    (fun z h ↦ hz z h)
  have h : FiniteConvexUnion (P ∩ ⋃ z ∈ Z, K z) := by
    simp only [inter_iUnion]
    apply indexed_pieces hzfin
    intro z hz'
    obtain ⟨d, hd', e, _, he⟩ := htail ⟨z, hz'⟩
    exact one_side hi hs (hz z hz') hd' he hlocal
  obtain ⟨H, hfin, hconv, hH⟩ := h
  refine ⟨H, fun C hC ↦ ⟨?_, hconv C hC⟩, hfin, hH.symm⟩
  have hC' := subset_sUnion_of_mem hC
  rw [hH] at hC'
  exact hC'.trans (inter_subset_left.trans inter_subset_left)

#print axioms annular_union

end DefinableGradient
