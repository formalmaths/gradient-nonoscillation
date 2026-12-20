module

public import DefinableGradient.PolarItineraryShort

/-! # The sign integrals and stopping estimate -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Height
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open FrameRows ExteriorOrder

variable (C : Excursions.Data) {t : ℝ} {y : Point C.m}

open FrameCalc FrameSmooth
variable {Ξ : Mat C.k} {S : Matrix (Fin C.k) (Fin C.m) ℝ}

variable {E : Set (Point (C.m + 1))} {τ : ℝ}

variable {φ : ℝ → Point (C.m + 1)}

variable {p : ℕ+} {l : Point (C.m + 1) → Point p}

variable {𝓐 𝓒 : Set (Set (Point (dim C.m C.k)))}
  {f : Point (dim C.m C.k) → Point p}

variable {v : Point C.k}

variable {G : Set (Set ℝ)}

variable {D : Set ℝ} {m : ℕ+}

variable {s t R κ δ α : ℝ} {W : ℝ → ℝ} {a : Point p}

/-- Theorem 4.8 (nri:polar). Convergence of the bounded definable
observation via Lemmas 4.4 and 3.5. -/
theorem observation_limit (hE : E ∈ family C) (hb : Bornology.IsBounded (l '' E))
    (hd : C.S.DefMap E l) :
    ∃ a, HasLimit C.exterior (times C E) (l ∘ C.Q) a := by
  obtain ⟨b,hb'⟩ := (polar_tests_original C).1.convergence (q := p) hE.1 l hb hd
  refine ⟨b,?_⟩
  intro ε hε
  obtain ⟨V,hV,h⟩ := hb' _ (half_pos hε)
  have ht := (exterior_original C).1.1
  refine ht.upward (ht.inter hE.1.2.2 hV.2.2) ?_ ((sep_subset _ _).trans (ht.domain hE.1.2.2))
  intro t h'
  exact ⟨h'.1,((h _ h'.1.2 h'.2.2).trans_eq (mul_one _)).trans_lt (half_lt_self hε)⟩

/-- Theorem 4.8 (nri:polar, eq:polar-sign-integral). Apply the
coordinate fundamental theorem on each convex piece as in 3.37.
Cost.total_cost sums Cost.sign_integral over coordinates and pieces. -/
theorem sign_sum (ho : IsOpen E) (hl : ContDiffOn ℝ 1 l E)
    (hv : ∀ t ∈ times C E, deriv (l ∘ C.Q) t = f (C.x t))
    (hst : s ≤ t) (hi : Icc s t ⊆ times C E) (hδ : 0 < δ)
    (ha : ∀ b ∈ Icc s t, ‖(l ∘ C.Q) b - a‖ ≤ δ)
    (hI : Icc s t ∈ PieceBlocks (d := dim C.m C.k) C.J C.x (refinement C 𝓐 f) m) :
    (∫ b in s..t, ‖deriv (l ∘ C.Q) b‖) ≤ 2 * p.val * m.val * δ := by
  obtain ⟨ht,_,hc,_⟩ := observation C ho hl
  obtain ⟨_,_,P,hP,hfin,hcard,hconv,hmem⟩ := hI
  refine Cost.total_cost ht hc hi ha hst hδ hP hfin hcard ?_
  intro Z hZ
  obtain ⟨_,⟨_,_,_,⟨v,_,rfl⟩,rfl,_⟩,hz⟩ := hmem Z hZ
  refine ⟨hconv Z hZ,fun i ↦ ⟨v i,?_⟩⟩
  intro b hb
  rw [hv b (hi ((hP.1 _ hZ).1 hb))]
  have he : Cost.vector (d := dim C.m C.k) (p := p) f (C.x b) = v :=
    (hz (mem_image_of_mem C.x hb)).2
  exact congrArg Subtype.val (congrFun he i)

/-- Theorem 4.8 (nri:polar, eq:polar-stop). Combine the interval
inequality with the sign integral and the two endpoint bounds. -/
theorem stop (ho : IsOpen E) (hl : ContDiffOn ℝ 1 l E)
    (hv : ∀ t ∈ times C E, deriv (l ∘ C.Q) t = f (C.x t))
    (hR : 1 ≤ R) (hw : ∀ s ∈ times C E, ∀ t ∈ times C E, s ≤ t → Icc s t ⊆ times C E →
      W t - W s ≤ -(16 : ℝ)⁻¹ * (∫ b in s..t, ‖deriv C.ω b‖) +
        R * (∫ b in s..t, ‖deriv (l ∘ C.Q) b‖))
    (hst : s ≤ t) (hi : Icc s t ⊆ times C E) (hδ : 0 < δ)
    (hκ : 64 * (1 + R * m.val * p.val) * δ = κ)
    (ha : ∀ b ∈ Icc s t, ‖W b - α‖ + ‖(l ∘ C.Q) b - a‖ < δ)
    (hI : Icc s t ∈ PieceBlocks (d := dim C.m C.k) C.J C.x (refinement C 𝓐 f) m) :
    (∫ b in s..t, ‖deriv C.ω b‖) ≤ κ / 2 := by
  have hu := sign_sum C ho hl hv hst hi hδ
    (a := a) (fun _ h ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (ha _ h).le) hI
  have hbound (b) (h : b ∈ Icc s t) : |W b - α| ≤ δ := by
    rw [← Real.norm_eq_abs]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (ha b h).le
  have hs := left_mem_Icc.mpr hst
  have ht := right_mem_Icc.mpr hst
  calc
    _ ≤ 16 * (W s - W t + R * (∫ b in s..t, ‖deriv (l ∘ C.Q) b‖)) := by
      linarith [hw s (hi hs) t (hi ht) hst hi]
    _ ≤ 32 * (1 + R * m.val * p.val) * δ := by
      linarith [(abs_le.mp (hbound s hs)).2,(abs_le.mp (hbound t ht)).1,
        mul_le_mul_of_nonneg_left hu (zero_le_one.trans hR)]
    _ = κ / 2 := by rw [← hκ]; ring

#print axioms observation_limit
#print axioms sign_sum
#print axioms stop

end DefinableGradient.Polar.Height
