module

public import DefinableGradient.CapEndLimit

/-! # Upper bounds for the joint endpoint oscillation -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Cap.Endpoint
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp
variable {j l : ℕ+} {S : OMinimal} {O : Set (Point j)}
    {b w : ℝ} {G : Point j × ℝ → Point l} {A : Point j → Point l} {y : Point j}
open Levels.Choice

/-- Lemma 5.3 (lem:cap-extension, eq:cap-oscillation). The joint upper limit
in the product topology, with the base value A(y) held fixed. -/
def oscillation (O : Set (Point j)) (b w : ℝ) (G : Point j × ℝ → Point l)
    (A : Point j → Point l) (y : Point j) :=
  limsup (fun z ↦ ‖G z - A y‖) (𝓝[O ×ˢ Ioo 0 b] (y,w))

/-- Lemma 5.3 (lem:cap-extension). Boundedness for the limsup of the errors. -/
theorem error_bounded (hbd : Bornology.IsBounded (G '' (O ×ˢ Ioo 0 b))) (a : Point l) :
    (𝓝[O ×ˢ Ioo 0 b] (y,w)).IsBoundedUnder (· ≤ ·) (fun z ↦ ‖G z - a‖) := by
  obtain ⟨K,hK⟩ := hbd.exists_norm_le
  apply isBoundedUnder_of_eventually_le (a := K + ‖a‖)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (norm_sub_le _ _).trans (add_le_add_left (hK _ (mem_image_of_mem G hz)) _)

/-- Lemma 5.3 (lem:cap-extension). The joint limsup is nonnegative. -/
theorem oscillation_nonneg (hb : 0 < b) (hw : w = 0 ∨ w = b)
    (hbd : Bornology.IsBounded (G '' (O ×ˢ Ioo 0 b))) (hy : y ∈ O) :
    0 ≤ oscillation O b w G A y := by
  have := (approaches hb hw hy).2
  exact le_limsup_of_le (error_bounded hbd (A y))
    (fun _ h ↦ let ⟨_,he⟩ := h.exists; (norm_nonneg _).trans he)

/-- Lemma 5.3 (lem:cap-extension). Use the same neighborhoods in the
product and in the ordered Euclidean coordinates of the graph. -/
theorem error_near (G : Point j × ℝ → Point l) (a : Point l) (r : ℝ) :
    (∀ᶠ z in 𝓝[O ×ˢ Ioo 0 b] (y,w), ‖G z - a‖ < r) ↔
      ∃ d > (0 : ℝ), ∀ x ∈ tube O b, ‖x - pair (y,w)‖^2 < d^2 →
        dist ((G ∘ readPair) x) a < r := by
  have hc : Continuous (readPair (m := j.val)) := (splitHomeo j).symm.continuous
  have ht : Tendsto readPair (𝓝[tube O b] (pair (y,w))) (𝓝[O ×ˢ Ioo 0 b] (y,w)) := by
    have h := (hc.continuousWithinAt (x := pair (y,w))).tendsto_nhdsWithin
      (show MapsTo readPair (tube O b) (O ×ˢ Ioo 0 b) from fun _ h ↦ h)
    rwa [read_pair] at h
  have hp : Continuous (pair (n := j.val)) := (splitHomeo j).continuous
  have ht' := (hp.continuousWithinAt (x := (y,w))).tendsto_nhdsWithin
    (show MapsTo pair (O ×ˢ Ioo 0 b) (tube O b) from fun z hz ↦ by
      rwa [tube,mem_preimage,read_pair])
  constructor
  · intro h
    obtain ⟨d,hd,hu⟩ := Metric.mem_nhdsWithin_iff.mp (ht.eventually h)
    refine ⟨d,hd,fun x hx h' ↦ ?_⟩
    rw [dist_eq_norm]
    refine hu ⟨Metric.mem_ball.mpr ?_,hx⟩
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hd.le).mp h'
  · rintro ⟨d,hd,h⟩
    have hh : ∀ᶠ x in 𝓝[tube O b] (pair (y,w)), x ∈ Metric.ball (pair (y,w)) d :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hd)
    filter_upwards [ht'.eventually hh,self_mem_nhdsWithin] with z hz hz'
    have hx : pair z ∈ tube O b := by rwa [tube,mem_preimage,read_pair]
    rw [Metric.mem_ball,dist_eq_norm] at hz
    have hh := h _ hx ((sq_lt_sq₀ (norm_nonneg _) hd.le).mpr hz)
    rwa [Function.comp_apply,read_pair,dist_eq_norm] at hh

/-- Lemma 5.3 (lem:cap-extension, eq:cap-oscillation). Test each upper
bound with strict inequalities at all larger values. -/
theorem oscillation_le (hb : 0 < b) (hw : w = 0 ∨ w = b)
    (hbd : Bornology.IsBounded (G '' (O ×ˢ Ioo 0 b))) (hy : y ∈ O) (r : ℝ) :
    oscillation O b w G A y ≤ r ↔ ∀ t > r, ∃ d > (0 : ℝ), ∀ x ∈ tube O b,
      ‖x - pair (y,w)‖^2 < d^2 → dist ((G ∘ readPair) x) (A y) < t := by
  have := (approaches hb hw hy).2
  rw [oscillation,limsup_le_iff (isCoboundedUnder_le_of_le _ (fun _ ↦ norm_nonneg _))
    (error_bounded hbd _)]
  exact forall_congr' fun t ↦ forall_congr' fun _ ↦ error_near G (A y) t

#print axioms oscillation
#print axioms error_bounded
#print axioms oscillation_nonneg
#print axioms error_near
#print axioms oscillation_le

end DefinableGradient.Cap.Endpoint
