module

public import DefinableGradient.VisitTollVelocity

/-! # The chain rule and the transferred base limit -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.Toll
open Matrix OMinimal Formula Minimum Time NormalChart

variable (C : DiskVisits) {p : ℕ+} {R τ : ℝ} {E : Set (Point C.m)}
  {l : Point C.m → Point p} {F : ℝ → ℝ}

/-- Proposition 3.40 (nri:glorder:toll, eq:s3-native-derivative).
The time derivative of the observation is the definable physical
velocity along x. The second formula uses the chain rule along y. -/
theorem native_derivative (hE : E ∈ C.family) (ho : IsOpen E) (hs : E ⊆ C.W)
    (hl : ContDiffOn ℝ 1 l E) (hd : C.S.DefMap E l) :
    ∃ f : Point (dim C.m C.k) → Point p, C.S.DefMap univ f ∧
      (∀ x ∉ region C E, f x = 0) ∧
      (∀ x ∈ region C E, f x = fderiv ℝ (l ∘ proj C) x (C.X x)) ∧
      (∀ t ∈ times C E, deriv (l ∘ C.y) t = f (C.x t)) ∧
      ∀ t ∈ times C E, deriv (l ∘ C.y) t = fderiv ℝ l (C.y t) (deriv C.y t) := by
  obtain ⟨f,hf,hz,he⟩ := velocity C hE ho hs hl hd
  obtain ⟨hr,hp,hc⟩ := region_data C ho hs
  obtain ⟨ht,hj,_,_,hx,hy⟩ := times_data C ho hl
  have hg : ContDiffOn ℝ 1 (l ∘ proj C) (region C E) :=
    hl.comp (hc.of_le (by norm_num)) hp
  refine ⟨f,hf,hz,he,?_,?_⟩
  · intro t h
    have hu := (hg.contDiffAt (hr.mem_nhds (hx h))).differentiableAt one_ne_zero
    have hpath := C.flow.flow t (C.time.domain C.visits.1 (hj h))
    have heq : l ∘ C.y =ᶠ[𝓝 t] (l ∘ proj C) ∘ C.x := by
      filter_upwards [ht.mem_nhds h] with r hr' using congrArg l (hy hr')
    rw [heq.deriv_eq,he _ (hx h)]
    exact (hu.hasFDerivAt.comp_hasDerivAt _ hpath).deriv
  · intro t h
    have hu := (hl.contDiffAt (ho.mem_nhds h.2)).differentiableAt one_ne_zero
    have hd := ((disk_open C).2.2.fst.contDiffAt
      ((disk_open C).1.mem_nhds h.1)).differentiableAt one_ne_zero
    exact (hu.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv

/-- Proposition 3.40 (nri:glorder:toll, eq:s3-source-limit).
Use 3.8(i) and 3.5 to obtain α. Apply 3.39(iv) on the intersection
with E at half the prescribed tolerance. -/
theorem source_limit (hE : E ∈ C.family) (hb : Bornology.IsBounded (l '' E))
    (hd : C.S.DefMap E l) :
    ∃ α : Point p, ∀ τ ∈ Ioo (0 : ℝ) 1, ∃ B ∈ C.𝓓, B ∩ C.Ldisk ⊆ C.Ldisk ∩ C.y ⁻¹' E ∧
      ∀ t ∈ B ∩ C.Ldisk, ‖profile C.toWidth t‖ ≤ C.K + 1 ∧
        ‖(l ∘ C.y) t - α‖ + ‖C.z t - profile C.toWidth t‖ ≤ τ := by
  obtain ⟨α,hα⟩ := C.toWidth.complete_family.convergence (q := p) hE l hb hd
  refine ⟨α,?_⟩
  intro τ ht
  obtain ⟨D,hD,h⟩ := hα _ (half_pos ht.1)
  obtain ⟨B,hB,_,_,hinc⟩ := disk_inclusion C _ (C.toWidth.complete_family.inter_mem hE hD)
    (τ/2) ⟨half_pos ht.1,(half_lt_self ht.1).trans ht.2⟩
  have h₁ (t) (h : t ∈ B ∩ C.Ldisk) : t ∈ C.times ∧ ‖C.z t‖ ≤ C.K := by
    have hh := h.2
    rw [C.inDisk,C.closedDisk,mem_inter_iff,mem_preimage,Metric.mem_closedBall,
      dist_zero_right] at hh
    exact hh
  refine ⟨B,hB,fun t ht ↦ ⟨ht.2,(hinc ⟨ht.1,(h₁ t ht).1⟩).2.1.1⟩,?_⟩
  intro t ht'
  obtain ⟨htm,hz⟩ := h₁ t ht'
  obtain ⟨_,⟨hy,hdy⟩,hclose⟩ := hinc (show t ∈ B ∩ C.times from ⟨ht'.1,htm⟩)
  have hh : ‖l (C.y t) - α‖ ≤ τ/2 := (h _ hy hdy).trans_eq (mul_one _)
  constructor
  · linarith [norm_sub_norm_le (profile C.toWidth t) (C.z t),ht.2]
  · rw [norm_sub_rev (C.z t)]
    exact (add_le_add hh hclose).trans_eq (add_halves τ)

#print axioms native_derivative
#print axioms source_limit

end DefinableGradient.Visits.Toll
