module

public import DefinableGradient.SphereFieldEstimates

/-! # Regularity and the values of the polar trajectory -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {n : ℕ} {u : Point n → Point (C.m + 1)} {z : Point n → Point C.k}
  {p : Point (C.m + 1) × Point C.k}

open InnerProductSpace
variable {m k : ℕ}

variable {t : ℝ}

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-chain). The positive
normal radius and its unit direction on the actual times. -/
theorem direction (ht : t ∈ C.positiveTimes) :
    C.ω t = (C.ρ t)⁻¹ • C.n t ∧ C.ρ t • C.ω t = C.n t ∧ ‖C.ω t‖ = 1 := by
  obtain ⟨he,hn⟩ := C.radii.2.2 t ht.1
  have hp : 0 < C.ρ t := ht.2
  have h := C.direction t ⟨ht.1,(show C.r t ≠ 0 from he.trans_ne hp.ne')⟩
  rw [he] at h
  rw [h,smul_inv_smul₀ hp.ne',norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,← hn,
    inv_mul_cancel₀ hp.ne']
  exact ⟨rfl,rfl,rfl⟩

/-- Lemma 4.7 (lem:sphere-field, it:sphere-path). The actual
polar chart point and its image under Φ. -/
theorem chart_path (ht : t ∈ C.positiveTimes) :
    chartPoint C (C.Q t,C.ω t) = (C.B t,C.n t) ∧ C.Φ (C.B t,C.n t) = C.x t := by
  have he : C.Q t (Fin.last C.m) = C.ρ t := Fin.append_right _ _ (0 : Fin 1)
  constructor
  · change (fstCoord C.m 1 (C.Q t),C.Q t (Fin.last C.m) • C.ω t) = _
    rw [he,(direction C ht).2.1,Data.Q,fstCoord_concat]
  have h := Barrier.NoReturn.chart_path C.toNormal ht.1
  change C.Φ (unpack C.m C.k.val (concatenate (C.B t) (C.n t))) = _ at h
  rwa [unpack_cat] at h

/-- Lemma 4.7 (lem:sphere-field, it:sphere-path). The path lies
on the specified sphere and its potential is the physical energy. -/
theorem path_values (ht : t ∈ C.positiveTimes) :
    (C.Q t,C.ω t) ∈ sphere C ∧ C.energy t = L.f (C.Q t,C.ω t) := by
  have hb := (C.tube.1 (C.coords t ht.1).1).1
  have hq : C.Q t ∈ C.polarDomain := (PolarTests.point_mem C _ _).mpr ⟨hb,ht.2⟩
  obtain ⟨he,hx⟩ := chart_path C ht
  have h : (C.Q t,C.ω t) ∈ disk C := by
    refine ⟨hq,?_⟩
    change chartPoint C (C.Q t,C.ω t) ∈ C.T ∩ C.Φ ⁻¹' C.Ω
    rw [he,mem_inter_iff,mem_preimage,hx]
    exact ⟨(C.coords _ ht.1).1,C.flow.range (C.time.domain C.visits.1 ht.1)⟩
  refine ⟨⟨h,(direction C ht).2.2⟩,?_⟩
  rw [L.potential _ h,L.radius _ h.1]
  change C.F (C.x t) = C.F (C.Φ (chartPoint C (C.Q t,C.ω t)))
  rw [he,hx]

/-- Lemma 4.7 (lem:sphere-field, it:sphere-path). Smoothness on
the open set of positive times, before differentiating the quotient. -/
theorem path_smooth :
    IsOpen C.positiveTimes ∧ ContDiffOn ℝ 1 C.ρ C.positiveTimes ∧
      ContDiffOn ℝ 1 (fun t ↦ (C.Q t,C.ω t)) C.positiveTimes := by
  obtain ⟨hj,hc⟩ := Barrier.NoReturn.visits_data C.toNormal
  have hp : IsOpen C.positiveTimes := C.radii.2.1.isOpen_inter_preimage hj isOpen_Ioi
  have hs : C.positiveTimes ⊆ C.𝓙 := inter_subset_left
  have hn : ∀ t ∈ C.positiveTimes, C.n t ≠ 0 := by
    intro t ht
    exact norm_pos_iff.mp ((show 0 < C.ρ t from ht.2).trans_eq (C.radii.2.2 _ ht.1).2)
  have hr : ContDiffOn ℝ 1 C.ρ C.positiveTimes :=
    ((hc.snd.mono hs).norm ℝ hn).congr (fun _ ht ↦ (C.radii.2.2 _ ht.1).2)
  have hQ : ContDiffOn ℝ 1 C.Q C.positiveTimes :=
    (unpack C.m 1).symm.contDiff.comp_contDiffOn
      ((hc.fst.mono hs).prodMk (Barrier.scalarIsometry.contDiff.comp_contDiffOn hr))
  exact ⟨hp,hr,hQ.prodMk (((hr.inv (fun _ h ↦ (show (0 : ℝ) < _ from h.2).ne')).smul
    (hc.snd.mono hs)).congr (fun _ ht ↦ (direction C ht).1))⟩

#print axioms direction
#print axioms chart_path
#print axioms path_values
#print axioms path_smooth

end DefinableGradient.Polar.Comparison
