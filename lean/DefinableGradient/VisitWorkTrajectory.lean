module

public import DefinableGradient.VisitWorkEnergy

/-! # Profile trajectories on actual disk visits -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.DiskWork
open Matrix OMinimal Formula Minimum Time NormalChart

variable (C : DiskVisits) {p : ℕ+} {O U E : Set (Point C.m)}
  {φ : Point C.m → Point p}

/-- Lemma 3.41 (lem:s3-work, eq:s3-work-field). The lifted coordinates
stay in the restricted energy domain and realize the pulled velocity. -/
theorem work_field {t} (ht : t ∈ C.Ldisk ∩ C.y ⁻¹' U) :
    (C.y t,C.z t) ∈ domain C U ∩ (U ×ˢ C.Sdisk) ∧
      (deriv C.y t,deriv C.z t) = pulled C (C.y t,C.z t) := by
  obtain ⟨hd,hy⟩ := ht
  rw [C.inDisk] at hd
  have hw := (C.coordinates t hd.1).1
  have he := (disk_identities C t hd.1).1
  have ha : (C.y t,C.z t) ∈ C.𝓞 := by
    rw [C.admissible]
    refine ⟨hw,?_⟩
    rw [mem_preimage,he]
    exact C.flow.range (C.time.domain C.visits.1 ((disk_open C).2.1 hd.1))
  refine ⟨⟨⟨ha,hy,hw.2⟩,hy,hd.2⟩,(pulled_iff C hw _).mpr ?_⟩
  rw [he]
  exact disk_velocity C t hd.1

/-- Lemma 3.41 (lem:s3-work, def:profile-arc). Use 3.39 on the whole
closed time interval, with the differential equation on the interior. -/
theorem trajectory (hs : E ⊆ U) {s t : ℝ} (hi : Icc s t ⊆ C.Ldisk ∩ C.y ⁻¹' E) :
    ProfileTrajectory (m := ⟨C.m,C.positiveDim⟩) (k := C.k)
      (domain C U ∩ (U ×ˢ C.Sdisk)) (fun w ↦ (pulled C w).1)
      (fun w ↦ (pulled C w).2) E s t (fun b ↦ (C.y b,C.z b)) := by
  have hm : Icc s t ⊆ C.Ldisk ∩ C.y ⁻¹' U := fun _ h ↦ ⟨(hi h).1,hs (hi h).2⟩
  have ht : Icc s t ⊆ C.times := by
    intro b hb
    have h := (hi hb).1
    rw [C.inDisk] at h
    exact h.1
  obtain ⟨ho,_,hc⟩ := disk_open C
  refine ⟨fun _ hb ↦ (work_field C (hm hb)).1,hc.mono ht,
    fun _ hb ↦ ⟨(hi hb).2,mem_univ _⟩,?_⟩
  intro b hb
  have h := Ioo_subset_Icc_self hb
  have hy := (hc.fst.contDiffAt (ho.mem_nhds (ht h))).differentiableAt one_ne_zero
  have hz := (hc.snd.contDiffAt (ho.mem_nhds (ht h))).differentiableAt one_ne_zero
  have hp : HasDerivAt (fun r ↦ (C.y r,C.z r)) (deriv C.y b,deriv C.z b) b :=
    hy.hasDerivAt.prodMk hz.hasDerivAt
  rw [(work_field C (hm h)).2] at hp
  exact hp

/-- Lemma 3.41 (lem:s3-work, eq:s3-domain). Use the fixed half tolerance
to pass every member of the restricted family to the original time filter. -/
theorem transfer_base (hE : E ∈ C.family) :
    ∃ B ∈ C.𝓓, B ∩ C.Ldisk ⊆ C.times ∩ C.y ⁻¹' E := by
  obtain ⟨B,hB,_,_,h⟩ := disk_inclusion C E hE (1/2) (by constructor <;> norm_num)
  refine ⟨B,hB,?_⟩
  rintro t ⟨ht,hd⟩
  rw [C.inDisk] at hd
  exact ⟨hd.1,(h ⟨ht,hd.1⟩).2.1⟩

#print axioms work_field
#print axioms trajectory
#print axioms transfer_base

end DefinableGradient.Visits.DiskWork
