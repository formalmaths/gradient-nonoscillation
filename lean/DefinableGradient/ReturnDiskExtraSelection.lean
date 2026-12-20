module

public import DefinableGradient.ReturnDiskExtraDomain

/-! # Lemma 3.10 for the additional observations -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

variable (C : Anchored) {q : ℕ} {Z : Point C.m → Point q} {W N : Set (Point C.m)}
    {y : Point C.m} {R ε : ℝ}
local notation "𝓘" => Icc (1 / 2 : ℝ) 1

/-- Lemma 6.5 (lem:return-work, nri:extra). Apply Lemma 3.10 on the
closed interval of radial parameters, with constant weight one, in the
complete family restricted to N. -/
theorem extra_selection (ho : IsOpen (extraDomain C W)) (hd : DefProduct C.S (extraDomain C W))
    (hf : Cap.DefGraph C.S (extraDomain C W) (extra C Z))
    (hc : ContDiffOn ℝ 1 (extra C Z) (extraDomain C W))
    (hn : N ∈ C.family) (hN : IsOpen N) (hs : N ×ˢ 𝓘 ⊆ extraDomain C W)
    (hb : Bornology.IsBounded (extra C Z '' (N ×ˢ 𝓘)))
    (hr : ∀ y ∈ N, ∀ R ∈ 𝓘, ‖deriv (fun s ↦ extra C Z (y, s)) R‖ ≤ 1) :
    ∃ E ∈ C.family, IsOpen E ∧ E ⊆ N ∧ ∃ (l : ℕ+) (χ : Point C.m → Point l),
      Bornology.IsBounded (χ '' E) ∧ C.S.DefMap E χ ∧ ContDiffOn ℝ 2 χ E ∧
      ∀ y ∈ E, ∀ R ∈ 𝓘, ∀ c, ‖fderiv ℝ (fun u ↦ extra C Z (u, R)) y c‖ ≤
        4 * C.m * Real.sqrt (q + 1 : ℝ) * ‖fderiv ℝ χ y c‖ := by
  let J := {z : Point 1 | z 0 ∈ 𝓘}
  let A := extraDomain C W ∩ (N ×ˢ C.I)
  let D := {z : Point C.m × Point 1 | (z.1,z.2 0) ∈ A}
  let f := fun z : Point C.m × Point 1 ↦ extra C Z (z.1,z.2 0)
  have hj : C.S.DefSet J := (coord 0).inSet C.S (convex_Icc _ _)
  have hjb : Bornology.IsBounded J := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1,fun z h ↦ ?_⟩
    have he : Barrier.scalarIsometry (z 0) = z := by
      ext i
      exact congrArg (fun j ↦ z j) (Subsingleton.elim 0 i)
    have hh := Barrier.scalarIsometry.norm_map (z 0)
    rw [he,Real.norm_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1/2).trans h.1)] at hh
    exact hh.trans_le h.2
  have hp : ContDiff ℝ 1 (fun p : Point C.m × Point 1 ↦ (p.1,p.2 0)) :=
    contDiff_fst.prodMk (contDiff_euclidean.mp contDiff_snd 0)
  have hI : IsOpen C.I := by rw [C.interval]; exact isOpen_Ioo
  have hD : IsOpen D := (ho.inter (hN.prod hI)).preimage hp.continuous
  have hfc : ContDiffOn ℝ 1 f D := hc.comp hp.contDiffOn (fun _ h ↦ h.1)
  have hsub : N ×ˢ J ⊆ D := fun _ h ↦ ⟨hs ⟨h.1,h.2⟩,h.1,radius_mem C h.2⟩
  have hfb : Bornology.IsBounded (f '' (N ×ˢ J)) := by
    apply hb.subset
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨(z.1,z.2 0),hz,rfl⟩
  have ht : DefPairMap C.S (N ×ˢ J) (fun _ ↦ singletonCoord 1) := by
    apply DiskMetric.product_graph C.positiveDim
    intro n y z v hn' hy hZ hV
    exact ((hy.mem hn' C.positiveDim hn.2.1).conj (hZ.mem hn' (by decide) hj)).conj
      (hV.eq (fun _ ↦ Formula.const 1) C.S)
  have hdv (y) (hy : y ∈ N) (z) (hz : z ∈ J) :
      1 ≤ (1 : ℝ) ∧ ‖fderiv ℝ (fun w ↦ f (y,w)) z‖ ≤ 1 := by
    have h : (y,z 0) ∈ extraDomain C W := hs ⟨hy,hz⟩
    have h₁ := (hc.contDiffAt (ho.mem_nhds h)).differentiableAt one_ne_zero
    have h₂ : DifferentiableAt ℝ (fun t ↦ extra C Z (y,t)) (z 0) :=
      h₁.comp (z 0) ((differentiableAt_const y).prodMk differentiableAt_id)
    let P : Point 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
    have he := (h₂.hasDerivAt.hasFDerivAt.comp z (P.hasFDerivAt (x := z))).fderiv
    refine ⟨le_rfl,ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_⟩
    intro w
    rw [show fderiv ℝ (fun u ↦ f (y,u)) z = _ from he]
    change ‖w 0 • deriv (fun t ↦ extra C Z (y,t)) (z 0)‖ ≤ _
    rw [norm_smul,mul_comm]
    exact mul_le_mul (hr y hy _ hz) (PiLp.norm_apply_le w 0) (norm_nonneg _) zero_le_one
  obtain ⟨hdD,hdf⟩ := extra_domain C hn hd hf
  obtain ⟨E,⟨he,hes⟩,heO,l,χ,hχb,hχd,hχc,hχ⟩ :=
    differential_rows_original C.S ⟨C.m,C.positiveDim⟩ 1 ⟨q+1,Nat.succ_pos _⟩ N _
      (DiskMetric.family_on C hn hN) J
      ⟨singletonCoord 1,by change (1 : ℝ) ∈ 𝓘; norm_num⟩ hjb hj D
      (fun _ h ↦ ⟨h.2.1,mem_univ _⟩) hD hdD hsub f hfc hdf hfb (fun _ ↦ 1) ht hdv
  refine ⟨E,he,heO,hes,l,χ,hχb,hχd,hχc,fun y hy r hr' c ↦ ?_⟩
  have h := hχ y hy (singletonCoord r) hr' c
  change ‖fderiv ℝ (fun u ↦ extra C Z (u,r)) y c‖ ≤
    4 * C.m * Real.sqrt ((q+1 : ℕ) : ℝ) * 1 * ‖fderiv ℝ χ y c‖ at h
  rw [mul_one,Nat.cast_add,Nat.cast_one] at h
  exact h

#print axioms extra_selection

end DefinableGradient.Return.DiskWork
