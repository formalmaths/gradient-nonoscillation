module

public import DefinableGradient.ReturnCentralClear

/-! # A small lifted gradient at an intermediate energy -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open Central

/-- Lemma 6.4 (nri:central, eq:central-final).
A small lifted gradient at an intermediate energy. -/
theorem central_original : CentralStatement := by
  intro C hK E hE ho hw l p ψ j hψ hbψ hdψ hj hbj hdj U D hsub hD hdD
    e σ he hde hσ hdσ hbσ q A μ hdq hdA hdμ hlabel γ hγ ρ κ K hρ hκ hK'
    O hOU hO hdO B hB L F T hF hdF hp W P H hh B' hε
  let τ := (16 * K)⁻¹
  have ht : τ ∈ Ioo (0 : ℝ) 1 := by
    have hh : 1 < 16 * K := by linarith
    exact ⟨inv_pos.mpr (zero_lt_one.trans hh), inv_lt_one_of_one_lt₀ hh⟩
  let S := (fun y ↦ ‖(C.G y)⁻¹‖) '' C.W
  let α := 1 + sSup S
  have hg₀ (y) (hy : y ∈ C.W) : ‖(C.G y)⁻¹‖ ≤ sSup S := by
    refine le_csSup ?_ (mem_image_of_mem _ hy)
    obtain ⟨M, hM⟩ := C.bounded
    refine ⟨M, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (le_add_of_nonneg_left (norm_nonneg (C.G u))).trans (hM (mem_image_of_mem _ hu))
  have hg (y) (hy : y ∈ C.W) : ‖(C.G y)⁻¹‖ ≤ α :=
    (hg₀ _ hy).trans (le_add_of_nonneg_left zero_le_one)
  have hα : 0 < α := by
    obtain ⟨y, hy⟩ := (clearance_original C.toWidth).1.member_nonempty C.baseW.1
    exact add_pos_of_pos_of_nonneg zero_lt_one ((norm_nonneg _).trans (hg₀ y hy))
  let ν := (2 * α)⁻¹ * τ * γ
  have hν : 0 < ν := mul_pos (mul_pos (by positivity) ht.1) hγ.1
  obtain ⟨hP, hH, hpos⟩ := height_regular C ho hw hO hF hp hh
  have hdH := height_graph C hE.2.1 hw hdF hh
  obtain ⟨ha, χ, hχ, hdχ, hχT, hr⟩ := central_root hP hD hdD hsub he hde hH hdH hpos
  obtain ⟨V, hV, hVE, hclear, hscale⟩ := central_clear C hK hE ho hw (p := l)
    hψ hbψ hdψ hσ hdσ hbσ hdμ hγ hν ht.1 hdH hdχ inter_subset_left
    hP hD hsub he hH ha hχ hχT hr hpos (fun y v h ↦ (hlabel y v h).2.2.2)
  obtain ⟨⟨V₁, h₁, packet⟩, ⟨V₂, h₂, pay⟩, V₃, h₃, aux⟩ := hε τ ht
  have ht' := (clearance_original C.toWidth).1
  refine ⟨V ∩ (V₁ ∩ (V₂ ∩ V₃)), ht'.inter_mem hV
    (ht'.inter_mem h₁ (ht'.inter_mem h₂ h₃)), inter_subset_left.trans hVE, ?_⟩
  intro y R hyR v hv s hs hy hdv heq hsmall
  have hI : R ∈ C.I := by
    rw [C.interval, hK]
    exact ⟨by linarith [hyR.1.2.1], by linarith [hyR.1.2.2]⟩
  have hyP : (y, R) ∈ P := ⟨⟨hyR.1.1, hI⟩, hB hyR.2⟩
  have hz : ((y, R), v) ∈ rootDomain P D ρ H e := ⟨hyP, hdv, s, hs, heq⟩
  have hs' : s = χ ((y, R), v) := (hr _ hz s hs).mp heq
  subst s
  obtain ⟨hm, hreserve, hdisk, _⟩ := hlabel y v hdv
  have hscaled := hscale y hy.1 R v ⟨hz, hsmall⟩
  have hbase := (root_partials hP hD hsub he hH ha hχ hχT hr hz).2.2
  exact pointwise (dζ := fderiv ℝ C.ζ (y, R)) (dσ := fderiv ℝ (fun x ↦ σ (x, v)) y)
    (dψ := fderiv ℝ ψ y) (dj := fderiv ℝ j y)
    (C.width.2.1 y (hE.1 (hVE hy.1))) hm hγ hκ hK' rfl hα (hg y (hw (hVE hy.1))) rfl
    (hpos _ hyP _ hs) hreserve hdisk hbase hsmall hscaled (hclear y hy.1)
    (packet y ⟨hVE hy.1, hy.2.1⟩) (pay y R ⟨hyR, hy.2.2.1, hI⟩)
    (aux y R ⟨hyR, hy.2.2.2, hI⟩ _ hs)

#print CentralStatement
#check @central_original
#print axioms central_original

end DefinableGradient.Return
