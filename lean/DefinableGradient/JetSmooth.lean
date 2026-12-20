module

public import DefinableGradient.JetDomain

/-! # Regularity of the independent parameter equations -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ProfileJet
open Matrix OMinimal Formula Minimum WithLp

variable (C : Disk)

/-- Lemma 3.15 (lem:disk-jet), regularity on the full open domain,
before restricting to unique simple roots. -/
theorem regular :
    ContDiffOn ℝ 2 C.𝓡 C.𝓥 ∧ ContDiffOn ℝ 2 (placement C) C.𝓥 := by
  let X := Jet C.m C.k
  let y := fun x : X ↦ x.1
  let r := fun x : X ↦ x.2.1
  let p := fun x : X ↦ x.2.2.1
  let z := fun x : X ↦ x.2.2.2.1
  let u := fun x : X ↦ x.2.2.2.2
  have hy : ContDiffOn ℝ 2 y C.𝓥 := contDiffOn_fst
  have hr : ContDiffOn ℝ 2 r C.𝓥 := contDiffOn_snd.fst
  have hp : ContDiffOn ℝ 2 p C.𝓥 := contDiffOn_snd.snd.fst
  have hz : ContDiffOn ℝ 2 z C.𝓥 := contDiffOn_snd.snd.snd.fst
  have hu : ContDiffOn ℝ 2 u C.𝓥 := contDiffOn_snd.snd.snd.snd
  have hy' : MapsTo y C.𝓥 C.U := by rw [C.jetDomain]; exact fun _ hx ↦ hx.1
  have hu' : MapsTo u C.𝓥 C.U := by rw [C.jetDomain]; exact fun _ hx ↦ hx.2.2.2.2
  have hr' (x) (hx : x ∈ C.𝓥) : 0 < r x := by rw [C.jetDomain] at hx; exact hx.2.1
  obtain ⟨hP,hJ⟩ := Foot.graph_regular C
  have hP' := hP.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hw : ContDiffOn ℝ 2 C.𝓦 C.𝓥 :=
    ((hr.inv (fun _ hx ↦ (hr' _ hx).ne')).smul
      ((hP'.comp hu hu').sub (hP'.comp hy hy'))).congr (fun _ hx ↦ (equations C hx).1)
  have hm := (chartAction.contDiff.comp_contDiffOn (C.smoothM.comp hy hy')).clm_apply hw
  have ht : ContDiffOn ℝ 2 (fun t ↦ (jacobian C.P t)ᵀ) C.U :=
    FrameCalc.smooth_transpose (j := 2) hJ
  have hl := (chartAction.contDiff.comp_contDiffOn (ht.comp hy hy')).clm_apply hm
  have hg := (contDiffOn_const (c := (2 : ℝ)⁻¹)).mul
    (((contDiffOn_const (c := (1 : ℝ))).sub (hz.norm_sq (𝕜 := ℝ))).sub (hw.inner ℝ hm))
  have hn := (chartAction.contDiff.comp_contDiffOn (C.smoothN.comp hu hu')).clm_apply hz
  exact ⟨(hl.sub (hg.smul hp)).congr (fun _ hx ↦ (equations C hx).2),
    (hP'.comp hu hu').add (hr.smul hn)⟩

/-- Lemma 3.15 (lem:disk-jet), use the full open preimage for
differentiation of f, including points off the parameter set 𝓐. -/
theorem regular_profile :
    IsOpen (C.𝓥 ∩ placement C ⁻¹' C.Ω) ∧
    ContDiffOn ℝ 1 (profile C) (C.𝓥 ∩ placement C ⁻¹' C.Ω) := by
  have h := (regular C).2
  exact ⟨h.continuousOn.isOpen_inter_preimage (open_parameters C) C.flow.openDomain,
    C.flow.regular.comp ((h.of_le (by norm_num)).mono inter_subset_left) (fun _ hx ↦ hx.2)⟩

#print axioms regular
#print axioms regular_profile

end DefinableGradient.NormalChart.ProfileJet
