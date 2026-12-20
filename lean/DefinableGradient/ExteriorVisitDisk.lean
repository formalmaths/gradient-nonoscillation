module

public import DefinableGradient.ExteriorVisitFamily
public import DefinableGradient.FootOriginal

/-! # The actual anchored comparison disk for a cleared width -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.WidthVisits
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits

/-- Lemma 4.2 (lem:exterior-visits). Instantiate the disk data of 3.12
at the requested radius with the frozen metric and the actual jet. -/
def disk (D : Width) (K : ℝ) (hK : 2 ≤ K) : Disk :=
  let w := fun ν : Jet D.m D.k ↦ ν.2.1⁻¹ • (D.P ν.2.2.2.2 - D.P ν.1)
  let Γ := fun ν : Jet D.m D.k ↦ (2 : ℝ)⁻¹ *
    (1 - ‖ν.2.2.2.1‖ ^ 2 - ⟪w ν,toEuclideanLin (D.M (D.P ν.1)) (w ν)⟫)
  { toWidth := D
    K := K
    hK := le_trans (by norm_num) hK
    D := Metric.ball 0 (K + 1)
    disk := rfl
    e := WithLp.toLp 2 (fun i ↦ if i.val = 0 then 1 else 0)
    axis := fun _ ↦ rfl
    𝓜 := D.M ∘ D.P
    frozen := fun _ _ ↦ rfl
    G := fun y ↦ D.g y + vecMulVec (gradient D.a y).ofLp (gradient D.a y).ofLp
    metricG := fun _ _ ↦ rfl
    𝓥 := D.U ×ˢ Ioi 0 ×ˢ univ ×ˢ univ ×ˢ D.U
    jetDomain := rfl
    𝓦 := w
    Γ := Γ
    𝓡 := fun ν ↦ toEuclideanLin ((jacobian D.P ν.1)ᵀ * D.M (D.P ν.1)) (w ν) -
      Γ ν • ν.2.2.1
    jet := fun _ _ _ _ _ _ ↦ ⟨rfl,rfl,rfl⟩ }


/-- Lemma 4.2 (lem:exterior-visits). Convert the change-of-base
witnesses of 3.13 into the anchored disk of 3.14. -/
def anchorFrom (D : Disk) (H : ℝ) (W : Set (Point D.m)) (hW : W ∈ D.family ∧ IsOpen W)
    (b : Point D.m × Point D.k → Point D.m)
    (θ : Point D.m × Point D.k → Point D.m × Point D.k)
    (Λ : Point D.m × Point D.k → Point (dim D.m D.k))
    (hA : let ι := fun ν : Point D.m × Point D.k × Point D.m ↦
      (ν.1,D.a ν.1,gradient D.a ν.1,ν.2.1,ν.2.2)
    let A := W ×ˢ D.D
    (ContDiffOn ℝ 2 b A ∧ MapsTo b A D.U ∧ DefPairMap D.S A b) ∧
    (ContDiffOn ℝ 2 θ A ∧ MapsTo θ A D.T ∧
      DefPairMap D.S A (fun x ↦ concatenate (θ x).1 (θ x).2)) ∧
    (ContDiffOn ℝ 2 Λ A ∧ MapsTo Λ A D.V ∧ DefPairMap D.S A Λ) ∧
    (∀ y ∈ W, ∀ z ∈ D.D, {u ∈ D.U | ‖u-y‖ < D.a y ∧ D.𝓡 (ι (y,z,u)) = 0} = {b (y,z)}) ∧
    (∀ y ∈ W, ∀ z ∈ D.D, (D.Du (ι (y,z,b (y,z)))).det ≠ 0) ∧
    (∀ y ∈ W, ∀ z ∈ D.D, θ (y,z) = (b (y,z), D.a y • z) ∧ Λ (y,z) = D.Φ (θ (y,z))) ∧
    (InjOn θ A ∧ InjOn Λ A) ∧ (IsOpen (θ '' A) ∧ IsOpen (Λ '' A)) ∧
    (∃ i j, LeftInvOn i θ A ∧ LeftInvOn j Λ A ∧
      ContDiffOn ℝ 2 i (θ '' A) ∧ ContDiffOn ℝ 2 j (Λ '' A)) ∧
    (∀ y ∈ W, ‖D.G y‖ + ‖(D.G y)⁻¹‖ ≤ H) ∧
    (∀ y ∈ W, ∀ z ∈ D.D, b (y,z) = b (y,‖z‖ • D.e)) ∧
    (∀ y ∈ W, ∀ z ∈ D.D, (‖z‖ = 1 → b (y,z) = y) ∧
      SignType.sign (D.a y * ‖z‖ - D.a (b (y,z))) = SignType.sign (‖z‖ - 1)) ∧
    (∀ ε ∈ Ioo (0 : ℝ) 1, ∃ E ∈ D.family, E ⊆ W ∧ ∀ y ∈ E, ∀ z ∈ D.D,
      (D.a y)⁻¹ * (‖b (y,z) - y‖ + ‖fderiv ℝ (fun v ↦ b (y,v)) z‖) +
      ‖fderiv ℝ (fun u ↦ b (u,z)) y - 1‖ + |1 - D.a y * (D.a (b (y,z)))⁻¹| ≤ ε) ∧
    (∃ E ∈ D.family, ∀ u ∈ E, ∀ v, ‖v‖ ≤ D.K * D.a u → (u,v) ∈ θ '' A) ∧
    (∀ E ∈ D.family, ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ O ∈ D.family,
      ∀ y ∈ W, ∀ z ∈ D.D, ∀ u ∈ O, ∀ v, θ (y,z) = (u,v) →
        y ∈ E ∧ (D.a u)⁻¹ * ‖y-u‖ + ‖z - (D.a u)⁻¹ • v‖ ≤ ε)) : Anchored := by
  let ι := fun ν : Point D.m × Point D.k × Point D.m ↦
    (ν.1,D.a ν.1,gradient D.a ν.1,ν.2.1,ν.2.2)
  have hf := hA.1
  have hb := hA.2.2.2
  have hθ := hb.2.2.1
  have hi := hb.2.2.2
  have hinv := hi.2.2.1
  have hg := hi.2.2.2
  have hs := hW.1.1
  refine { toDisk := D
           W := W
           baseW := hW
           b := b
           foot := hf
           ξ := fun x ↦ ι (x.1,x.2,b x)
           θ := θ
           lift := ⟨?_,hA.2.1.2.1,fun y hy z hz ↦ ⟨rfl,(hθ _ hy _ hz).1⟩⟩
           branch := fun y hy z hz ↦ ⟨hb.2.1 _ hy _ hz,hb.1 _ hy _ hz⟩
           Λ := Λ
           physical := fun x hx ↦ (hθ _ hx.1 _ hx.2).2
           inj := hi.1
           images := hi.2.1
           invθ := hinv.choose
           invΛ := hinv.choose_spec.choose
           inverse := hinv.choose_spec.choose_spec
           bounded := ⟨H,?_⟩
           anchor := hg.2.2.1
           cover := hg.2.2.2.2.1
           transfer := ?_
           𝓞 := (W ×ˢ D.D) ∩ Λ ⁻¹' D.Ω
           admissible := rfl
           H := D.F ∘ Λ
           energy := fun _ _ ↦ rfl
           I := Ioo (-D.K-1) (D.K+1)
           interval := rfl
           ζ := fun p ↦ (b (p.1,p.2 • D.e),D.a p.1 * p.2)
           radial := ⟨?_,fun _ _ _ _ ↦ rfl⟩ }
  · intro x hx
    rw [D.jetDomain]
    exact ⟨hs hx.1,D.width.2.1 _ (hs hx.1),trivial,trivial,hf.2.1 hx⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact hg.1 _ hy
  · intro E he ε hε
    obtain ⟨O,hO,htr⟩ := hg.2.2.2.2.2 E he ε hε
    refine ⟨O,hO,?_⟩
    intro y hy z hz hmem
    simpa only [smul_smul] using
      htr y hy z hz _ hmem (D.a y • z) (hθ y hy z hz).1
  · rintro ⟨y,r⟩ ⟨hy,hr⟩
    have hr' : r • D.e ∈ D.D := by
      rw [D.disk,Metric.mem_ball,dist_zero_right,norm_smul,Foot.axis_norm,mul_one,
        Real.norm_eq_abs,abs_lt]
      exact ⟨by linarith [hr.1],hr.2⟩
    exact ⟨hf.2.1 ⟨hy,hr'⟩,trivial⟩


/-- Lemma 4.2 (lem:exterior-visits). Apply the original change-of-base theorem. -/
theorem anchored (D : Disk) : ∃ A : Anchored, A.toDisk = D := by
  let ι := fun ν : Point D.m × Point D.k × Point D.m ↦
    (ν.1,D.a ν.1,gradient D.a ν.1,ν.2.1,ν.2.2)
  obtain ⟨H,_,W,hW,ho,b,θ,Λ,hA⟩ := change_base_original D ι (fun _ _ _ _ _ ↦ rfl)
  exact ⟨anchorFrom D H W ⟨hW,ho⟩ b θ Λ hA,rfl⟩

#print axioms anchorFrom
#print axioms disk
#print axioms anchored

end DefinableGradient.Excursions.WidthVisits
