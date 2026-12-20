module

public import DefinableGradient.CapPairData
public import DefinableGradient.LevelChainLocal

/-! # Differentiating an equal-energy pair -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Control
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.Choice WithLp
variable (B : Sections)
local notation "μ" => B.C.m + 1
local notation "κ" => B.C.k.val
local notation "ℓ" => (Subtype.mk μ (Nat.succ_pos _) : ℕ+)
local notation "κ₂" => (Subtype.mk (κ + κ) (Nat.add_pos_left B.C.k.pos _) : ℕ+)

variable {y : Point (B.C.m + 1)} {φ : Point (B.C.m + 1) → Point (B.C.k.val + B.C.k.val)}

/-- Lemma 5.8 (lem:cap-controls, eq:cap-pair-identity). Differentiate a single branch.
The derivative of its squared norm kills the removed radial term. -/
theorem branch {u : Point μ → Point κ} (hu : DifferentiableAt ℝ u y)
    (hs : ∀ᶠ b in 𝓝 y, u b ∈ B.dirs b) (v : Point μ) :
    fderiv ℝ (fun b ↦ B.L.f (b,u b)) y v =
      ⟪B.L.q (y,u y),v⟫ + ⟪B.L.p (y,u y),fderiv ℝ u y v⟫ := by
  have hc : (fun b ↦ ‖u b‖^2) =ᶠ[𝓝 y] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hs] with b hb
    have h : ‖u b‖ = 1 := hb.2
    rw [h,one_pow]
  have hz : ⟪u y,fderiv ℝ u y v⟫ = 0 := by
    have he := (hu.hasFDerivAt.norm_sq.congr_of_eventuallyEq hc.symm).unique
      (hasFDerivAt_const (1 : ℝ) y)
    have hh := DFunLike.congr_fun he v
    rw [two_smul] at hh
    change ⟪u y,fderiv ℝ u y v⟫ + ⟪u y,fderiv ℝ u y v⟫ = 0 at hh
    linarith
  have h := hs.self_of_nhds
  have hf := ((Polar.Comparison.potential B.C B.L).1.contDiffAt
    ((Polar.Comparison.disk_open B.C).2.mem_nhds h.1)).differentiableAt one_ne_zero
  have he := hf.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk hu.hasFDerivAt)
  obtain ⟨hq,hp⟩ := B.L.gradients _ h
  rw [hq,hp,Polar.project,inner_sub_left,real_inner_smul_left]
  change _ = ⟪gradient (fun x ↦ B.L.f (x,u y)) y,v⟫ +
    (⟪gradient (fun z ↦ B.L.f (y,z)) (u y),fderiv ℝ u y v⟫ - _ * ⟪u y,fderiv ℝ u y v⟫)
  rw [hz,mul_zero,sub_zero,inner_gradient_left,inner_gradient_left,
    ← DiskMetric.direction hf]
  exact DFunLike.congr_fun he.fderiv v

/-- Lemma 5.8 (lem:cap-controls, eq:cap-pair-identity). Subtract the two derivatives
of the common level. The components of the pair derivative are read
in the same orthogonal coordinates. -/
theorem pair_identity (hd : DifferentiableAt ℝ φ y)
    (hh : ∀ᶠ b in 𝓝 y, pairs B b (φ b)) (v : Point μ) :
    let p := unpack κ κ (φ y)
    let d := unpack κ κ (fderiv ℝ φ y v)
    ⟪delta B y (φ y),v⟫ = ⟪B.L.p (y,p.2),d.2⟫ - ⟪B.L.p (y,p.1),d.1⟫ := by
  let u := fun b ↦ (unpack κ κ (φ b)).1
  let w := fun b ↦ (unpack κ κ (φ b)).2
  have he := (unpack κ κ).hasFDerivAt.comp y hd.hasFDerivAt
  have hu := branch B (u := u) he.fst.differentiableAt (hh.mono fun _ h ↦ h.1) v
  have hw := branch B (u := w) he.snd.differentiableAt (hh.mono fun _ h ↦ h.2.1) v
  have h : (fun b ↦ B.L.f (b,u b)) =ᶠ[𝓝 y] (fun b ↦ B.L.f (b,w b)) :=
    hh.mono fun _ h ↦ h.2.2
  have h₁ : fderiv ℝ u y v = (unpack κ κ (fderiv ℝ φ y v)).1 :=
    DFunLike.congr_fun he.fst.fderiv v
  have h₂ : fderiv ℝ w y v = (unpack κ κ (fderiv ℝ φ y v)).2 :=
    DFunLike.congr_fun he.snd.fderiv v
  rw [h.fderiv_eq,hw,h₁,h₂] at hu
  change ⟪B.L.q (y,u y) - B.L.q (y,w y),v⟫ =
    ⟪B.L.p (y,w y),_⟫ - ⟪B.L.p (y,u y),_⟫
  rw [inner_sub_left]
  linarith

/-- Lemma 5.8 (lem:cap-controls, eq:cap-pair-chain). Cauchy–Schwarz on the two terms. -/
theorem pair_chain (hd : DifferentiableAt ℝ φ y)
    (hh : ∀ᶠ b in 𝓝 y, pairs B b (φ b)) (v : Point μ) :
    |⟪delta B y (φ y),v⟫| ≤ mass B y (φ y) * ‖fderiv ℝ φ y v‖ := by
  let x := fderiv ℝ φ y v
  let z := (unpack κ κ x).1
  let w := (unpack κ κ x).2
  have e : ‖x‖^2 = ‖z‖^2 + ‖w‖^2 := by
    simpa only [z,w,cat_unpack] using Fourth.norm_cat z w
  have hz : ‖z‖ ≤ ‖x‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq e.symm)
  have hw : ‖w‖ ≤ ‖x‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq e.symm)
  rw [pair_identity B hd hh v,mass,add_mul,add_comm (_ * ‖x‖)]
  exact (abs_sub _ _).trans (add_le_add
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))))

#print axioms branch
#print axioms pair_identity
#print axioms pair_chain

end DefinableGradient.Bands.Control
