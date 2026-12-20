module

public import DefinableGradient.ReturnExclusionRow
public import DefinableGradient.ReturnExclusionSmoothDomain
public import DefinableGradient.ReturnExclusionRadialLabel
public import DefinableGradient.WorkOrderPolynomial

/-! # Definability of the raised gradient and its polar transform -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

open FrameCalc
variable (D : CapData) {S : AtlasInput D → ℝ}
local notation "ℓ" => (D.C.m + 1)
local notation "κ" => D.C.k.val
local notation "δ" => (κ + 1 + (ℓ + 1))
local notation "A₀" => Set.ofPred (fun z : AtlasInput D ↦ Prod.snd z ∈ smoothSlice D S (Prod.fst z))
local notation "Q₀" => (Atlas.input D '' A₀)
local notation "g₀" => (fun z : AtlasInput D ↦
  gradient (fun y ↦ S (Prod.fst z, y, Prod.snd (Prod.snd z))) (Prod.fst (Prod.snd z)))
local notation "R₀" => (fun z : AtlasInput D ↦
  toEuclideanLin (D.L.gbar (Prod.fst (Prod.snd z)))⁻¹ (g₀ z))
variable {n : ℕ} {w : Point n → Point κ} {b h v E s a u : Point n → ℝ}
    {x : Point n → Point D.C.m} {y z : Point n → Point ℓ}

/-- Proposition 6.8 (prop:return, eq:return-row-graph). Compose the
definable metric inverse with the base projection on the smooth slices
and apply it to the gradient vector in their joint graph. -/
theorem raised_def (hd : D.C.S.DefSet Q₀)
    (hg : D.C.S.DefSet ((fun z ↦ concatenate (Atlas.input D z) (g₀ z)) '' A₀)) :
    D.C.S.DefMap Q₀ (R₀ ∘ Atlas.read D) := by
  let y := fun z ↦ (Atlas.read D z).2.1
  have hn : 0 < δ := Nat.add_pos_left (Nat.succ_pos _) _
  have hy : D.C.S.DefMap Q₀ y := by
    have hyt : Tuple y := fun i ↦ second (κ+1) (ℓ+1) (i.castAdd 1)
    apply map_of_test
    exact ((first δ ℓ).mem (Nat.add_pos_left hn _) hn hd).conj
      ((second δ ℓ).eq (hyt.lift ℓ) D.C.S)
  have hm : MapsTo y Q₀ D.C.polarDomain := by
    rintro _ ⟨z, hz, rfl⟩
    rw [show y (Atlas.input D z) = z.2.1 by simp [y, Atlas.read_input]]
    have h : z ∈ D.attained := (smoothDomain_data _ _).1 hz
    exact h.2.1
  have hG : MDef D.C.S D.C.polarDomain D.L.gbar := Comparison.metric_def D.C D.L
  have hi := hG.inv (Nat.succ_pos _) (Nat.succ_pos _)
    (fun t ht ↦ ((Comparison.metric_bounds D.C D.L).1 t ht).2.det_pos.ne')
  have hi' : MDef D.C.S Q₀ (fun x ↦ (D.L.gbar (y x))⁻¹) :=
    RankAux.compose_def (Nat.succ_pos _) hy hi hm
  have hg' : D.C.S.DefMap Q₀ (g₀ ∘ Atlas.read D) := by
    unfold DefMap
    rw [image_image]
    simp only [Function.comp_apply, Atlas.read_input]
    exact hg
  exact Levels.WorkOrder.action_def hn (Nat.succ_pos _) (Nat.succ_pos _) hi' hg'

#print axioms raised_def

/-- Proposition 6.8 (prop:return, eq:return-row-graph).
The two blocks of the transformed vector are polynomial in y and z. -/
theorem projection_tuple {m : ℕ} {y z : Point n → Point (m + 1)}
    (hy : Tuple y) (hz : Tuple z) :
    Tuple (fun t ↦ toEuclideanLin (rowProject (y t)) (z t)) := by
  rw [show (fun t ↦ toEuclideanLin (rowProject (y t)) (z t)) = _ from
    funext (fun t ↦ rowProject_apply (y t) (z t))]
  have h₁ : Tuple (fun t ↦ Lift.last (y t) • Lift.base (z t)) :=
    fun i ↦ (hy (Fin.last _)).mul (hz (i.castAdd 1))
  have h₂ : Tuple (fun t ↦ Lift.last (z t) • Lift.base (y t)) :=
    fun i ↦ (hz (Fin.last _)).mul (hy (i.castAdd 1))
  exact (h₁.sub h₂).cat (hz (Fin.last _)).single

#print projection_tuple
#print axioms projection_tuple

end DefinableGradient.Polar.Exclusion
