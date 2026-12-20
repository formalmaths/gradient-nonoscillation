module

public import DefinableGradient.CapLabelBand
public import DefinableGradient.Recover
public import DefinableGradient.LiftPayData
public import DefinableGradient.WorkOrderPolynomial
public import DefinableGradient.CapEndOriginal

/-! # Bounded observations for the endpoint lemma -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Atlas
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar ExteriorOrder Levels Levels.Choice WithLp
variable (D : CapData) {ν : Point D.C.k × ℝ}

local notation "κ" => D.C.k.val
local notation "μ" => (D.C.m + 1)
local notation "ρ" => (κ + 1 + (μ + 1))
local notation "δ" => (κ + (μ + κ))

local notation "P₀" => (Subtype.mk (κ + 1) (Nat.succ_pos _) : ℕ+)
local notation "M₀" => (Subtype.mk (μ) (Nat.succ_pos _) : ℕ+)
local notation "B₀" => (Point (κ + 1) × Point μ)
local notation "X₀" => (Point (κ + 1) × Point μ × ℝ)

open Levels.BandCells
variable {W : Set (Point (D.C.k.val + 1) × Point (D.C.m + 1))}
  {t : Point (D.C.k.val + 1)}
  {F : Set (Set (Point (D.C.k.val + 1) × Point (D.C.m + 1)))} {A : Lists D}

open Levels.EnergyBands

variable {y : Point (D.C.m + 1)} {E : ℝ}

variable {u v : Point (D.C.k.val + 1 + (D.C.m + 1 + 1)) → ℝ}
variable {s : ℝ} {V : Set (Point (D.C.m + 1))}
    {e : Point (D.C.m + 1) × ℝ → ℝ} {θ : Point (D.C.m + 1) × ℝ → Point D.C.k}

local notation "N₀" => (1 + δ)
variable {H : Set (Point (D.C.m + 1) × ℝ)}

/-- Lemma 5.4(vii) (lem:cap-atlas, eq:cap-transform). The vector
before compactification evaluated at the selected energy. -/
def vector (ν : Point D.C.k × ℝ) (e : Point μ × ℝ → ℝ) (z : Point μ × ℝ) :=
  let x := selector D (ν, z.1, e z)
  concatenate (toEuclideanLin (D.L.gbar z.1)⁻¹ x.2.1) (D.L.a z.1 • x.2.2)

/-- Lemma 5.4(vii) (lem:cap-atlas, eq:cap-extension-data). The
ordered observations, including the untransformed energy and angle. -/
def packet (ν : Point D.C.k × ℝ) (e : Point μ × ℝ → ℝ) (z : Point μ × ℝ) :=
  concatenate (singletonCoord (e z))
    (concatenate (selector D (ν, z.1, e z)).1 (compactify (vector D ν e z)))

/-- Lemma 5.4(vii) (lem:cap-atlas). The arbitrary representative of
the extension data agrees with the explicit C² expression on H. -/
theorem packet_eq {q d p} (ht : Transform D q d p)
    (hm : ∀ z ∈ H, (ν, z.1, e z) ∈ D.attained)
    {G : Point μ × ℝ → Point N₀}
    (hg : ∀ z ∈ H, G z = concatenate (singletonCoord (e z)) (p z.1 (selector D (ν, z.1, e z)))) :
    EqOn G (packet D ν e) H := by
  intro z hz
  obtain ⟨_,_,hd,hp⟩ := ht z.1 (hm _ hz).2.1 (selector D (ν, z.1, e z))
  rw [hg z hz,hp,hd]
  rfl

/-- Lemma 5.4(vii) (lem:cap-atlas, eq:cap-compactify). Bounded
energy, unit angle, and the strict unit ball bound for the last block. -/
theorem packet_bound (hm : ∀ z ∈ H, (ν, z.1, e z) ∈ D.attained) :
    Bornology.IsBounded (packet D ν e '' H) := by
  obtain ⟨M,hM⟩ := (Comparison.potential D.C D.L).2.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (M^2 + (1^2 + 1^2)),?_⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,hx,hf⟩ := (hm z hz).2.2
  have hb : ‖e z‖ ≤ M := hM _ ⟨(z.1, x),hx.2.1,hf⟩
  have hu : ‖(selector D (ν, z.1, e z)).1‖ = 1 := (in_cap D (hm z hz)).1
  rw [Real.le_sqrt (norm_nonneg _) (by positivity),packet,Fourth.norm_cat,Fourth.norm_cat,hu]
  have he : ‖singletonCoord (e z)‖ = ‖e z‖ := Barrier.scalarIsometry.norm_map _
  rw [he]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hb _)
    (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (compact_lt _).le _))

#print axioms vector
#print axioms packet
#print axioms packet_eq
#print axioms packet_bound

end DefinableGradient.Bands.Atlas
