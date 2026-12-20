module

public import DefinableGradient.CapTraceDef
public import DefinableGradient.WorkPrimitiveRows

/-! # Endpoint traces in the complete polar family -/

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

/-- Lemma 5.4(vii) (lem:cap-atlas, eq:cap-selected-limit).
Use 5.3 with the supplied G at either endpoint. The small discarded
subset cannot belong to the restricted complete polar family. -/
theorem traces {q d p} (ht : Transform D q d p) (hν : ν ∈ D.parameters)
    (hV : V ∈ D.C.polarFamily) (ho : IsOpen V)
    (he : ContDiffOn ℝ 2 e (V ×ˢ Ioo 0 ν.2))
    (hg : Cap.DefGraph D.C.S (V ×ˢ Ioo 0 ν.2) (singletonCoord ∘ e))
    (hf : ContDiffOn ℝ 2 (fun z ↦ selector D (ν, z.1, e z)) (V ×ˢ Ioo 0 ν.2))
    (hm : ∀ z ∈ V ×ˢ Ioo 0 ν.2, (ν, z.1, e z) ∈ D.attained) :
    Traces D p (selector D) ν V e := by
  intro w hw G hG
  let n : ℕ := N₀
  let X := V ×ˢ Ioo 0 ν.2
  have hT := WorkPrimitive.restricted (polar_tests_original D.C).1 hV ho
  have eq := packet_eq D ht hm hG
  have hc : ContDiffOn ℝ 2 G X := (packet_smooth D hm he hf).congr eq
  have hb : Bornology.IsBounded (G '' X) := eq.image_eq.symm ▸ packet_bound D hm
  have hd : Cap.DefGraph D.C.S X G := by
    have h : EqOn (fun z ↦ concatenate (Cap.pair z) (G z))
        (fun z ↦ concatenate (Cap.pair z) (packet D ν e z)) X :=
      fun _ hz ↦ congrArg (concatenate _) (eq hz)
    unfold Cap.DefGraph
    rw [h.image_eq]
    exact packet_def D hν (cylinder_def D hT.base _) hm hg
  have hn : 0 < n := Nat.add_pos_left one_pos _
  obtain ⟨O,hO,hopen,hdef,A,ha,hA,hsmall,hl⟩ := Cap.cap_extension_original
    D.C.S M₀ ⟨n,hn⟩ V ho hT.base ν.2 hν.2.1 w
    (by simpa only [mem_insert_iff,mem_singleton_iff] using hw)
    G (hc.of_le (by norm_num)) hb hd
  have hh := (hT.choice O hO hdef).resolve_right (fun h ↦ hsmall.ne (hT.full _ h))
  exact ⟨O,hh.1,hopen,hO,A,ha,hA,hl⟩

#print axioms traces

end DefinableGradient.Bands.Atlas
