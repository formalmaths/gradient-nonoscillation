module

public import DefinableGradient.ReturnExclusionRootMiddle
public import DefinableGradient.ReturnExclusionRootWorkCovered
public import DefinableGradient.ReturnExclusionRootBad

/-! # The common middle band on the sixth open base -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

open Return WidthVisits

variable (D : CapData) {a : Point D.C.m → ℝ} {U : Set (Point D.C.m)}
    (ha : a ∈ D.C.accessed) (hU : U ∈ D.C.baseFamily) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 3 a U)
    (A : Anchored) (hA : A.toDisk = unitDisk (workWidth D.C ha hU ho hc))
local notation "D₀" => unitVisits A hA
local notation "𝔸" => Icc (1 / 2 : ℝ) 1
local notation "𝔸₀" => Ioo (1 / 2 : ℝ) 1
local notation "𝕍" => Icc (3 / 5 : ℝ) (9 / 10)
local notation "u₀" => Lift.Annulus.quotient a
local notation "ζ₀" => (Cap.pair ∘ Anchored.ζ (DiskVisits.toAnchored D₀))
variable {W₄ W₅ Y : Set (Point D.C.m)} {P O : Set (Point (D.C.m + 1))}
    {k : Point D.C.m × ℝ → ℝ} {E₁ E₂ : Point D.C.m → ℝ}
    {n N : ℕ+} {j : ℕ} {κ γ b : ℝ}
    {q : AtlasInput D → ℝ} {ν : Point D.C.k × ℝ}
    {F : Fin j → Point (D.C.m + 1) × ℝ → ℝ}
    {L : Point (D.C.m + 1) → Mat (D.C.m + 1)}

set_option maxHeartbeats 1080000 in
-- The three applications identify the full unit disk chart with the restricted width.
/-- Proposition 6.8 (prop:return, eq:return-interior through eq:return-middle).
Use the chosen cap's bands and the common radial count in Lemma 6.3.
Apply the work estimate to the good energy, taking the open member W₆
in W₅ ∩ Y. Keep the graph of the discarded radii on this same member
for the application of Lemma 6.7. -/
theorem central_middle (h₅ : W₅ ∈ (D₀).family) (hs₅ : W₅ ⊆ W₄)
    (hν : ν ∈ D.parameters) (hγ : 0 < γ) (hj : j ≤ n.val)
    (hr : (128 * (n.val : ℝ) + N.val) * ν.2 / γ < 1 / 25)
    (hP : P ∈ D.C.polarFamily) (hop : IsOpen P)
    (hatt : ∀ x ∈ W₅, ∀ r ∈ 𝔸, ζ₀ (x, r) ∈ P ∧
      Icc (E₁ x) (E₂ x) ⊆ D.energies (D.capAt ν) (ζ₀ (x, r)) ∧
      D.energies (D.capAt ν) (ζ₀ (x, r)) ⊆ diskRange D.C.toNormal (D₀).θ x)
    (hm : MapsTo ζ₀ (W₅ ×ˢ 𝔸) P) (hd : Cap.DefGraph D.C.S (W₅ ×ˢ 𝔸) ζ₀)
    (hc' : ∀ x ∈ W₅, ContDiffOn ℝ 2 (fun r ↦ ζ₀ (x, r)) 𝔸₀)
    (hπ : ∀ x ∈ W₅, (x, a x, gradient a x) ∈ rootParameters D.C)
    (hroot : ∀ x ∈ W₅, ∀ r ∈ 𝔸, r ∈ uniqueRadii D.C (x, a x, gradient a x) ∧
      ζ₀ (x, r) = rootPoint D.C (x, a x, gradient a x) r)
    (hF : ∀ i, ContDiffOn ℝ 2 (F i) (P ×ˢ Ioo 0 ν.2) ∧
      Cap.DefGraph D.C.S (P ×ˢ Ioo 0 ν.2) (singletonCoord ∘ F i))
    (hband : ∀ y ∈ P, (⋃ i, (fun s ↦ F i (y, s)) '' Ioo 0 ν.2) ⊆ D.energies (D.capAt ν) y ∧
      (D.energies (D.capAt ν) y \ ⋃ i, (fun s ↦ F i (y, s)) '' Ioo 0 ν.2).encard ≤ n.val)
    (hi : ∀ i, ∀ y ∈ P, ∀ s ∈ Ioo 0 ν.2,
      0 < deriv (fun t ↦ F i (y, t)) s ∧ q (ν, y, F i (y, s)) = s)
    (hN : ∀ ν ∈ D.parameters, ∀ π ∈ rootParameters D.C, ∀ E s : ℝ,
      (iso {R ∈ radialDomain D q ν π E | q (ν, rootPoint D.C π R, E) = s}).encard ≤ N.val)
    (hk : Cap.DefGraph D.C.S (W₄ ×ˢ univ) (singletonCoord ∘ k))
    (hn : ∀ x ∈ W₄, ∀ t, 0 ≤ k (x, t)) (hint : ∀ x ∈ W₄, Integrable (fun t ↦ k (x, t)))
    (hd₁ : D.C.S.DefScalar W₄ E₁) (hd₂ : D.C.S.DefScalar W₄ E₂)
    (hgap : ∀ x ∈ W₄, E₁ x < E₂ x ∧ 1 / 256 ≤ ∫ r in E₁ x..E₂ x, k (x, r))
    (hY : Y ∈ (D₀).family) (hs : O ⊆ P)
    (hrows : ∀ x ∈ Y, ∀ r ∈ 𝔸, ∀ y ∈ O ∩ u₀ ⁻¹' 𝕍, ∀ i, ∀ s ∈ Ioo 0 ν.2,
      y = Cap.pair ((D₀).ζ (x, r)) →
      1 ≤ γ * k (x, F i (y, s)) * deriv (fun t ↦ F i (y, t)) s →
      |fderiv ℝ (fun v ↦ F i (v, s)) y (deriv (fun t ↦ Cap.pair ((D₀).ζ (x, t))) r)| ≤
        γ * deriv (fun t ↦ F i (y, t)) s →
      (∀ l, |workRow D.L.a D.L.gbar L (F i) l y s| ≤ 3 * κ * γ) ∧ 3 * κ * γ < b) :
    let ζ := fun x t ↦ Cap.pair ((D₀).ζ (x, t))
    let bad := fun x ↦ discardedRadii (radialInterior F (ζ x) ν.2 (E₁ x) (E₂ x))
      (placedLabel (fun z ↦ q (ν, z)) (ζ x)) (fun e ↦ k (x, e)) γ (E₁ x) (E₂ x)
    1 ≤ j ∧ j ≤ n.val ∧
    (∀ x ∈ W₅, volume (bad x) ≤ ENNReal.ofReal ((128 * (n.val : ℝ) + N.val) * ν.2 / γ) ∧
      ENNReal.ofReal ((128 * (n.val : ℝ) + N.val) * ν.2 / γ) < ENNReal.ofReal (1 / 25)) ∧
    ∃ W₆ ∈ (D₀).family, IsOpen W₆ ∧ W₆ ⊆ W₅ ∩ Y ∧
      DefProduct D.C.S {z | z.1 ∈ W₆ ∧ z.2 ∈ bad z.1} ∧
      ∀ x ∈ W₆, ∀ r ∈ 𝔸 \ bad x, ∀ y ∈ O ∩ u₀ ⁻¹' 𝕍, y = ζ x r →
        ∃ i, ∃ s ∈ Ioo 0 ν.2, E₁ x < F i (y, s) ∧ F i (y, s) < E₂ x ∧
          Finset.univ.sup' Finset.univ_nonempty
            (fun l ↦ |workRow D.L.a D.L.gbar L (F i) l y s|) < b := by
  intro ζ bad
  have hvol (x) (hx : x ∈ W₅) :
      1 ≤ j ∧ j ≤ n.val ∧
        volume (bad x) ≤ ENNReal.ofReal ((128 * (n.val : ℝ) + N.val) * ν.2 / γ) ∧
          ENNReal.ofReal ((128 * (n.val : ℝ) + N.val) * ν.2 / γ) < ENNReal.ofReal (1 / 25) := by
    have hx' := hs₅ hx
    exact discarded_bound D (Y := ζ₀) (π := (x, a x, gradient a x)) (q := q)
      (α := E₁ x) (β := E₂ x) (x := x) (F := F) (k := k)
      hν hγ (hgap x hx').1 hj hr hx hP hop hm hd (hc' x hx)
      (hπ x hx) (fun r h ↦ hroot x hx r (Ioo_subset_Icc_self h))
      (fun r h ↦ (hatt x hx r h).2.1) hF hband hi hN hs₅ hk
      (hn x hx') (hint x hx') (hgap x hx').2
  obtain ⟨x, hx⟩ := (D₀).toWidth.complete_family.member_nonempty h₅
  refine ⟨(hvol x hx).1, (hvol x hx).2.1, fun x hx ↦ (hvol x hx).2.2, ?_⟩
  obtain ⟨W₆, h₆, ho₆, hs₆, hm₆⟩ := middle (D₀).toWidth (Z₀ := ζ₀)
    (G := F) (a := D.L.a) (g := D.L.gbar) (L := L) (k := k) (ρ := ν.2)
    (B := O ∩ u₀ ⁻¹' 𝕍) (q := fun z ↦ q (ν, z)) (E₁ := E₁) (E₂ := E₂) h₅ hY
    (inter_subset_left.trans hs) hop (fun i ↦ (hF i).1) hi hc' hrows
  refine ⟨W₆, h₆, ho₆, hs₆, ?_, hm₆⟩
  have h₆₅ := hs₆.trans inter_subset_left
  have hp := (access D.C ha).1
  have hgraph : Test D.C.S (fun z ↦ z ∈ Cap.pair '' {p | p.1 ∈ W₅ ∧ p.2 ∈ bad p.1}) := by
    refine discarded_graph (S := fun z ↦ q (ν, z)) (F := F) hp (Nat.succ_pos _)
      hd hm hs₅ hd₁ hd₂ (fun i ↦ (hF i).2) (fun i y hy s hs ↦ (hi i y hy s hs).2)
      h₅.2.1 ?_ hk γ
    intro x hx
    have hmx : MapsTo (ζ x) 𝔸₀ P := fun _ h ↦ hm ⟨hx, Ioo_subset_Icc_self h⟩
    exact (interior_regular (S := fun z ↦ q (ν, z)) (α := E₁ x) (β := E₂ x)
      hop (hc' x hx) hmx (fun i ↦ (hF i).1) hi).1
  unfold DefProduct
  apply iff_test (hgraph.conj ((first D.C.m 1).mem (Nat.succ_pos _) hp h₆.2.1))
  intro z
  constructor
  · rintro ⟨⟨p, ⟨_, h⟩, rfl⟩, hz⟩
    rw [Cap.pair, fstCoord_concat] at hz
    exact ⟨p, ⟨hz, h⟩, rfl⟩
  · rintro ⟨p, ⟨hx, h⟩, rfl⟩
    refine ⟨⟨p, ⟨h₆₅ hx, h⟩, rfl⟩, ?_⟩
    erw [Cap.pair, fstCoord_concat]
    exact hx

#print axioms central_middle

end DefinableGradient.Polar.Exclusion
