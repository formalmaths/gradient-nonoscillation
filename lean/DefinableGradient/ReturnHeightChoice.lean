module

public import DefinableGradient.ReturnHeightSetup
public import DefinableGradient.ReturnCentralClear

/-! # A definable selection of exceptional row data -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Height
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open WithLp NormalChart.Rows
variable {C : Width} {q : ℕ} {W : Set (Point C.m)} {b τ l ρ H : ℝ}
  {φ : (Point C.m × ℝ) × ℝ → Point q} {O : Set (Point C.m × ℝ)} {i : Fin q}
local notation "T₀" => (Central.tripleSplit C.m)
local notation "P₀" => failures C W b τ l ρ φ i
local notation "A₀" => retained C W b τ l ρ φ i
local notation "R₀" => regular C W τ l ρ φ i
local notation "D₀" => (Set.prod (Set.prod W radialRange) (Ioo (0 : ℝ) ρ))
local notation "F₀" => (fun z : (Point C.m × ℝ) × ℝ ↦ row C φ i
  (Prod.fst (Prod.fst z)) (Prod.snd (Prod.fst z)) (Prod.snd z))

/-- Lemma 6.6 (nri:height, eq:height-projection).
Choose u and θ together with the value of the indicated row on the
projection. Off it take the midpoint label, a fixed radius, and ψ = 0. -/
theorem choose_height (hW : W ∈ C.family)
    (hF : DefHeight C.S D₀ (singletonCoord ∘ F₀))
    (hX : C.S.DefSet ((T₀).symm '' (A₀ \ R₀))) (hP : C.S.DefSet P₀) :
    ∃ f : Point C.m → Point 3, C.S.DefMap W f ∧
      (∀ x ∈ P₀, ((x, f x 0), f x 1) ∈ A₀ \ R₀ ∧ f x 2 = row C φ i x (f x 0) (f x 1)) ∧
      ∀ x ∈ W, x ∉ P₀ → f x = toLp 2 ![3/5, ρ/2, 0] := by
  let a : Point 3 := toLp 2 ![3/5, ρ/2, 0]
  let Q := fun x ↦ {v : Point 3 | (x ∈ P₀ ∧ ((x, v 0), v 1) ∈ A₀ \ R₀ ∧
    v 2 = row C φ i x (v 0) (v 1)) ∨ (x ∉ P₀ ∧ v = a)}
  have hm := C.positiveDim
  have hn : 0 < C.m + 3 := Nat.succ_pos _
  have hgraph : C.S.DefScalar ((T₀).symm '' D₀) (F₀ ∘ T₀) := Central.height_iff.mp hF
  have hq : Cover.Fibers C.S Q := by
    let p := first C.m 3
    let v := second C.m 3
    have h := p.mem hn hm hP
    have hu := (p.cat (v 0).single).cat (v 1).single
    have ha : Tuple (fun _ : Point (C.m+3) ↦ a) := fun j ↦ Formula.const (a j)
    apply iff_test ((h.conj ((hu.mem hn (Nat.succ_pos _) hX).conj
      (scalar hgraph hn (Nat.succ_pos _) hu (v 2)))).disj (h.neg.conj (v.eq ha C.S)))
    intro z
    let t := ((fstCoord C.m 3 z, last C.m 3 z 0), last C.m 3 z 1)
    change (_ ∧ (T₀).symm t ∈ (T₀).symm '' (A₀ \ R₀) ∧ (T₀).symm t ∈ (T₀).symm '' D₀ ∧
      last C.m 3 z 2 = F₀ (T₀ ((T₀).symm t))) ∨ _ ↔ _
    rw [(T₀).symm.injective.mem_set_image, (T₀).symm.injective.mem_set_image,
      ContinuousLinearEquiv.apply_symm_apply]
    exact or_congr (and_congr_right fun _ ↦ and_congr_right fun h ↦
      and_iff_right ⟨⟨h.1.1, h.1.2.1⟩, h.1.2.2.1⟩) Iff.rfl
  have hnQ (x) (_ : x ∈ W) : (Q x).Nonempty := by
    by_cases h : x ∈ P₀
    · obtain ⟨v, _, s, _, hv, hr⟩ := h.2
      exact ⟨toLp 2 ![v, s, row C φ i x v s], Or.inl ⟨h, ⟨hv, hr⟩, rfl⟩⟩
    · exact ⟨a, Or.inr ⟨h, rfl⟩⟩
  obtain ⟨f, hd, hf⟩ := hq.choice hm (by decide) hW.2.1 hnQ
  exact ⟨f, hd, fun x hx ↦ ((hf x hx.1).resolve_right (fun h ↦ h.1 hx)).2,
    fun x hx hp ↦ ((hf x hx).resolve_left (fun h ↦ hp h.1)).2⟩

#print axioms choose_height

end DefinableGradient.Return.Height
