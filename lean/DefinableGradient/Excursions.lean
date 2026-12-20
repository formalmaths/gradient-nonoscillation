module

public import DefinableGradient.NormalChart

/-! # Exterior filters and polar tests in Section 4 -/

@[expose] public section
noncomputable section
open Set
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.Excursions
open NormalChart Time Blocks

/-- Setting 4.1 (set:exterior). The independent data and hypotheses, with
the index j positive and determined by j+1=k. -/
structure Data extends Normal where
  atLeastTwo : 2 ≤ k.val
  j : ℕ+
  prev : j.val + 1 = k.val
  leDim : j ≤ dim m k
  rank : RankBound S (dim m k) j J x leDim time.nonempty time.isOpen time.ordConnected
  A : Set (Point (dim m k))
  definable : S.DefSet A
  alternation : UnboundedAlternation J 𝓓 x A
  maximal : ∀ G : Set (Set ℝ), 𝓓 ⊆ G → IsTimeFilter J G → UnboundedAlternation J G x A → G = 𝓓
  nonzero : 𝓙 ∩ n ⁻¹' {0} ∉ 𝓓
  directionFailure : NoLimitingDirection 𝓓 𝓙 n
  originAvoidance : 0 < m → 0 ∉ U
  limit : HasLimit 𝓓 𝓙 (P ∘ B) 0
  smoothH : ContDiffOn ℝ 4 h U
  smoothN : ContDiffOn ℝ 3 N U
  smoothM : ContDiffOn ℝ 3 (M ∘ P) U
  δ : Point m → ℝ
  distance : ∀ b ∈ U, δ b ∈ Ioc (0 : ℝ) 1 ∧
    δ b = sInf (insert 1 ((fun y ↦ ‖b - y‖) '' Uᶜ))
  H : ℝ
  η : ℝ
  bounds : 1 ≤ H ∧ η ∈ Ioo (0 : ℝ) 1
  collar : ∀ b ∈ U, ∀ v : Point k, ‖v‖ < η * δ b → (b, v) ∈ T
  chartBound : ∀ b ∈ U,
    ‖g b‖ + ‖(g b)⁻¹‖ + ‖N b‖ + ‖fderiv ℝ P b‖ +
      δ b * (‖iteratedFDeriv ℝ 2 P b‖ + ‖fderiv ℝ N b‖) ≤ H
  metricBound : ∀ b ∈ U \ {0}, ‖fderiv ℝ (M ∘ P) b‖ ≤ H * ‖b‖ ^ ((β : ℝ) - 1)

namespace Data
variable (C : Data)

/-- Setting 4.1, the times with positive radial coordinate. -/
def positiveTimes := C.𝓙 ∩ C.ρ ⁻¹' Ioi 0

/-- Setting 4.1, base and positive radial coordinate in that order. -/
def polarDomain : Set (Point (C.m + 1)) :=
  {q | OMinimal.fstCoord C.m 1 q ∈ C.U ∧ 0 < q (Fin.last C.m)}

/-- Setting 4.1, the radial point on positive times. -/
def Q (t : ℝ) : Point (C.m + 1) := concatenate (C.B t) (singletonCoord (C.ρ t))

/-- Setting 4.1, the physical energy along the trajectory. -/
def energy : ℝ → ℝ := C.F ∘ C.x

/-- Setting 4.1, the positive definable widths on the base. -/
def widths : Set (Point C.m → ℝ) :=
  {a | (∀ y ∈ C.U, 0 < a y) ∧ C.S.DefScalar C.U a}

/-- Setting 4.1, the subfamily of accessed widths. -/
def accessed : Set (Point C.m → ℝ) :=
  {a ∈ C.widths | Access C.J C.𝓓 C.𝓙 C.B C.ρ a}

/-- Setting 4.1, the radial cuts on the times of the normal chart. -/
def cut (a : Point C.m → ℝ) (c : ℝ) := {t ∈ C.𝓙 | c * a (C.B t) ≤ C.ρ t}

/-- Setting 4.1, equation exterior-filter. The zero function uses the
constant zero extension away from the base. -/
def exterior : Set (Set ℝ) :=
  {D | D ⊆ C.J ∧ ∃ a ∈ insert 0 C.accessed, ∃ G ∈ C.𝓓, G ∩ C.cut a 1 ⊆ D}

/-- Setting 4.1, the family on the base. -/
def baseFamily : Set (Set (Point C.m)) :=
  {E | E ⊆ C.U ∧ C.S.DefSet E ∧ C.𝓙 ∩ C.B ⁻¹' E ∈ C.𝓓}

/-- Setting 4.1, the family on the polar domain. -/
def polarFamily : Set (Set (Point (C.m + 1))) :=
  {E | E ⊆ C.polarDomain ∧ C.S.DefSet E ∧ C.positiveTimes ∩ C.Q ⁻¹' E ∈ C.exterior}

end Data

#print axioms Data
#print axioms Data.positiveTimes
#print axioms Data.polarDomain
#print axioms Data.Q
#print axioms Data.energy
#print axioms Data.widths
#print axioms Data.accessed
#print axioms Data.cut
#print axioms Data.exterior
#print axioms Data.baseFamily
#print axioms Data.polarFamily

/-- Lemma 4.2 (lem:exterior-visits), the two excursion assertions.
The interval maximum bound is tested at every time. The strict minimum
is encoded by its attainment and lower bound. -/
def VisitsStatement : Prop :=
  ∀ (C : Data), ∀ a ∈ C.accessed, ∀ u : ℝ → Point C.k,
    (∀ t ∈ C.𝓙, u t = (a (C.B t))⁻¹ • C.n t) →
    (∀ c : ℝ, 0 < c → Recurrent C.J C.𝓓 {t ∈ C.𝓙 | c < ‖u t‖}) ∧
    (∀ O ∈ C.baseFamily, ∀ f : Point C.m → ℝ, C.S.DefScalar O f → ∃ D ∈ C.𝓓,
      D ⊆ C.𝓙 ∩ C.B ⁻¹' O ∧ ∀ s ∈ D, ∀ t ∈ D, s < t → Icc s t ⊆ D →
        ‖u s‖ = 1 → ‖u t‖ = 1 → (∀ v ∈ Icc s t, ‖u v‖ ≤ 1) →
        C.energy s ≤ f (C.B s) → f (C.B t) ≤ C.energy t →
        ∃ r : ℝ, IsLeast ((fun v ↦ ‖u v‖) '' Icc s t) r ∧ 1 / 2 < r)

/-- Lemma 4.3 (lem:exterior), filter properties and radial comparisons. -/
def ExteriorStatement : Prop :=
  ∀ C : Data,
    (IsTimeFilter C.J C.exterior ∧ C.𝓓 ⊆ C.exterior ∧ C.positiveTimes ∈ C.exterior ∧
      (C.accessed = ∅ → C.exterior = C.𝓓)) ∧
    (∀ a ∈ C.widths, (∀ c : ℝ, 0 < c → C.cut a c ∈ C.exterior) ∨
      (∀ c : ℝ, 0 < c → C.J \ C.cut a c ∈ C.exterior)) ∧
    (∀ a ∈ C.accessed, ∀ c : ℝ, 0 < c → (fun b ↦ c * a b) ∈ C.accessed) ∧
    (∀ D ∈ C.exterior, ∀ c : ℝ, 0 < c → C.accessed ≠ ∅ →
      ∃ a ∈ C.accessed, ∃ G ∈ C.𝓓, G ∩ C.cut a c ⊆ D ∧
        Recurrent C.J C.𝓓 (C.J \ C.cut a (1 / 16)))

/-- Lemma 4.4 (lem:polar-type), with a Boolean indicator. -/
def PolarTestsStatement : Prop :=
  ∀ C : Data,
    CompleteOpenFamily (m := ⟨C.m + 1, Nat.succ_pos _⟩) C.S C.polarDomain C.polarFamily ∧
    (∀ R : ℝ, 1 < R → ∀ E : Set (Point (C.m + 1)), C.S.DefSet E →
      ∃ D ∈ C.exterior, ∃ flag : Bool, D ⊆ C.positiveTimes ∧
        (dimension E < ((C.m + 1 : ℕ) : EReal) → flag = false) ∧
        ∀ t ∈ D, ∀ (b : Point C.m) (s : ℝ), 0 < s → ‖b - C.B t‖ ≤ R * C.ρ t →
          C.ρ t / R ≤ s → s ≤ R * C.ρ t →
            b ∈ C.U ∧ (concatenate b (singletonCoord s) ∈ E ↔ flag = true)) ∧
    (∀ O ∈ C.polarFamily, IsOpen O → ∀ j : Point (C.m + 1) → ℝ,
      Bornology.IsBounded (j '' O) → C.S.DefScalar O j → ContDiffOn ℝ 1 j O →
      FamilyLittleO (m := ⟨C.m + 1, Nat.succ_pos _⟩) (n := 0) C.polarFamily O
        (fun q ↦ q (Fin.last C.m) • fderiv ℝ j q) (fun _ ↦ 1))

/-- Lemma 4.5 (nri:glorder:transfer), transfer of a threshold. -/
def TransferStatement : Prop :=
  ∀ (C : Data), ∀ O ∈ C.polarFamily, IsOpen O → ∀ f : Point (C.m + 1) → ℝ,
    ContDiffOn ℝ 1 f O → C.S.DefScalar O f →
    let A := C.positiveTimes ∩ C.Q ⁻¹' O
    ∀ Δ : ℝ → ℝ, (∀ t ∈ A, Δ t = C.energy t - f (C.Q t)) →
    ∀ D ∈ C.exterior, D ⊆ A → (∀ t ∈ D, Δ t = 0 → deriv Δ t < 0) →
      A ∩ Δ ⁻¹' Iio 0 ∈ C.exterior ∨ A ∩ Δ ⁻¹' Ioi 0 ∈ C.exterior

#print axioms VisitsStatement
#print axioms ExteriorStatement
#print axioms PolarTestsStatement
#print axioms TransferStatement

/-- Lemma 4.3(i) (lem:exterior), the original filter is contained in the exterior. -/
theorem Data.inclusion (C : Data) : C.𝓓 ⊆ C.exterior := by
  intro D hD
  exact ⟨C.time.domain hD, 0, mem_insert _ _, D, hD, inter_subset_left⟩

/-- Lemma 4.3(i) (lem:exterior), the zero width cuts out the whole chart domain. -/
theorem Data.cut_zero (C : Data) (c : ℝ) : C.cut 0 c = C.𝓙 := by
  ext t
  refine ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, ?_⟩⟩
  rw [(C.radii.2.2 t ht).2]
  simpa only [Pi.zero_apply, mul_zero] using norm_nonneg (C.n t)

/-- Lemma 4.3(i) (lem:exterior), equality when no width is accessed. -/
theorem Data.equality_of_empty (C : Data) (h : C.accessed = ∅) : C.exterior = C.𝓓 := by
  refine Subset.antisymm ?_ C.inclusion
  rintro D ⟨hd, a, ha, G, hg, hsub⟩
  rw [h, mem_insert_iff] at ha
  rcases ha with rfl | he
  · rw [C.cut_zero] at hsub
    exact C.time.upward (C.time.inter hg C.visits.1) hsub hd
  · exact False.elim he

#print axioms Data.inclusion
#print axioms Data.cut_zero
#print axioms Data.equality_of_empty

end DefinableGradient.Excursions
