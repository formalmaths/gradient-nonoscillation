module

public import DefinableGradient.Disk
public import DefinableGradient.Family
public import DefinableGradient.ZeroSet

/-! # Vertical tests and visits to an anchored disk -/

@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace DefinableGradient.Visits
open NormalChart Time

/-- Lemma 3.33 (lem:s3-lift). Vertical tests with a common Boolean indicator. -/
def VerticalStatement : Prop :=
  ∀ (C : Width) (p e : Point C.k) (H : ℝ), 1 ≤ H → ‖e‖ = 1 →
    ∀ E : Set (Point (C.m + 1)), C.S.DefSet E →
    ∀ Y : Point C.m → ℝ → Point (C.m + 1),
    (∀ b ∈ C.U, ∀ s, Y b s = concatenate b
      (singletonCoord (⟪e, C.h b⟫ + C.a b * (⟪e, p⟫ + s)))) →
    ∃ D ∈ C.𝓓, ∃ θ ∈ Ioo (0 : ℝ) 1, ∃ κ ∈ Ioo (0 : ℝ) 1,
    ∃ flag : Bool, ∃ f : Point C.m → ℝ, C.S.DefScalar C.U f ∧ MapsTo f C.U (Icc 0 1) ∧
    D ⊆ C.𝓙 ∧ HasLimit C.𝓓 C.𝓙 (f ∘ C.B) 0 ∧
    (dimension E < ((C.m + 1 : ℕ) : EReal) → flag = false) ∧
    ∀ t ∈ D, ∀ b ∈ C.U, ∀ s ∈ Ioo 0 θ, ∀ q : Point (C.m + 1),
    f (C.B t) < s → ‖b - C.B t‖ ≤ H * C.a (C.B t) →
    ‖q - Y b s‖ ≤ κ * C.a (C.B t) * s → (q ∈ E ↔ flag = true)

/-- Lemma 3.33 (lem:s3-lift). The initial finite family argument, using
the full dimension and choice properties of Lemma 3.8(i). -/
theorem finite_choice (C : Width) (P : Set (Set (Point C.m))) (hp : P.Finite)
    (hsub : ∀ A ∈ P, A ⊆ C.U) (hdef : ∀ A ∈ P, C.S.DefSet A)
    (hd : dimension (C.U \ ⋃₀ P) < (C.m : EReal)) : (P ∩ C.family).Nonempty := by
  have h := C.complete_family
  by_contra he
  have hall : C.U \ ⋃₀ P ∈ C.family := by
    clear hd
    induction P, hp using Set.Finite.induction_on with
    | empty =>
      rw [sUnion_empty, sdiff_empty]
      exact (h.choice C.U Subset.rfl C.base.2).elim id fun hbad ↦
        False.elim (by obtain ⟨_, h1, h2⟩ := h.member_nonempty hbad; exact h2 h1)
    | @insert A P _ _ ih =>
      have hA := (h.choice A (hsub A (mem_insert _ _)) (hdef A (mem_insert _ _))).resolve_left
        (fun ha ↦ he ⟨A, mem_insert _ _, ha⟩)
      have hP := ih (fun B hb ↦ hsub B (mem_insert_of_mem _ hb))
        (fun B hb ↦ hdef B (mem_insert_of_mem _ hb))
        (fun ⟨B, hb, ht⟩ ↦ he ⟨B, mem_insert_of_mem _ hb, ht⟩)
      rw [sUnion_insert, show C.U \ (A ∪ ⋃₀ P) = (C.U \ A) ∩ (C.U \ ⋃₀ P) by
        ext x
        simp only [mem_sdiff, mem_union, mem_inter_iff]
        tauto]
      exact h.inter_mem hA hP
  exact hd.ne (h.full _ hall)

/-- Lemma 3.37 (nri:debit) and Setting 3.38 (set:s3-visits). -/
def profile (C : Width) (t : ℝ) := (C.a (C.B t))⁻¹ • C.n t

/-- Lemmas 3.37–3.42. The positive previous rank is determined by j+1=k. -/
def previous (C : Width) : Prop :=
  2 ≤ C.k.val ∧ ∃ (j : ℕ+) (hj : j ≤ dim C.m C.k), j.val + 1 = C.k.val ∧
    RankBound C.S (dim C.m C.k) j C.J C.x hj C.time.nonempty C.time.isOpen C.time.ordConnected

/-- Lemmas 3.37–3.42, the maximum of the two image diameters. -/
def displacement (C : Width) (z : ℝ → Point C.k) (s t : ℝ) :=
  max (Metric.diam (profile C '' Icc s t)) (Metric.diam (z '' Icc s t))

/-- Lemma 3.37 (nri:debit). The work function is tested only on H. -/
def CostStatement : Prop :=
  ∀ C : Width, previous C → ∀ (p : ℕ+) (K c R : ℝ), 1 ≤ K → 0 < c → 0 < R →
  ∀ O ⊆ C.𝓙, IsOpen O → ∀ H ⊆ O, (∀ t ∈ H, ‖profile C t‖ ≤ K) →
  ∀ z : ℝ → Point C.k, ContDiffOn ℝ 1 z O →
  ∀ j : ℝ → Point p, ContDiffOn ℝ 1 j O →
  ∀ (α : Point p) (W : ℝ → ℝ) (f : Point (dim C.m C.k) → Point p), C.S.DefMap univ f →
  (∀ t ∈ O, deriv j t = f (C.x t)) →
  (∀ s ∈ H, ∀ t ∈ H, s ≤ t → Icc s t ⊆ H →
    W t - W s ≤ -c * (∫ b in s..t, ‖deriv z b‖) + R * (∫ b in s..t, ‖deriv j b‖)) →
  (∀ τ : ℝ, 0 < τ → ∃ D ∈ C.𝓓, ∀ s ∈ D ∩ H, ∀ t ∈ D ∩ H,
    ‖j s - α‖ + ‖z s - profile C s‖ ≤ τ ∧ (s ≤ t → Icc s t ⊆ D ∩ H → W t - W s ≤ τ)) →
  ∀ ε : ℝ, 0 < ε → ∃ D ∈ C.𝓓, ∀ s ∈ H, ∀ t ∈ H, s ≤ t → Icc s t ⊆ D ∩ H →
    W t - W s ≤ ε - c * displacement C z s t

/-- Setting 3.38 (set:s3-visits), with profile and physical energy given by
the corresponding functions. -/
structure DiskVisits extends Anchored where
  Sdisk : Set (Point k)
  closedDisk : Sdisk = Metric.closedBall 0 K
  times : Set ℝ
  domain : times = J ∩ x ⁻¹' (Λ '' (W ×ˢ D))
  y : ℝ → Point m
  z : ℝ → Point k
  coordinates : ∀ t ∈ times, (y t, z t) ∈ W ×ˢ D ∧ (y t, z t) = invΛ (x t)
  Ldisk : Set ℝ
  inDisk : Ldisk = times ∩ z ⁻¹' Sdisk

/-- Setting 3.38 (set:s3-visits), the physical energy. -/
def DiskVisits.energyAt (C : DiskVisits) := C.F ∘ C.x

#print axioms VerticalStatement
#print axioms finite_choice
#print axioms profile
#print axioms previous
#print axioms displacement
#print axioms CostStatement
#print axioms DiskVisits
#print axioms DiskVisits.energyAt

/-- Lemma 3.39 (lem:s3-visits). All four conclusions on disk visits. -/
def TransferStatement : Prop :=
  ∀ C : DiskVisits,
    (IsOpen C.times ∧ C.times ⊆ C.𝓙 ∧ ContDiffOn ℝ 1 (fun t ↦ (C.y t, C.z t)) C.times) ∧
    (∀ t ∈ C.times, fderiv ℝ C.Λ (C.y t, C.z t) (deriv C.y t, deriv C.z t) = C.X (C.x t) ∧
      C.energyAt t = C.H (C.y t, C.z t)) ∧
    (∀ t ∈ C.times, C.ρ t = C.a (C.B t) → C.y t = C.B t ∧ ‖C.z t‖ = 1) ∧
    (∀ O ∈ C.family, ∀ τ ∈ Ioo (0 : ℝ) 1, ∃ B ∈ C.𝓓, B ⊆ C.𝓙 ∧
      {t ∈ B | ‖profile C.toWidth t‖ ≤ C.K - τ} ⊆ C.Ldisk ∧
      B ∩ C.times ⊆ {t ∈ C.times | C.y t ∈ O ∧ ‖profile C.toWidth t - C.z t‖ ≤ τ})

/-- Proposition 3.40 (nri:glorder:toll), divided displacement on a disk. -/
def TollStatement : Prop :=
  ∀ C : DiskVisits, previous C.toWidth → ∀ (p : ℕ+) (R : ℝ), 0 < R →
    ∀ E ∈ C.family, IsOpen E → E ⊆ C.W → ∀ l : Point C.m → Point p, ContDiffOn ℝ 1 l E →
    Bornology.IsBounded (l '' E) → C.S.DefMap E l →
    let LE := C.Ldisk ∩ C.y ⁻¹' E
    ∀ F : ℝ → ℝ,
    (∀ τ : ℝ, 0 < τ → ∃ B ∈ C.𝓓, ∀ s ∈ LE, ∀ t ∈ LE, s ≤ t → Icc s t ⊆ LE ∩ B →
      F t - F s ≤ min τ (R * (∫ v in s..t, ‖fderiv ℝ l (C.y v) (deriv C.y v)‖) -
        (16 : ℝ)⁻¹ * (∫ v in s..t, ‖deriv C.z v‖))) →
    ∀ ε : ℝ, 0 < ε → ∃ B ∈ C.𝓓, B ∩ C.Ldisk ⊆ LE ∧
      ∀ s ∈ LE, ∀ t ∈ LE, s ≤ t → Icc s t ⊆ LE ∩ B →
      F t - F s ≤ ε - (16 : ℝ)⁻¹ * displacement C.toWidth C.z s t

/-- Lemma 3.41 (lem:s3-work). The scalar label is only assumed bounded
and continuous, with monotonicity and the limit on every definable section. -/
def WorkStatement : Prop :=
  ∀ C : DiskVisits, previous C.toWidth → ∀ p : ℕ+, ∀ O ∈ C.family, IsOpen O →
  ∀ φ : Point C.m → Point p, ContDiffOn ℝ 2 φ O → Bornology.IsBounded (φ '' O) →
  C.S.DefMap O φ →
  ∃ E ∈ C.family, IsOpen E ∧ ∃ l : ℕ+, ∃ j : Point C.m → Point l,
  ∃ w : Point C.m × ℝ → ℝ, ContDiffOn ℝ 2 j E ∧ Bornology.IsBounded (j '' E) ∧
    C.S.DefMap E j ∧ ContinuousOn w (E ×ˢ univ) ∧ Bornology.IsBounded (w '' (E ×ˢ univ)) ∧
    E ⊆ O ∩ C.W ∧
    (∀ τ : ℝ, 0 < τ → ∃ A ∈ C.family, A ⊆ E ∧ ∀ v ∈ A, ∀ c : Point C.m,
      ‖fderiv ℝ φ v c‖ ≤ τ * ‖fderiv ℝ j v c‖) ∧
    (∀ v ∈ E, ∀ r₁ r₂ : ℝ, r₁ ≤ r₂ → w (v, r₁) ≤ w (v, r₂)) ∧
    (∀ f : Point C.m → ℝ, C.S.DefScalar E f → ∃ r₀ : ℝ,
      FamilyLimit (m := ⟨C.m, C.positiveDim⟩) (n := 0) C.family E (fun v ↦ w (v, f v)) r₀) ∧
    (∀ ε : ℝ, 0 < ε → ∃ B ∈ C.𝓓, B ∩ C.Ldisk ⊆ C.times ∩ C.y ⁻¹' E ∧
      ∀ s ∈ B ∩ C.Ldisk, ∀ t ∈ B ∩ C.Ldisk, s ≤ t → Icc s t ⊆ B ∩ C.Ldisk →
      w (C.y t, C.energyAt t) - w (C.y s, C.energyAt s) ≤
        ε - (16 : ℝ)⁻¹ * displacement C.toWidth C.z s t)

/-- Corollary 3.42 (nri:fi:boundary), order at two boundary visits. -/
def BoundaryStatement : Prop :=
  ∀ C : DiskVisits, previous C.toWidth → ∀ O ∈ C.family,
  ∀ f : Point C.m → ℝ, C.S.DefScalar O f →
  ∀ ε : ℝ, 0 < ε → ∃ B ∈ C.𝓓, B ⊆ C.𝓙 ∩ C.B ⁻¹' O ∧
    ∀ s ∈ B ∩ C.Ldisk, ∀ t ∈ B ∩ C.Ldisk, s ≤ t → Icc s t ⊆ B ∩ C.Ldisk →
    C.ρ s = C.a (C.B s) → C.ρ t = C.a (C.B t) →
    C.energyAt s ≤ f (C.B s) → f (C.B t) ≤ C.energyAt t →
      displacement C.toWidth C.z s t ≤ ε

#print axioms TransferStatement
#print axioms TollStatement
#print axioms WorkStatement
#print axioms BoundaryStatement


end DefinableGradient.Visits
