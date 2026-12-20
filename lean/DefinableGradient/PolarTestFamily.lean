module

public import DefinableGradient.PolarTestUniform

/-! # Completeness of the polar family -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.PolarTests
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

variable (C : Data) {W O : Set (Point C.m)} {a : Point C.m → ℝ}
    {R p τ : ℝ} {t : ℝ} {b : Point C.m}

open ScalarCounts Levels.BandCells
variable {E : Set (Point (C.m + 1))}

/-- Lemma 4.4 (lem:polar-type, eq:polar-test). Evaluate the
indicator at the centre of the box. -/
theorem centre (hR : 1 < R) (ht : t ∈ C.positiveTimes) :
    0 < C.ρ t ∧ ‖C.B t - C.B t‖ ≤ R * C.ρ t ∧
      C.ρ t / R ≤ C.ρ t ∧ C.ρ t ≤ R * C.ρ t := by
  have hr : 0 < C.ρ t := ht.2
  have h := le_mul_of_one_le_left hr.le hR.le
  exact ⟨hr,by simpa using hr.le.trans h,(div_le_iff₀ (zero_lt_one.trans hR)).mpr
    (by rwa [mul_comm]),h⟩

/-- Lemma 4.4 (lem:polar-type, it:polar-family). The centre
test at R = 2 gives full dimension and decides each definable set. -/
theorem complete :
    CompleteOpenFamily (m := ⟨C.m + 1, Nat.succ_pos _⟩) C.S C.polarDomain C.polarFamily := by
  have h := (exterior_original C).1
  have hu {E : Set (Point (C.m + 1))} (he : C.S.DefSet E) :
      ∃ D ∈ C.exterior, ∃ flag : Bool, D ⊆ C.positiveTimes ∧
        (dimension E < ((C.m + 1 : ℕ) : EReal) → flag = false) ∧
        ∀ t ∈ D, C.Q t ∈ C.polarDomain ∧ (C.Q t ∈ E ↔ flag = true) := by
    obtain ⟨D,hD,k,hp,hd,hb⟩ := uniform_test C (R := 2) (by norm_num) he
    refine ⟨D,hD,k,hp,hd,?_⟩
    intro t ht
    obtain ⟨hr,h₀,h₁,h₂⟩ := centre C (R := 2) (by norm_num) (hp ht)
    have hx := hb t ht _ _ hr h₀ h₁ h₂
    exact ⟨(point_mem C _ _).mpr ⟨hx.1,hr⟩,hx.2⟩
  refine ⟨(domain_data C).1,(domain_data C).2,fun _ he ↦ ⟨he.1,he.2.1⟩,?_,?_,?_⟩
  · intro V hv
    change dimension V = ((C.m + 1 : ℕ) : EReal)
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨k,i,rfl,_⟩
      have hk : k ≤ C.m + 1 := by
        have hi := Fintype.card_le_of_embedding i
        rw [Fintype.card_fin,Fintype.card_fin] at hi
        exact hi
      rw [← EReal.coe_natCast,← EReal.coe_natCast]
      exact EReal.coe_le_coe_iff.mpr (by exact_mod_cast hk)
    by_contra! hlt
    obtain ⟨D,hD,k,_,hd,hk⟩ := hu hv.2.1
    have hi := h.1.inter hD hv.2.2
    obtain ⟨t,ht,hv'⟩ := ne_empty_iff_nonempty.mp (fun he ↦ h.1.proper (he ▸ hi))
    exact Bool.false_ne_true ((hd hlt).symm.trans ((hk t ht).2.mp hv'.2))
  · intro A ha B hb E hs he hi
    exact ⟨hs,he,h.1.upward (h.1.inter ha.2.2 hb.2.2)
      (fun _ ht ↦ ⟨ht.1.1,hi ⟨ht.1.2,ht.2.2⟩⟩) (fun _ ht ↦ h.1.domain h.2.2.1 ht.1)⟩
  intro E hs he
  obtain ⟨D,hD,(_|_),hp,_,hk⟩ := hu he
  · exact .inr ⟨sdiff_subset,C.S.difference (domain_data C).2 he,h.1.upward hD
      (fun t ht ↦ ⟨hp ht,(hk t ht).1,fun h' ↦ Bool.false_ne_true ((hk t ht).2.mp h')⟩)
      (fun _ ht ↦ h.1.domain h.2.2.1 ht.1)⟩
  exact .inl ⟨hs,he,h.1.upward hD (fun t ht ↦ ⟨hp ht,(hk t ht).2.mpr rfl⟩)
    (fun _ ht ↦ h.1.domain h.2.2.1 ht.1)⟩

#print axioms centre
#print axioms complete

end DefinableGradient.Excursions.PolarTests
