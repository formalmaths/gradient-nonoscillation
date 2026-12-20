module

public import DefinableGradient.KPInteriorBand

/-! # Appending a finite tuple of regular heights -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped NNReal
namespace DefinableGradient.KP
open OMinimal Formula Minimum Cover

variable {m n r : ℕ} {C : ℝ≥0} {W : Set (Point m)}

/-- Lemma 2.37 (pre:cover), external KP input. Pull back a height by the
projection to the first coordinates without increasing its bound. -/
theorem Height.prefix {f : Point m → ℝ} (h : Height C W f) (h₀ : m ≤ n)
    {T : Set (Point n)} (hp : ∀ z ∈ T, (toLp 2 fun i : Fin m ↦ z (i.castLE h₀)) ∈ W) :
    Height C T (fun z ↦ f (toLp 2 fun i : Fin m ↦ z (i.castLE h₀))) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h₀
  let π := select (⟨Fin.castAdd l,Fin.castAdd_injective _ _⟩ : Fin m ↪ Fin (m + l))
  have hm : MapsTo π T W := hp
  refine ⟨h.1.comp π.contDiff.contDiffOn hm, ?_⟩
  intro z hz
  obtain ⟨D,hD,hb⟩ := h.2 _ (hm hz)
  refine ⟨D.comp π,hD.comp z π.hasFDerivAt.hasFDerivWithinAt hm, ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg
  intro u
  have he : ‖π u‖ ≤ ‖u‖ := by
    have h' := Fourth.norm_first (fstCoord m l u) (last m l u)
    rw [split_coords] at h'
    exact h'
  exact (D.le_of_opNorm_le hb (π u)).trans (mul_le_mul_of_nonneg_left he C.coe_nonneg)

/-- Lemma 2.37 (pre:cover), external KP input. Starting with an
L-regular base, append the remaining coordinates as successive graphs. -/
theorem Standard.stack (hs : Standard C W r) (h : m ≤ n) (Y : Point m → Point n)
    (hp : ∀ x ∈ W, ∀ i : Fin m, Y x (i.castLE h) = x i)
    (hh : ∀ i : Fin n, m ≤ i.val → Height C W (fun x ↦ Y x i)) :
    Standard C (Y '' W) r := by
  induction n,h using Nat.le_induction with
  | base =>
    have he : EqOn Y id W := fun x hx ↦ PiLp.ext (hp x hx)
    rwa [he.image_eq, image_id]
  | succ n hn ih =>
    let Z := fun x ↦ fstCoord n 1 (Y x)
    have hp' : ∀ x ∈ W, ∀ i : Fin m, Z x (i.castLE hn) = x i := hp
    have hz : Standard C (Z '' W) r :=
      ih Z hp' (fun i hi ↦ hh i.castSucc hi)
    let f := fun x ↦ Y x (Fin.last n)
    have hπ (x : Point m) (hx : x ∈ W) :
        (toLp 2 fun i : Fin m ↦ Z x (i.castLE hn)) = x := PiLp.ext (hp' x hx)
    have ht : ∀ z ∈ Z '' W, (toLp 2 fun i : Fin m ↦ z (i.castLE hn)) ∈ W := by
      rintro _ ⟨x,hx,rfl⟩
      rwa [hπ x hx]
    have hg := hz.graph ((hh (Fin.last n) hn).prefix hn ht)
    rw [image_image] at hg
    refine (show ((fun z ↦ concatenate z (singletonCoord
        (f (toLp 2 fun i : Fin m ↦ z (i.castLE hn))))) ∘ Z) '' W = Y '' W from ?_) ▸ hg
    apply Set.EqOn.image_eq
    intro x hx
    simp only [Function.comp_apply, hπ x hx]
    exact (splitHomeo n).apply_symm_apply _

#print axioms Height.prefix
#print axioms Standard.stack

end DefinableGradient.KP
