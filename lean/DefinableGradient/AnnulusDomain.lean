module

public import DefinableGradient.AnnulusReady

/-! # The annulus domain and the normalized height -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Annulus
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) {q : ℕ+} {j : Point (C.m + 1) → Point q}
    {D G : Set ℝ} {O E Z : Set (Point (C.m + 1))}
    {A W : Set (Point C.m)} {a : Point C.m → ℝ}

/-- Lemma 4.9 (lem:annulus-transfer), Y = 𝔒 ∩ (A × (0,1)). -/
theorem domain (hO : O ∈ C.polarFamily) (ho : IsOpen O) (hb : Bornology.IsBounded O)
    (hA : A ∈ C.baseFamily) (hop : IsOpen A) :
    let Y := O ∩ cylinder A (Ioo 0 1)
    Bornology.IsBounded Y ∧ IsOpen Y ∧ C.S.DefSet Y := by
  intro Y
  have hm : 0 < C.m := (access C).2
  have hp := Nat.succ_pos C.m
  have h₁ : Continuous (@base C.m) := (unpack C.m 1).continuous.fst
  have h₂ : Continuous (@Lift.last C.m) :=
    (EuclideanSpace.proj (Fin.last C.m) : Point (C.m + 1) →L[ℝ] ℝ).continuous
  refine ⟨hb.subset inter_subset_left,ho.inter ((hop.preimage h₁).inter
    (isOpen_Ioo.preimage h₂)),?_⟩
  have ht := coord (Fin.last C.m)
  exact Test.conj hO.2.1 (((first C.m 1).mem hp hm hA.2.1).conj
    (((Formula.const 0).lt ht C.S).conj (ht.lt (Formula.const 1) C.S)))

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-last). The additional
scalar with the positive square root. -/
def height {m : ℕ} (a : Point m → ℝ) (y : Point (m + 1)) : ℝ :=
  Lift.last y / Real.sqrt ((Lift.last y)^2 + (a (base y))^2)

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-last). A polynomial
test for the height. Positivity determines which root is intended. -/
theorem height_test {s r z : ℝ} (hs : 0 < s) :
    (0 ≤ z ∧ z^2 * (s^2 + r^2) = s^2) ↔ z = s / Real.sqrt (s^2 + r^2) := by
  have hp : 0 < s^2 + r^2 := by positivity
  have ht := Real.sqrt_pos_of_pos hp
  rw [eq_div_iff ht.ne']
  have he : (z * Real.sqrt (s^2 + r^2))^2 = z^2 * (s^2 + r^2) := by
    rw [mul_pow,Real.sq_sqrt hp.le]
  constructor
  · rintro ⟨hz,h⟩
    exact (sq_eq_sq₀ (mul_nonneg hz ht.le) hs.le).mp (he.trans h)
  intro h
  exact ⟨nonneg_of_mul_nonneg_left (h.symm ▸ hs.le) ht,he.symm.trans (by rw [h])⟩

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-last). Definability
of the scalar graph over Y, with a quantified value for a(b). -/
theorem height_def (ha : a ∈ C.accessed) (hA : A ∈ C.baseFamily)
    (hd : C.S.DefSet O) (hs : O ⊆ cylinder A (Ioo 0 1)) :
    C.S.DefScalar O (height a) := by
  let p := C.m + 1
  have hp : 0 < p := Nat.succ_pos _
  have hm := (access C).2
  have hx : Tuple (fun y ↦ base (fstCoord p 1 y)) :=
    fun i ↦ first p 1 (i.castAdd 1)
  let ht := first p 1 (Fin.last C.m)
  let hz := second p 1 0
  have h := exists_real (Nat.succ_pos p) (P := fun y r ↦
    (base (fstCoord p 1 y) ∈ C.U ∧ r = a (base (fstCoord p 1 y))) ∧
    (Formula.last p 1 y 0)^2 * ((Lift.last (fstCoord p 1 y))^2 + r^2) =
      (Lift.last (fstCoord p 1 y))^2)
    ((scalar ha.1.2 (Nat.succ_pos _) hm (hx.lift 1) (second _ _ 0)).conj
      (((hz.lift 1).sq.mul ((ht.lift 1).sq.add (second _ _ 0).sq)).eq
        (ht.lift 1).sq C.S))
  apply scalar_of_test
  apply iff_test (((first p 1).mem (Nat.succ_pos _) hp hd).conj
    (((Formula.const 0).le hz C.S).conj h))
  intro y
  apply and_congr_right
  intro hy
  rw [height,← height_test (hs hy).2.1]
  constructor
  · rintro ⟨hz',r,⟨_,rfl⟩,he⟩
    exact ⟨hz',he⟩
  exact fun hh ↦ ⟨hh.1,_,⟨hA.1 (hs hy).1,rfl⟩,hh.2⟩

#print axioms domain
#print axioms height
#print axioms height_test
#print axioms height_def

end DefinableGradient.Lift.Annulus
