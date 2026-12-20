module

public import DefinableGradient.ArcDeriv

/-! # Polynomial terms and quantification in the o-minimal structure of Definition 1.4

These lemmas implement the definability operations used in Lemma 7.2 and
Proposition 7.3. All tests are sets in the given structure.
-/

@[expose] public section
noncomputable section
open Set WithLp MvPolynomial
namespace DefinableGradient.Formula
open Minimum OMinimal
variable {S : OMinimal} {k n m : ℕ}

/-- Definition 1.4 (definition:o-minimal-structure), scalar polynomial term. -/
def Term (f : Point k → ℝ) : Prop :=
  ∃ p : MvPolynomial (Fin k) ℝ, ∀ x : Point k, eval x.ofLp p = f x

/-- Definition 1.4 (definition:o-minimal-structure), tuple of polynomial terms. -/
def Tuple (g : Point k → Point n) : Prop := ∀ i, Term (fun x ↦ g x i)

/-- Definition 1.4 (definition:o-minimal-structure), final coordinates. -/
def last (n m : ℕ) (x : Point (n + m)) : Point m := toLp 2 fun i ↦ x (i.natAdd n)

theorem last_concat (x : Point n) (y : Point m) : last n m (concatenate x y) = y := by
  ext i
  exact Fin.append_right _ _ _

theorem split_coords (x : Point (n + m)) :
    concatenate (fstCoord n m x) (last n m x) = x := by
  ext i
  cases i using Fin.addCases with
  | left j => exact Fin.append_left _ _ _
  | right j => exact Fin.append_right _ _ _

variable {f g : Point k → ℝ} {v w : Point k → Point n}

theorem const (c : ℝ) : Term (fun _ : Point k ↦ c) := ⟨C c, fun _ ↦ eval_C c⟩

theorem coord (i : Fin k) : Term (fun x : Point k ↦ x i) := ⟨X i, fun _ ↦ eval_X _⟩

theorem identity (n : ℕ) : Tuple (fun x : Point n ↦ x) := fun i ↦ coord i

theorem first (n m : ℕ) : Tuple (fstCoord n m) := fun i ↦ coord (i.castAdd m)

theorem second (n m : ℕ) : Tuple (last n m) := fun i ↦ coord (i.natAdd n)

theorem Term.lift (hf : Term f) (m : ℕ) : Term (fun x ↦ f (fstCoord k m x)) := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨rename (fun i ↦ i.castAdd m) p, fun x ↦ ?_⟩
  rw [eval_rename]
  exact hp (fstCoord k m x)

theorem Tuple.lift (hv : Tuple v) (m : ℕ) : Tuple (fun x ↦ v (fstCoord k m x)) :=
  fun i ↦ (hv i).lift m

theorem Term.add (hf : Term f) (hg : Term g) : Term (fun x ↦ f x + g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun x ↦ by rw [map_add, hp, hq]⟩

theorem Term.sub (hf : Term f) (hg : Term g) : Term (fun x ↦ f x - g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, fun x ↦ by rw [map_sub, hp, hq]⟩

theorem Term.mul (hf : Term f) (hg : Term g) : Term (fun x ↦ f x * g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun x ↦ by rw [map_mul, hp, hq]⟩

theorem Term.sq (hf : Term f) : Term (fun x ↦ f x ^ 2) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p ^ 2, fun x ↦ by rw [map_pow, hp]⟩

theorem Term.sum {ι : Type*} [Fintype ι] {p : ι → Point k → ℝ}
    (h : ∀ i, Term (p i)) : Term (fun x ↦ ∑ i, p i x) := by
  choose q hq using h
  exact ⟨∑ i, q i, fun x ↦ by rw [map_sum]; exact Finset.sum_congr rfl (fun i _ ↦ hq i x)⟩

theorem Tuple.sq (hv : Tuple v) : Term (fun x ↦ ‖v x‖ ^ 2) := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  exact Term.sum (p := fun i x ↦ v x i ^ 2) (fun i ↦ (hv i).sq)

theorem Tuple.sub (hv : Tuple v) (hw : Tuple w) : Tuple (fun x ↦ v x - w x) :=
  fun i ↦ (hv i).sub (hw i)

theorem Tuple.cat {u : Point k → Point m} (hv : Tuple v) (hu : Tuple u) :
    Tuple (fun x ↦ concatenate (v x) (u x)) := by
  intro i
  cases i using Fin.addCases with
  | left j => simpa only [concatenate, ofLp_toLp, Fin.append_left] using hv j
  | right j => simpa only [concatenate, ofLp_toLp, Fin.append_right] using hu j

theorem Term.single (hf : Term f) : Tuple (fun x ↦ singletonCoord (f x)) := fun _ ↦ hf

theorem Term.inSet (hf : Term f) (S : OMinimal) {I : Set ℝ} (hi : Convex ℝ I) :
    Test S (fun x ↦ f x ∈ I) := by
  obtain ⟨p, hp⟩ := hf
  by_cases hk : 0 < k
  · apply (S.defSet_pos hk _).mpr
    simpa only [hp] using S.polynomial hk p I hi
  · obtain rfl : k = 0 := by omega
    exact S.all_zero _

theorem Term.eq (hf : Term f) (hg : Term g) (S : OMinimal) :
    Test S (fun x ↦ f x = g x) := by
  simpa only [mem_singleton_iff, sub_eq_zero] using (hf.sub hg).inSet S (convex_singleton 0)

theorem Term.lt (hf : Term f) (hg : Term g) (S : OMinimal) :
    Test S (fun x ↦ f x < g x) := by
  simpa only [mem_Iio, sub_neg] using (hf.sub hg).inSet S (convex_Iio 0)

theorem Term.le (hf : Term f) (hg : Term g) (S : OMinimal) :
    Test S (fun x ↦ f x ≤ g x) := by
  simpa only [not_lt] using (hg.lt hf S).neg

theorem Tuple.eq (hv : Tuple v) (hw : Tuple w) (S : OMinimal) :
    Test S (fun x ↦ v x = w x) := by
  have he (x) : v x = w x ↔ ∀ i, v x i = w x i :=
    ⟨fun h _ ↦ by rw [h], fun h ↦ PiLp.ext h⟩
  simp only [he]
  exact Test.all _ (fun i ↦ (hv i).eq (hw i) S)

end DefinableGradient.Formula
