module

public import DefinableGradient.GraphMinimum
public import DefinableGradient.FourthCoordinate
import Mathlib.Tactic.Linarith

/-!
# Lower-dimensional graph directions in Lemma 2.44

Rotate only the base coordinates, then move the final base coordinate
to the front of the normal block. All coordinate identities also apply
when the lower base or the old normal space is zero-dimensional.
-/

@[expose] public section
noncomputable section
open Set WithLp
open scoped NNReal

namespace DefinableGradient
open Formula Minimum OMinimal Time

namespace GraphLift
variable {j n m : ℕ}

/-- Lemma 2.44 (lem:minimal-graph), componentwise addition of coordinate blocks. -/
theorem cat_add (x a : Point j) (y b : Point n) :
    concatenate x y + concatenate a b = concatenate (x + a) (y + b) := by
  ext i
  cases i using Fin.addCases <;> simp [concatenate, Fin.append_left, Fin.append_right]

/-- Lemma 2.44 (lem:minimal-graph), the orthogonal map diag(U, Id). -/
def base_rotation (U : Point m ≃ₗᵢ[ℝ] Point m) (n : ℕ) :
    Point (m + n) ≃ₗᵢ[ℝ] Point (m + n) where
  toFun z := concatenate (U (fstCoord m n z)) (last m n z)
  invFun z := concatenate (U.symm (fstCoord m n z)) (last m n z)
  left_inv z := by simp only [fstCoord_concat, last_concat, U.symm_apply_apply, split_coords]
  right_inv z := by simp only [fstCoord_concat, last_concat, U.apply_symm_apply, split_coords]
  map_add' a b := by
    rw [cat_add]
    change concatenate (U (fstCoord m n a + fstCoord m n b)) (last m n a + last m n b) = _
    rw [map_add]
  map_smul' r a := by
    change concatenate (U (r • fstCoord m n a)) (r • last m n a) =
      r • concatenate (U (fstCoord m n a)) (last m n a)
    rw [map_smul]
    ext i
    cases i using Fin.addCases <;> simp [concatenate, Fin.append_left, Fin.append_right]
  norm_map' z := by
    change ‖concatenate (U (fstCoord m n z)) (last m n z)‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Fourth.norm_cat, U.norm_map,
      ← Fourth.norm_cat, split_coords]

/-- Lemma 2.44 (lem:minimal-graph), base rotation independent of the chosen
presentation of the ambient dimension. -/
theorem base_change {d : ℕ} (hd : d = m + n) (U : Point m ≃ₗᵢ[ℝ] Point m) :
    ∃ V : Point d ≃ₗᵢ[ℝ] Point d, ∀ (z : Point d) (b : Point m) (v : Point n),
      SplitCoords z b v → SplitCoords (V z) (U b) v := by
  subst d
  refine ⟨base_rotation U n, fun z b v h ↦ ⟨rfl, ?_⟩⟩
  intro i k hik
  have he : z = concatenate b v := PiLp.ext fun l ↦ h.2 l l rfl
  change concatenate (U (fstCoord _ _ z)) (last _ _ z) i = _
  rw [he, fstCoord_concat, last_concat, Fin.ext hik]

/-- Lemma 2.44 (lem:minimal-graph), regroup the three consecutive coordinate blocks. -/
theorem regroup {d : ℕ} {z : Point d} {b : Point (j + 1)} {v : Point n}
    (h : SplitCoords z b v) :
    SplitCoords z (fstCoord j 1 b) (concatenate (last j 1 b) v) := by
  refine ⟨h.1.trans (Nat.add_assoc j 1 n), ?_⟩
  intro i k hik
  let l := Fin.cast (Nat.add_assoc j 1 n).symm k
  rw [h.2 i l hik]
  conv_lhs => rw [← split_coords (n := j) (m := 1) b]
  exact congrFun (Fin.append_assoc (fstCoord j 1 b).ofLp (last j 1 b).ofLp v.ofLp) l

/-- Lemma 2.44 (lem:minimal-graph), a Lipschitz bound for a pair of maps. -/
theorem cat_lip {f : Point j → Point m} {g : Point j → Point n}
    {K L : ℝ≥0} (hf : LipschitzWith K f) (hg : LipschitzWith L g) :
    LipschitzWith (K + L) (fun u ↦ concatenate (f u) (g u)) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [dist_eq_norm, Fourth.cat_sub, NNReal.coe_add, add_mul]
  have he : ‖concatenate (f u - f v) (g u - g v)‖ ≤ ‖f u - f v‖ + ‖g u - g v‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), Fourth.norm_cat, add_sq]
    linarith only [mul_nonneg (norm_nonneg (f u - f v)) (norm_nonneg (g u - g v))]
  apply he.trans
  simpa only [dist_eq_norm] using add_le_add (hf.dist_le_mul u v) (hg.dist_le_mul u v)

#print axioms cat_add
#print axioms base_rotation
#print axioms base_change
#print axioms regroup
#print axioms cat_lip
end GraphLift


/-- Lemma 2.44 (lem:minimal-graph), definability of the lifted graph. Test
both original graph memberships using the candidate normal coordinates.
The dimensions j and n may be zero. -/
theorem GraphLift.lift_def {S : OMinimal} {j n : ℕ}
    (U : Point (j + 1) ≃ₗᵢ[ℝ] Point (j + 1))
    {h : Point (j + 1) → Point n} {η : Point j → Point 1}
    (hh : S.DefMap univ h) (hη : S.DefMap univ η) :
    S.DefMap univ (fun s ↦ concatenate (η s) (h (U.symm (concatenate s (η s))))) := by
  let k := j + (1 + n)
  let x := fstCoord j (1 + n)
  let y := last j (1 + n)
  let p := fun z : Point k ↦ fstCoord 1 n (y z)
  let q := fun z : Point k ↦ last 1 n (y z)
  have hk : 0 < k := by unfold k; omega
  have hp : Tuple p := fun i ↦ second j (1 + n) (i.castAdd n)
  have hq : Tuple q := fun i ↦ second j (1 + n) (i.natAdd 1)
  have hv : Tuple (fun z ↦ concatenate (x z) (p z)) := (first _ _).cat hp
  have h₁ := hv.mem hk (Nat.succ_pos j) hη
  have h₂ := Formula.graph hh hk (Nat.succ_pos j) (hv.rotate U.symm) hq
  apply map_of_test
  apply iff_test (h₁.conj h₂)
  intro z
  change (concatenate (x z) (p z) ∈ (fun s ↦ concatenate s (η s)) '' univ ∧
    U.symm (concatenate (x z) (p z)) ∈ univ ∧ q z = h (U.symm (concatenate (x z) (p z)))) ↔
    x z ∈ univ ∧ y z = concatenate (η (x z)) (h (U.symm (concatenate (x z) (η (x z)))))
  constructor
  · rintro ⟨⟨s, _, he⟩, _, he'⟩
    have hs := congrArg (fstCoord j 1) he
    have hv' := congrArg (last j 1) he
    simp only [fstCoord_concat] at hs
    simp only [last_concat] at hv'
    subst s
    refine ⟨mem_univ _, ?_⟩
    rw [hv', ← he']
    exact (split_coords (n := 1) (m := n) (y z)).symm
  · rintro ⟨_, he⟩
    have hp' : p z = η (x z) := by simp only [p, he, fstCoord_concat]
    have hq' : q z = h (U.symm (concatenate (x z) (η (x z)))) := by
      simp only [q, he, last_concat]
    exact ⟨⟨_, mem_univ _, by rw [hp']⟩, mem_univ _, by rw [hp', hq']⟩

/-- Lemma 2.44 (lem:minimal-graph), the minimality consequence with normal
dimension expressed by a sum instead of subtraction. -/
theorem LowerDirections.apply_split {S : OMinimal} {d : ℕ+} {J : Set ℝ} {x : ℝ → Point d}
    {𝓓 : Set (Set ℝ)} {j l q : ℕ} (hlo : LowerDirections S d J x 𝓓 l)
    (hj : j < l) (hd : d.val = j + q) (V : Point d ≃ₗᵢ[ℝ] Point d)
    (f : Point j → Point q) (b : ℝ → Point j) (w : ℝ → Point q) (hf : S.DefMap univ f)
    (hL : ∃ C, LipschitzWith C f)
    (hc : ∀ t ∈ J, SplitCoords (V (x t)) (b t) (f (b t) + w t)) :
    HasLimitingDirection 𝓓 J w := by
  have he : q = d.val - j := by omega
  subst q
  exact hlo j hj V f b w hf hL hc

/-- Lemma 2.44 (lem:minimal-graph), apply the least-dimension condition to
the rotated graph over the first j coordinates, giving a direction for Wᵢ. -/
theorem graph_lift_direction {S : OMinimal} {d : ℕ+} {J : Set ℝ} {x : ℝ → Point d}
    {𝓓 : Set (Set ℝ)} {j n : ℕ} (hd : d.val = j + 1 + n)
    (hlo : LowerDirections S d J x 𝓓 (j + 1)) (R : Point d ≃ₗᵢ[ℝ] Point d)
    {h : Point (j + 1) → Point n} {b : ℝ → Point (j + 1)} {w : ℝ → Point n}
    (hh : S.DefMap univ h) (hlip : ∃ L, LipschitzWith L h)
    (hcoord : ∀ t ∈ J, SplitCoords (R (x t)) (b t) (h (b t) + w t))
    (U : Point (j + 1) ≃ₗᵢ[ℝ] Point (j + 1)) {η : Point j → Point 1}
    (hη : S.DefMap univ η) (hL : ∃ L, LipschitzWith L η) :
    let ε := fun z ↦ last j 1 (U z) - η (fstCoord j 1 (U z))
    let u := fun z ↦ U.symm (concatenate (fstCoord j 1 (U z)) (η (fstCoord j 1 (U z))))
    HasLimitingDirection 𝓓 J (fun t ↦ concatenate (ε (b t)) (w t + (h (b t) - h (u (b t))))) := by
  intro ε u
  obtain ⟨V, hV⟩ := GraphLift.base_change hd U
  let f := fun s ↦ concatenate (η s) (h (U.symm (concatenate s (η s))))
  let s := fun t ↦ fstCoord j 1 (U (b t))
  obtain ⟨K, hK⟩ := hlip
  obtain ⟨L, hL⟩ := hL
  have hid : LipschitzWith 1 (fun z : Point j ↦ z) := by intro a b; simp
  have hbase := GraphLift.cat_lip hid hL
  have hf : ∃ C, LipschitzWith C f :=
    ⟨_, GraphLift.cat_lip hL (hK.comp (U.symm.isometry.lipschitzWith.comp hbase))⟩
  apply hlo.apply_split (Nat.lt_succ_self j) (hd.trans (Nat.add_assoc _ _ _))
    (R.trans V) f s _ (GraphLift.lift_def U hh hη) hf
  intro t ht
  have hr := GraphLift.regroup (hV _ _ _ (hcoord t ht))
  change SplitCoords (V (R (x t))) (s t)
    (concatenate (η (s t)) (h (u (b t))) +
      concatenate (last j 1 (U (b t)) - η (s t)) (w t + (h (b t) - h (u (b t)))))
  rw [GraphLift.cat_add, add_comm (η (s t)), sub_add_cancel, add_comm (h (u (b t))),
    add_assoc, sub_add_cancel, add_comm (w t)]
  exact hr

#print axioms GraphLift.lift_def
#print axioms LowerDirections.apply_split
#print axioms graph_lift_direction

end DefinableGradient
