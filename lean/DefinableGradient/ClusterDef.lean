module

public import DefinableGradient.ClusterData
public import DefinableGradient.BoundedChoice
public import DefinableGradient.GradientDef

/-! # Definability of the bounded potential and the level infima -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Cluster
open Formula Minimum OMinimal
variable {S : OMinimal} {n : ℕ+} {k : ℕ} {D : Set (Point n)} {G : Point n → ℝ} {ℓ : ℝ}

/-- Lemma 7.2 (lem:open-cluster), graph of the compression used also in 7.1. -/
theorem compression_test (hk : 0 < k) {v y : Point k → ℝ} (hv : Term v) (hy : Term y)
    (S : OMinimal) : Test S (fun w ↦ y w = v w / Real.sqrt (1 + v w ^ 2)) := by
  let P := fun (w : Point k) (r : ℝ) ↦
    0 < r ∧ 1 + v w ^ 2 = r ^ 2 ∧ y w * r = v w
  have hr := second k 1 0
  have hp : Test S (fun w ↦ ∃ r, P w r) :=
    exists_real hk (P := P) (((Formula.const 0).lt hr S).conj
      ((((Formula.const 1).add (hv.lift 1).sq).eq hr.sq S).conj
      (((hy.lift 1).mul hr).eq (hv.lift 1) S)))
  apply iff_test hp
  intro w
  have h : 0 < 1 + v w ^ 2 := by positivity
  have hrp := Real.sqrt_pos_of_pos h
  rw [eq_div_iff hrp.ne']
  constructor
  · rintro ⟨r, hr', he, hy'⟩
    rwa [(Real.sqrt_eq_iff_eq_sq h.le hr'.le).mpr he]
  · exact fun he ↦ ⟨_, hrp, (Real.sq_sqrt h.le).symm, he⟩

/-- Lemma 7.2 (lem:open-cluster), eq:cluster-potential on D. -/
theorem H_def {F : Point n → ℝ} (hf : S.DefScalar D F) : S.DefScalar D (H F) := by
  apply scalar_of_test
  let x := fstCoord n.val 1
  let y := fun t ↦ last n.val 1 t 0
  have hk := Nat.succ_pos (n.val + 1)
  let P := fun t v ↦ (x t ∈ D ∧ v = F (x t)) ∧ y t = v / Real.sqrt (1 + v ^ 2)
  have h : Test S (fun t ↦ ∃ v, P t v) :=
    exists_real (Nat.succ_pos _) (P := P)
      ((scalar hf hk n.pos ((first _ _).lift 1) (second _ 1 0)).conj
       (compression_test hk (second _ 1 0) ((second _ 1 0).lift 1) S))
  apply iff_test h
  intro w
  constructor
  · rintro ⟨_, ⟨hx, rfl⟩, hy⟩
    exact ⟨hx, hy⟩
  · exact fun ⟨hx, hy⟩ ↦ ⟨_, ⟨hx, rfl⟩, hy⟩

/-- Lemma 7.2 (lem:open-cluster), the norm of a restricted definable vector field. -/
theorem norm_test {g : Point n → Point n} (hg : S.DefMap D g) (hk : 0 < k)
    {x : Point k → Point n} {r : Point k → ℝ} (hx : Tuple x) (hr : Term r) :
    Test S (fun w ↦ x w ∈ D ∧ r w = ‖g (x w)‖) := by
  let P := fun w (v : Point n) ↦ (x w ∈ D ∧ v = g (x w)) ∧ 0 ≤ r w ∧ r w ^ 2 = ‖v‖ ^ 2
  have h : Test S (fun w ↦ ∃ v, P w v) :=
    exists_point hk n.pos (P := P)
      ((graph hg (Nat.add_pos_left hk _) n.pos (hx.lift n.val) (second _ _)).conj
        (((Formula.const 0).le (hr.lift n.val) S).conj
          ((hr.lift n.val).sq.eq (second _ _).sq S)))
  apply iff_test h
  intro w
  constructor
  · rintro ⟨_, ⟨hx', rfl⟩, hp, hs⟩
    exact ⟨hx', (sq_eq_sq₀ hp (norm_nonneg _)).mp hs⟩
  · rintro ⟨hx', he⟩
    exact ⟨_, ⟨hx', rfl⟩, he.symm ▸ norm_nonneg _, congrArg (· ^ 2) he⟩

/-- Lemma 7.2 (lem:open-cluster), levels E and the set of positive level offsets. -/
def E (D : Set (Point n)) (G : Point n → ℝ) (ℓ u : ℝ) := {x ∈ D | G x = ℓ + u}

def A (D : Set (Point n)) (G : Point n → ℝ) (ℓ : ℝ) :=
  {u ∈ Ioo (0 : ℝ) 1 | (E D G ℓ u).Nonempty}

theorem level_family (hg : S.DefScalar D G) (ℓ : ℝ) : Family S (E D G ℓ) := by
  intro k hk u y hu hy
  apply iff_test (scalar hg hk n.pos hy ((Formula.const ℓ).add hu))
  exact fun _ ↦ and_congr_right fun _ ↦ eq_comm

theorem A_test (hg : S.DefScalar D G) (ℓ : ℝ) (hk : 0 < k)
    {u : Point k → ℝ} (hu : Term u) : Test S (fun w ↦ u w ∈ A D G ℓ) := by
  apply (hu.inSet S (convex_Ioo _ _)).conj
  exact exists_point hk n.pos (P := fun w y ↦ y ∈ E D G ℓ (u w))
    (level_family hg ℓ (Nat.add_pos_left hk _) (hu.lift n.val) (second _ _))

theorem levels_finite (hg : S.DefScalar D G) (ℓ : ℝ) : FiniteConvexUnion (A D G ℓ) :=
  S.line ((S.defSet_pos one_pos _).mp (A_test hg ℓ one_pos (coord 0)))

/-- Lemma 7.2 (lem:open-cluster), gradient norm values on one level. -/
def norms (D : Set (Point n)) (G : Point n → ℝ) (ℓ u : ℝ) :=
  (fun x ↦ ‖gradient G x‖) '' E D G ℓ u

def m (D : Set (Point n)) (G : Point n → ℝ) (ℓ u : ℝ) := sInf (norms D G ℓ u)

theorem norms_test (hg : S.DefScalar D G) (hd : S.DefMap D (gradient G)) (ℓ : ℝ)
    (hk : 0 < k) {u r : Point k → ℝ} (hu : Term u) (hr : Term r) :
    Test S (fun w ↦ r w ∈ norms D G ℓ (u w)) := by
  apply exists_point hk n.pos (P := fun w x ↦ x ∈ E D G ℓ (u w) ∧ ‖gradient G x‖ = r w)
  have hk' := Nat.add_pos_left hk n.val
  apply iff_test ((level_family hg ℓ hk' (hu.lift n.val) (second _ _)).conj
    (norm_test hd hk' (second _ _) (hr.lift n.val)))
  intro w
  exact ⟨fun h ↦ ⟨h.1, h.2.2.symm⟩, fun h ↦ ⟨h.1, h.1.1, h.2.symm⟩⟩

theorem norms_glb {u : ℝ} (hu : u ∈ A D G ℓ) :
    IsGLB (norms D G ℓ u) (m D G ℓ u) := by
  refine isGLB_csInf (hu.2.image _) ⟨0, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  exact norm_nonneg _

theorem m_test (hg : S.DefScalar D G) (hd : S.DefMap D (gradient G)) (ℓ : ℝ)
    (hk : 0 < k) {u r : Point k → ℝ} (hu : Term u) (hr : Term r) :
    Test S (fun w ↦ u w ∈ A D G ℓ ∧ r w = m D G ℓ (u w)) := by
  have h : Test S (fun w ↦ IsGLB (norms D G ℓ (u w)) (r w)) := by
    apply glb_test (B := fun w ↦ norms D G ℓ (u w)) _ hk (identity k) hr
    intro j hj f t hf ht
    exact norms_test hg hd ℓ hj (hu.comp hf) ht
  apply iff_test ((A_test hg ℓ hk hu).conj h)
  intro w
  apply and_congr_right
  intro hw
  exact ⟨fun hh ↦ hh.unique (norms_glb hw), fun e ↦ e.symm ▸ norms_glb hw⟩

#print axioms H_def
#print axioms levels_finite
#print axioms m_test

end DefinableGradient.Cluster
