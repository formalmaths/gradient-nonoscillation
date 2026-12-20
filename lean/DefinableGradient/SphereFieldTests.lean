module

public import DefinableGradient.SphereFieldDomain

/-! # Definable polar substitution and potential -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {n : ℕ} {u : Point n → Point (C.m + 1)} {z : Point n → Point C.k}
  {p : Point (C.m + 1) × Point C.k}

/-- Lemma 4.7 (lem:sphere-field, it:sphere-data). Test the product
graph in the order ((y,z),w) used in Setting 4.6. -/
theorem on_product {m k d : ℕ} {S : OMinimal} {A : Set (Point m × Point k)}
    {f : Point m × Point k → Point d} (hm : 0 < m)
    (h : ∀ {n}, 0 < n → ∀ {u : Point n → Point m} {z : Point n → Point k}
      {w : Point n → Point d}, Tuple u → Tuple z → Tuple w →
      Test S (fun x ↦ (u x, z x) ∈ A ∧ w x = f (u x, z x))) :
    OnProduct S A f := by
  let y := fun t : Point (m + k + d) ↦ fstCoord m k (fstCoord (m + k) d t)
  let v := fun t : Point (m + k + d) ↦ last m k (fstCoord (m + k) d t)
  have hy : Tuple y := (first m k).lift d
  have hv : Tuple v := (second m k).lift d
  apply iff_test (h (Nat.add_pos_left (Nat.add_pos_left hm _) _) hy hv (second _ d))
  intro t
  constructor
  · rintro ⟨ha,he⟩
    refine ⟨(y t,v t),ha,?_⟩
    change concatenate (concatenate (y t) (v t)) (f (y t,v t)) = t
    rw [← he]
    unfold y v
    rw [split_coords,split_coords]
  rintro ⟨⟨b,c⟩,hbc,rfl⟩
  simp only [y,v,fstCoord_concat,last_concat,hbc,and_self]

/-- Lemma 4.7 (lem:sphere-field, it:sphere-data). Polynomial
substitution of the scaled normal variable. -/
theorem scaled_term (hu : Tuple u) (hz : Tuple z) : Tuple (fun x ↦ scaled C (u x, z x)) := by
  have hb : Tuple (fun x ↦ fstCoord C.m 1 (u x)) := fun i ↦ hu (i.castAdd 1)
  have hv : Tuple (fun x ↦ u x (Fin.last C.m) • z x) :=
    fun i ↦ (hu (Fin.last C.m)).mul (hz i)
  exact hb.cat hv

/-- Lemma 4.7 (lem:sphere-field, it:sphere-data). Test the domain
and its restriction to the sphere. -/
theorem disk_test (hn : 0 < n) (hu : Tuple u) (hz : Tuple z) :
    Test C.S (fun x ↦ (u x, z x) ∈ disk C) ∧ Test C.S (fun x ↦ (u x, z x) ∈ sphere C) := by
  have h : Test C.S (fun x ↦ (u x, z x) ∈ disk C) :=
    iff_test ((hu.mem hn (Nat.succ_pos _) (PolarTests.domain_data C).2).conj
      ((scaled_term C hu hz).mem hn (dim C.m C.k).pos (physical_data C).2.1))
      (fun x ↦ (mem_disk C (p := (u x, z x))).symm)
  refine ⟨h,h.conj ?_⟩
  apply iff_test ((ProfileJet.inner_term hz hz).eq (Formula.const 1) C.S)
  intro x
  rw [real_inner_self_eq_norm_sq]
  exact sq_eq_one_iff.trans (or_iff_left (by linarith [norm_nonneg (z x)]))

/-- Lemma 4.7 (lem:sphere-field, it:sphere-data). D and the graph of
the pulled back potential are definable. -/
theorem potential_def :
    C.S.DefSet ((fun p ↦ concatenate p.1 p.2) '' disk C) ∧
    OnProduct C.S (disk C) (singletonCoord ∘ L.f) := by
  constructor
  · apply iff_test (disk_test C (Nat.add_pos_left (Nat.succ_pos _) _)
      (first _ _) (second _ _)).1
    intro x
    constructor
    · exact fun h ↦ ⟨_,h,split_coords x⟩
    rintro ⟨⟨b,v⟩,h,rfl⟩
    simpa only [fstCoord_concat,last_concat] using h
  apply on_product (Nat.succ_pos _)
  intro n hn u z w hu hz hw
  have hd := (dim C.m C.k).pos
  have hf := RankAux.compose_def hd (physical_data C).2.2.2 C.flow.definableF (fun _ h ↦ h.2)
  apply iff_test (((disk_test C hn hu hz).1).conj (graph hf hn hd (scaled_term C hu hz) hw))
  intro x
  apply and_congr_right
  intro hx
  refine (and_iff_right ((mem_disk C).mp hx).2).trans ?_
  have he : L.f (u x, z x) = C.F (C.Φ (unpack C.m C.k.val (scaled C (u x, z x)))) := by
    rw [L.potential _ hx,L.radius _ hx.1,scaled,unpack_cat]
  change _ ↔ w x = singletonCoord (L.f (u x, z x))
  rw [he]
  rfl

#print axioms on_product
#print axioms scaled_term
#print axioms disk_test
#print axioms potential_def

end DefinableGradient.Polar.Comparison
