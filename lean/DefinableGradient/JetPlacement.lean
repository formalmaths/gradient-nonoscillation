module

public import DefinableGradient.JetParameters

/-! # Definability of the open energy domain -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ProfileJet
open Matrix OMinimal Formula Minimum WithLp

variable (C : Disk)

/-- Lemma 3.15(i) (lem:disk-jet), definability of Y before imposing
the simple-root and singleton conditions. -/
theorem placement_test {n : ℕ} {x : Point n → Point (size C)} {q : Point n → Point (dim C.m C.k)}
    (hn : 0 < n) (hx : Tuple x) (hq : Tuple q) :
    Test C.S (fun t ↦ x t ∈ domain C ∧ q t = placement C (decode (x t))) := by
  obtain ⟨hy,hr,_,hz,hu⟩ := blocks (m := C.m) (k := C.k.val) hx
  let d := (dim C.m C.k).val
  let a := d * C.k.val
  let u := fun t ↦ (decode (x t)).2.2.2.2
  let z := fun t ↦ (decode (x t)).2.2.2.1
  let r := fun t ↦ (decode (x t)).2.1
  have hd := (dim C.m C.k).pos
  have hP := (Barrier.NoReturn.position C.toNormal).2
  have htest : Test C.S (fun t ↦ ∃ p : Point d, (u t ∈ C.U ∧ p = C.P (u t)) ∧
      ∃ N : Point a, (u t ∈ C.U ∧ N = flatten (C.N (u t))) ∧
        q t = p + r t • toEuclideanLin (unflat d C.k.val N) (z t)) := by
    apply exists_point hn hd
    have h₁ := Nat.add_pos_left hn d
    apply (graph hP h₁ C.positiveDim (hu.lift d) (second _ d)).conj
    apply exists_point h₁ (Nat.mul_pos hd C.k.pos)
    have h₂ := Nat.add_pos_left h₁ a
    apply (graph C.frame.2 h₂ C.positiveDim ((hu.lift d).lift a) (second _ a)).conj
    apply ((hq.lift d).lift a).eq _ C.S
    have h := action_terms (a := d) (b := C.k.val) (second (n+d) a) ((hz.lift d).lift a)
    exact fun i ↦ (((second n d).lift a) i).add (((hr.lift d).lift a).mul (h i))
  apply iff_test (((hy.mem hn C.positiveDim C.base.2).conj
    ((Formula.const 0).lt hr C.S)).conj htest)
  intro t
  constructor
  · rintro ⟨⟨hy',hr'⟩,_,⟨hu',rfl⟩,_,⟨_,rfl⟩,he⟩
    rw [unflat_flatten] at he
    refine ⟨?_,he⟩
    change decode (x t) ∈ C.𝓥
    rw [C.jetDomain]
    exact ⟨hy',hr',mem_univ _,mem_univ _,hu'⟩
  · rintro ⟨ht,he⟩
    change decode (x t) ∈ C.𝓥 at ht
    rw [C.jetDomain] at ht
    exact ⟨⟨ht.1,ht.2.1⟩,_,⟨ht.2.2.2.2,rfl⟩,_,⟨ht.2.2.2.2,rfl⟩,
      by rw [unflat_flatten]; exact he⟩

/-- Lemma 3.15 (lem:disk-jet), the full open domain of f in coordinates. -/
abbrev profileDomain := (coordinates C.m C.k.val) ⁻¹' (C.𝓥 ∩ placement C ⁻¹' C.Ω)

/-- Lemma 3.15(i) (lem:disk-jet), definability of the preimage of Ω. -/
theorem profile_domain_def : C.S.DefSet (profileDomain C) := by
  have hn : 0 < size C := Nat.add_pos_left C.positiveDim _
  have hd := (dim C.m C.k).pos
  let d := (dim C.m C.k).val
  have he : Test C.S (fun x ↦ ∃ q : Point d, (x ∈ domain C ∧ q = placement C (decode x)) ∧
      q ∈ C.Ω) := by
    apply exists_point hn hd
    have h := Nat.add_pos_left hn d
    exact (placement_test C h (first _ _) (second _ _)).conj
      ((second _ d).mem h hd C.flow.definableDomain)
  apply iff_test he
  intro x
  exact ⟨by rintro ⟨_,⟨hx,rfl⟩,hm⟩; exact ⟨hx,hm⟩,fun h ↦ ⟨_,⟨h.1,rfl⟩,h.2⟩⟩

#print axioms placement_test
#print axioms profileDomain
#print axioms profile_domain_def

end DefinableGradient.NormalChart.ProfileJet
