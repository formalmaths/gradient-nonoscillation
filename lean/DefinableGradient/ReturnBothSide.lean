module

public import DefinableGradient.ReturnBothGraph
public import DefinableGradient.EnergyBandsMaps
public import DefinableGradient.ScalarVelocity

/-! # Definability of the two side sets -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.Both
open OMinimal Formula Minimum NormalChart Time Excursions

open Levels.Choice
variable {m : ℕ} {S : OMinimal} {W : Set (Point m)}
  {O : Set (Point (m + 1))} {I : Point (m + 1) → Set ℝ}
  {ζ : Point m × ℝ → Point (m + 1)} {E : Point m → ℝ}

local notation "H₀" => Icc (1 / 2 : ℝ) 1

/-- Lemma 6.2 (nri:legs, eq:return-side). Membership in the encoded
product uses exactly the original two coordinates. -/
theorem pair_mem {A : Set (Point m × ℝ)} (z : Point m × ℝ) :
    Cap.pair z ∈ Cap.pair '' A ↔ z ∈ A := by
  constructor
  · rintro ⟨w,hw,h⟩
    have he := congrArg readPair h
    rw [read_pair,read_pair] at he
    exact he ▸ hw
  · exact mem_image_of_mem _

/-- Lemma 6.2 (nri:legs, eq:return-side). Project the graphs of ζ and
the comparison energy, together with the component incidence set and
the strict signed inequality. This includes a zero-dimensional base. -/
theorem side_def (hI : DefProduct S {p : Point (m + 1) × ℝ | p.1 ∈ O ∧ p.2 ∈ I p.1})
    (hζ : Cap.DefGraph S (W ×ˢ H₀) ζ) (ε : ℝ) (hE : S.DefScalar W E) :
    DefProduct S (side W O ζ I ε E) ∧ side W O ζ I ε E ⊆ W ×ˢ H₀ := by
  refine ⟨?_,fun _ h ↦ h.1⟩
  let n := m + 1
  have hn : 0 < n := Nat.succ_pos m
  have ht : Test S (fun x : Point n ↦ ∃ (q : Point n) (e b : ℝ),
      (x ∈ Cap.pair '' (W ×ˢ H₀) ∧ q = (ζ ∘ readPair) x) ∧
      Cap.pair (q,e) ∈ Cap.pair '' {p : Point n × ℝ | p.1 ∈ O ∧ p.2 ∈ I p.1} ∧
      (fstCoord m 1 x ∈ W ∧ b = E (fstCoord m 1 x)) ∧ ε * (e - b) < 0) := by
    apply exists_point hn hn
    apply exists_real (Nat.add_pos_right n hn)
    apply exists_real (Nat.succ_pos _)
    have hN := Nat.succ_pos (n + n + 1)
    have hx := ((first n n).lift 1).lift 1
    have hq := ((second n n).lift 1).lift 1
    have he := (second (n+n) 1 0).lift 1
    have hb := second (n+n+1) 1 0
    have hy : Tuple (fun t ↦ fstCoord m 1 (fstCoord n n (fstCoord (n+n) 1
        (fstCoord (n+n+1) 1 t)))) := fun j ↦ hx (j.castAdd 1)
    exact (graph (Levels.EnergyBands.graph_iff.mp hζ) hN hn hx hq).conj
      (((hq.cat he.single).mem hN (Nat.succ_pos _) hI).conj
        ((ScalarCounts.value_test hN hE hy hb).conj
          (((Formula.const ε).mul (he.sub hb)).lt (Formula.const 0) S)))
  apply iff_test ht
  intro x
  constructor
  · rintro ⟨q,e,b,⟨⟨p,hp,rfl⟩,rfl⟩,he,⟨_,rfl⟩,hlt⟩
    rw [pair_mem,Function.comp_apply,read_pair] at he
    simp only [Cap.pair,fstCoord_concat] at hlt
    exact ⟨p,⟨hp,he.1,e,he.2,hlt⟩,rfl⟩
  · rintro ⟨p,⟨hp,ho,e,he,hlt⟩,rfl⟩
    refine ⟨ζ p,e,E p.1,⟨mem_image_of_mem _ hp,?_⟩,(pair_mem _).mpr ⟨ho,he⟩,?_,hlt⟩
    · rw [Function.comp_apply,read_pair]
    · rw [Cap.pair,fstCoord_concat]
      exact ⟨hp.1,rfl⟩

#print axioms pair_mem
#print axioms side_def

end DefinableGradient.Return.Both
