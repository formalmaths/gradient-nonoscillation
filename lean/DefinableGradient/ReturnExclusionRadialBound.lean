module

public import DefinableGradient.ReturnExclusionRadialTest
public import DefinableGradient.ReturnExclusionSmoothDomain

/-! # The simultaneous count over all caps, root parameters, energies and labels -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Levels Cover


open Bands Levels.Choice

variable (D : CapData) {S : AtlasInput D → ℝ}
local notation "κ" => D.C.k.val
local notation "μ" => D.C.m

/-- Proposition 6.8 (prop:return, eq:return-radial-count). Apply
uniform finiteness to the isolated members of the definable family
with all parameters (ν,π,E,s) varying jointly. No regularity of the
unique-root placement is needed. -/
theorem radial_count (hS : AtlasGraph D (singletonCoord ∘ S)) :
    ∃ n : ℕ+, ∀ ν ∈ D.parameters, ∀ π ∈ rootParameters D.C, ∀ E s : ℝ,
      (iso {R ∈ radialDomain D S ν π E | S (ν, rootPoint D.C π R, E) = s}).encard ≤ n.val := by
  let a := κ + 1
  let b := μ + 1 + μ
  let m := a + b + (1 + 1)
  let ν := fun t : Point m ↦ readPair (fstCoord a b (fstCoord (a+b) (1+1) t))
  let v := fun t : Point m ↦ last a b (fstCoord (a+b) (1+1) t)
  let π := fun t : Point m ↦ ((readPair (fstCoord (μ+1) μ (v t))).1,
    (readPair (fstCoord (μ+1) μ (v t))).2,last (μ+1) μ (v t))
  let e := fun t : Point m ↦ readPair (last (a+b) (1+1) t)
  let B := fun t : Point m ↦ {R : ℝ | ν t ∈ D.parameters ∧ π t ∈ rootParameters D.C ∧
    R ∈ radialDomain D S (ν t) (π t) ((e t).1 0) ∧
    S (ν t,rootPoint D.C (π t) R,(e t).1 0) = (e t).2}
  have h : ScalarFamily D.C.S B := by
    have u := first m 1
    have w : Tuple (fun t ↦ (ν (fstCoord m 1 t)).1) :=
      fun i ↦ u (((i.castAdd 1).castAdd b).castAdd (1+1))
    have c : Term (fun t ↦ (ν (fstCoord m 1 t)).2) :=
      u ((((0 : Fin 1).natAdd κ).castAdd b).castAdd (1+1))
    have r : Tuple (fun t ↦ v (fstCoord m 1 t)) :=
      fun i ↦ u ((i.natAdd a).castAdd (1+1))
    have x : Tuple (fun t ↦ (π (fstCoord m 1 t)).1) := fun i ↦ r ((i.castAdd 1).castAdd μ)
    have h' : Term (fun t ↦ (π (fstCoord m 1 t)).2.1) :=
      r (((0 : Fin 1).natAdd μ).castAdd μ)
    have p : Tuple (fun t ↦ (π (fstCoord m 1 t)).2.2) := fun i ↦ r (i.natAdd (μ+1))
    have E : Term (fun t ↦ (e (fstCoord m 1 t)).1 0) :=
      u (((0 : Fin 1).castAdd 1).natAdd (a+b))
    have s : Term (fun t ↦ (e (fstCoord m 1 t)).2) :=
      u (((0 : Fin 1).natAdd 1).natAdd (a+b))
    exact radial_test D hS (smoothSlice_def D hS) (Nat.succ_pos _) w c x h' p E s
      (coord (Fin.last m))
  obtain ⟨n,hn⟩ := iso_uniform h
  refine ⟨n,?_⟩
  intro η hη q hq E s
  let t : Point m := concatenate (concatenate (Cap.pair η)
    (concatenate (Cap.pair (q.1,q.2.1)) q.2.2)) (Cap.pair (singletonCoord E,s))
  have hν : ν t = η := by simp only [ν,t,fstCoord_concat,read_pair]
  have hπ : π t = q := by simp only [π,v,t,fstCoord_concat,last_concat,read_pair]
  have he : e t = (singletonCoord E,s) := by simp only [e,t,last_concat,read_pair]
  have hb : B t = {R ∈ radialDomain D S η q E | S (η,rootPoint D.C q R,E) = s} := by
    simp only [B,hν,hπ,he,hη,hq,true_and]
    rfl
  rw [← hb]
  exact hn t

#print axioms radial_count

end DefinableGradient.Polar.Exclusion
