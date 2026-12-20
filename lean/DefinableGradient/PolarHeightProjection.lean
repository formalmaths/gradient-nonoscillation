module

public import DefinableGradient.PolarHeightVelocityDomain

/-! # The graph of the physical polar projection -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Height
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open FrameRows ExteriorOrder

variable (C : Excursions.Data) {t : ℝ} {y : Point C.m}

open FrameCalc FrameSmooth
variable {Ξ : Mat C.k} {S : Matrix (Fin C.k) (Fin C.m) ℝ}

variable {E : Set (Point (C.m + 1))} {τ : ℝ}

variable {φ : ℝ → Point (C.m + 1)}

variable {p : ℕ+} {l : Point (C.m + 1) → Point p}

/-- Theorem 4.8 (nri:polar, eq:polar-sign). Invert the chart and
test the squared normal norm. The positive component of E fixes the sign. -/
theorem projection_def (hE : E ∈ family C) :
    C.S.DefSet (region C E) ∧ C.S.DefMap (region C E) (projection C) := by
  let d := (dim C.m C.k).val
  let q := C.m + 1
  let x := fstCoord d q
  let y := last d q
  have hd : 0 < d := (dim C.m C.k).pos
  have hq : 0 < q := Nat.succ_pos _
  have hn := Nat.add_pos_left hd q
  have h : Test C.S (fun t ↦ x t ∈ C.Ω ∧ y t ∈ E ∧ ∃ z : Point d,
      (z ∈ Barrier.NoReturn.chartTube C.toNormal ∧ x t = Barrier.NoReturn.chartMap C.toNormal z) ∧
      fstCoord C.m 1 (y t) = fstCoord C.m C.k.val z ∧
      (y t (Fin.last C.m))^2 = ‖last C.m C.k.val z‖^2) := by
    refine ((first d q).mem hn hd C.flow.definableDomain).conj
      (((second d q).mem hn hq hE.1.2.1).conj ?_)
    apply exists_point hn hd
    have ht := Nat.add_pos_left hn d
    have hb : Tuple (fun u ↦ fstCoord C.m 1 (y (fstCoord (d+q) d u))) :=
      fun i ↦ (second d q).lift d (i.castAdd 1)
    have hu : Tuple (fun u ↦ fstCoord C.m C.k.val (last (d+q) d u)) :=
      fun i ↦ second (d+q) d (i.castAdd C.k.val)
    have hv : Tuple (fun u ↦ last C.m C.k.val (last (d+q) d u)) :=
      fun i ↦ second (d+q) d (i.natAdd C.m)
    exact (graph (Barrier.NoReturn.chart C.toNormal).2 ht hd (second _ d)
      ((first d q).lift d)).conj ((hb.eq hu C.S).conj
        ((((second d q).lift d) (Fin.last C.m)).sq.eq hv.sq C.S))
  have hm : C.S.DefMap (region C E) (projection C) := by
    apply map_of_test
    apply iff_test h
    intro t
    constructor
    · rintro ⟨ho,he,z,⟨hz,hx⟩,hb,hr⟩
      have hp := C.chart.2.2.1 hz
      have hi : C.invΦ (x t) = unpack C.m C.k.val z := by
        rw [hx]
        exact C.chart.2.2.2.2.1 hz
      have hs : y t (Fin.last C.m) = ‖last C.m C.k.val z‖ :=
        (sq_eq_sq₀ (show 0 ≤ y t (Fin.last C.m) from (hE.1.1 he).2.le) (norm_nonneg _)).mp hr
      have hy : y t = projection C (x t) := by
        rw [projection,hi]
        have hh : concatenate (fstCoord C.m 1 (y t)) (singletonCoord (y t (Fin.last C.m))) =
            y t := (splitHomeo C.m).apply_symm_apply _
        rw [hb,hs] at hh
        exact hh.symm
      exact ⟨⟨ho,show x t ∈ C.V by rw [hx]; exact hp,
        show projection C (x t) ∈ E by rw [← hy]; exact he⟩,hy⟩
    rintro ⟨⟨ho,hv,he⟩,hy⟩
    change y t = projection C (x t) at hy
    change x t ∈ C.V at hv
    refine ⟨ho,by rw [hy]; exact he,joint (C.invΦ (x t)),⟨?_,?_⟩,?_,?_⟩
    · change unpack C.m C.k.val (joint (C.invΦ (x t))) ∈ C.T
      rw [joint,unpack_cat]
      exact C.chart.2.2.2.1 hv
    · rw [Barrier.NoReturn.chartMap,Function.comp_apply,joint,unpack_cat]
      exact (C.chart.2.2.2.2.2 hv).symm
    · rw [hy,projection,joint,fstCoord_concat,fstCoord_concat]
    rw [hy,projection,joint,last_concat]
    exact congrArg (fun a : ℝ ↦ a^2) (Fin.append_right _ _ (0 : Fin 1))
  have hD := C.S.project (n := d) (m := q) hm
  simp only [image_image,fstCoord_concat] at hD
  change C.S.DefSet (id '' region C E) at hD
  rw [image_id] at hD
  exact ⟨hD,hm⟩

#print axioms projection_def

end DefinableGradient.Polar.Height
