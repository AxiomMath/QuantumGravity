import QG.Scalar.Measurements.Stations.Pulses.StationMomentCore
import QG.Canonical.StationFlags
import Mathlib.Tactic.Module

/-! The canonical commutator on the algebraic joint number core. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationFlags

set_option autoImplicit false

variable {ι : Type} {H K : Hilbert}

private theorem stationMomentCCR_two {V : (ι → ℕ) → K.E → H.E}
    {R : ι × Bool → Module.End ℂ H.E} (h : StationMomentLadder V R)
    (i j : ι) (s t : Bool) (n : ι → ℕ) (v : K.E) :
    R (i,s) (R (j,t) (V n v)) =
      let up := changeNumber n j (n j+1)
      let down := changeNumber n j (n j-1)
      (stationMomentStep t (n j) true * stationMomentStep s (up i) true) •
          V (changeNumber up i (up i+1)) v +
        (stationMomentStep t (n j) true * stationMomentStep s (up i) false) •
          V (changeNumber up i (up i-1)) v +
        ((stationMomentStep t (n j) false * stationMomentStep s (down i) true) •
          V (changeNumber down i (down i+1)) v +
        (stationMomentStep t (n j) false * stationMomentStep s (down i) false) •
          V (changeNumber down i (down i-1)) v) := by
  dsimp only
  rw [h j t n v, map_add, map_smul, map_smul, h i s, h i s]
  simp only [smul_add, smul_smul]

private theorem stationMomentCCR_distinct {V : (ι → ℕ) → K.E → H.E}
    {R : ι × Bool → Module.End ℂ H.E} (h : StationMomentLadder V R)
    {i j : ι} (hij : i ≠ j) (s t : Bool) (n : ι → ℕ) (v : K.E) :
    R (i,s) (R (j,t) (V n v)) = R (j,t) (R (i,s) (V n v)) := by
  have hi (k : ℕ) : changeNumber n j k i = n i :=
    @Function.update_of_ne ι (fun _ => ℕ) (Classical.decEq ι) i j hij k n
  have hj (k : ℕ) : changeNumber n i k j = n j :=
    @Function.update_of_ne ι (fun _ => ℕ) (Classical.decEq ι) j i hij.symm k n
  have hcomm (k l : ℕ) :
      changeNumber (changeNumber n i k) j l = changeNumber (changeNumber n j l) i k :=
    @Function.update_comm ι (Classical.decEq ι) (fun _ => ℕ) i j hij k l n
  rw [stationMomentCCR_two h i j s t n v, stationMomentCCR_two h j i t s n v]
  simp only [hi, hj, hcomm]
  module

private theorem stationMomentCCR_same {V : (ι → ℕ) → K.E → H.E}
    {R : ι × Bool → Module.End ℂ H.E} (h : StationMomentLadder V R)
    (i : ι) (n : ι → ℕ) (v : K.E) :
    R (i,false) (R (i,true) (V n v)) - R (i,true) (R (i,false) (V n v)) =
      (2*Complex.I) • V n v := by
  rw [stationMomentCCR_two h i i false true n v, stationMomentCCR_two h i i true false n v]
  simp only [changeNumber, Function.update_self, Function.update_idem, Nat.add_sub_cancel,
    Function.update_eq_self]
  by_cases hn : n i = 0
  · simp [stationMomentStep, hn]
    module
  · have hrestore : n i - 1 + 1 = n i := by omega
    have hcast : ((n i - 1 : ℕ) : ℝ) + 1 = (n i : ℝ) := by
      rw [Nat.cast_sub (show 1 ≤ n i by omega), Nat.cast_one, sub_add_cancel]
    have hupSq : (Real.sqrt ((n i : ℝ)+1) : ℂ)^2 = (n i : ℂ)+1 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
        Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
    have hdownSq : (Real.sqrt (n i : ℝ) : ℂ)^2 = (n i : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
    simp only [hrestore, Function.update_eq_self, stationMomentStep, ite_true,
      ite_eq_right Bool.false_ne_true, one_mul, Nat.cast_add, Nat.cast_one, hcast]
    match_scalars <;> ring_nf
    simp only [add_comm (1 : ℝ) (n i : ℝ), hupSq, hdownSq]
    ring

private theorem stationMomentCCR_column {V : (ι → ℕ) → K.E → H.E}
    {R : ι × Bool → Module.End ℂ H.E} (h : StationMomentLadder V R)
    (i j : ι × Bool) (n : ι → ℕ) (v : K.E) :
    R i (R j (V n v)) - R j (R i (V n v)) =
      (2*Complex.I*(symplecticMatrix ι i j : ℂ)) • V n v := by
  obtain ⟨i, s⟩ := i
  obtain ⟨j, t⟩ := j
  by_cases hij : i = j
  · subst j
    cases s <;> cases t
    · simp [symplecticMatrix]
    · simpa [symplecticMatrix] using stationMomentCCR_same h i n v
    · have hneg := congrArg Neg.neg (stationMomentCCR_same h i n v)
      simpa [symplecticMatrix, neg_smul, neg_sub] using hneg
    · simp [symplecticMatrix]
  · rw [stationMomentCCR_distinct h hij s t n v]
    simp [symplecticMatrix, hij]

theorem stationMomentCCR {V : (ι → ℕ) → K.E → H.E} {R : ι × Bool → Module.End ℂ H.E}
    (h : StationMomentLadder V R) (i j : ι × Bool) (v : H.E) (hv : v ∈ stationMomentCore V) :
    R i (R j v) - R j (R i v) = (2*Complex.I*(symplecticMatrix ι i j : ℂ)) • v := by
  let D : Module.End ℂ H.E := R i * R j - R j * R i -
    (2*Complex.I*(symplecticMatrix ι i j : ℂ)) • (1 : Module.End ℂ H.E)
  have hcore : stationMomentCore V ≤ D.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨n, z⟩, rfl⟩
    change D (V n z) = 0
    simpa only [D, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_eq_zero] using stationMomentCCR_column h i j n z
  have hz : D v = 0 := hcore hv
  simpa only [D, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    Module.End.one_apply, sub_eq_zero] using hz

end QG.Scalar.Measurements.Stations
