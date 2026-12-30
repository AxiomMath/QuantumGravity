import QG.Scalar.Measurements.NullFaces.Operators.FaceStepEnergy
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Function.Floor

/-! A dyadic symbol anchored at the original one-body cutoff, and its native entry cut. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson

/-- Round positive energy up to the next dyadic edge, with the cutoff (R) itself an edge. -/
def faceDyadicRound (R x : ℝ) : ℝ :=
  if 0 < x then R * (2 : ℝ) ^ ⌈Real.logb 2 (x / R)⌉ else 0

theorem faceDyadicRound_measurable (R : ℝ) : Measurable (faceDyadicRound R) := by
  have hLog : Measurable (fun x : ℝ => Real.logb 2 (x / R)) :=
    (Real.measurable_log.div_const _).comp (measurable_id.div_const R)
  exact Measurable.ite measurableSet_Ioi
    ((measurable_of_countable (fun m : ℤ => R * (2 : ℝ) ^ m)).comp (Int.measurable_ceil.comp hLog))
    measurable_const

theorem faceDyadicRound_band {R x : ℝ} (hR : 0 < R) (m : ℤ)
    (hx : x ∈ Set.Ioc (R * (2 : ℝ) ^ (m - 1)) (R * (2 : ℝ) ^ m)) :
    faceDyadicRound R x = R * (2 : ℝ) ^ m := by
  have hx₀ : 0 < x := (mul_pos hR (zpow_pos (by norm_num) _)).trans hx.1
  have hRatio : 0 < x / R := div_pos hx₀ hR
  have hTwo : (1 : ℝ) < 2 := by norm_num
  have hLow := (lt_div_iff₀ hR).mpr (by simpa [mul_comm] using hx.1)
  have hHigh := (div_le_iff₀ hR).mpr (by simpa [mul_comm] using hx.2)
  have hFloor : ⌈Real.logb 2 (x / R)⌉ = m := by
    refine Int.ceil_eq_iff.mpr ⟨?_, ?_⟩
    · apply (Real.lt_logb_iff_rpow_lt hTwo hRatio).mpr
      rw [← Int.cast_one, ← Int.cast_sub, Real.rpow_intCast]
      exact hLow
    · apply (Real.logb_le_iff_le_rpow hTwo hRatio).mpr
      rwa [Real.rpow_intCast]
  rw [faceDyadicRound, ite_eq_left hx₀, hFloor]

theorem faceDyadicRound_bounds {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) :
    x ≤ faceDyadicRound R x ∧ faceDyadicRound R x ≤ 2 * x := by
  rcases hx.eq_or_lt with he | hx
  · subst x
    simp [faceDyadicRound]
  have hRatio : 0 < x / R := div_pos hx hR
  have hTwo : (1 : ℝ) < 2 := by norm_num
  let y := Real.logb 2 (x / R)
  rw [faceDyadicRound, ite_eq_left hx, ← Real.rpow_intCast]
  constructor
  · have h := Real.rpow_le_rpow_of_exponent_le hTwo.le (Int.le_ceil y)
    rw [Real.rpow_logb (by norm_num) hTwo.ne' hRatio] at h
    calc
      x = R * (x / R) := by rw [mul_comm, div_mul_cancel₀ _ hR.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left h hR.le
  · have h := Real.rpow_lt_rpow_of_exponent_lt hTwo (Int.ceil_lt_add_one y)
    rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) hTwo.ne' hRatio, Real.rpow_one] at h
    calc
      _ ≤ R * (x / R * 2) := mul_le_mul_of_nonneg_left h.le hR.le
      _ = 2 * x := by field_simp

def faceDyadicSymbol (hbar R : ℝ) (k : Space3) : ℝ :=
  faceDyadicRound R (hbar * ‖k‖)

theorem faceDyadicSymbol_measurable (hbar R : ℝ) : Measurable (faceDyadicSymbol hbar R) :=
  (faceDyadicRound_measurable R).comp (by fun_prop)

theorem faceDyadicEnergy_entryCut {H : Hilbert} {hbar R : ℝ} (F : Fock H hbar)
    (hh : 0 ≤ hbar) (hR : 0 < R) (D : ℝ) (v : H.E) :
    (faceStepEnergy F (faceDyadicSymbol_measurable hbar R)).P (Set.Iic (2 * D))
      (F.energy.P (Set.Iic D) v) = F.energy.P (Set.Iic D) v := by
  apply (faceFockSectors F).ext
  intro n
  let P := F.energy.P (Set.Iic D)
  let A := faceStepEnergyShell _ (faceDyadicSymbol_measurable hbar R)
  have hEnergy := F.particles (Prod.fst ⁻¹' Set.Iic D) (measurable_fst measurableSet_Iic) n v
  rw [← F.totalEnergy (Set.Iic D) measurableSet_Iic] at hEnergy
  filter_upwards [A.spectral_event (faceFockSectors F) (Set.Iic (2 * D)) measurableSet_Iic n (P v),
    hEnergy] with k hA hP
  change F.wave n ((A.spectral (faceFockSectors F)).P (Set.Iic (2 * D)) (P v)) k =
    F.wave n (P v) k
  change F.wave n ((A.spectral (faceFockSectors F)).P (Set.Iic (2 * D)) (P v)) k =
    (if A.value n k ≤ 2 * D then F.wave n (P v) k else 0) at hA
  change F.wave n (P v) k = (if (freeTotal hbar k).1 ≤ D then F.wave n v k else 0) at hP
  rw [hA]
  by_cases h : (freeTotal hbar k).1 ≤ D
  · have hSum : A.value n k ≤ 2 * (freeTotal hbar k).1 := by
      change (∑ j : Fin n, faceDyadicRound R (hbar * ‖k j‖)) ≤ 2 * (freeTotal hbar k).1
      simp only [freeTotal, Prod.fst_sum, Prod.smul_fst, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        (faceDyadicRound_bounds hR (mul_nonneg hh (norm_nonneg (k j)))).2
    rw [ite_eq_left (hSum.trans (by linarith))]
  · rw [hP, ite_eq_right h, ite_self]

end QG.Scalar.Laboratory
