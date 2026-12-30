import QG.Scalar.Dynamics.Radiation.Counting.LargeChargeDyadic
import QG.Scalar.Fields.Returns.Closing.RareReturnComplementGraph
import QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice

/-! True-energy truncation for the large-clock comparison. Only the actual
column needs an eighth graph. The comparison column pays its centred charge. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition QG.Spectral Fields
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private response_projection_supported response_projection_contract
  from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private boundedAdd from QG.Spectral.Continuous

variable {c : Constants} {x : Realized c}

/-- The physical charge law and its energy marginal use the same projection. -/
theorem CenteredChargeBound.project {C : Four} {v : x.H.E} {D : ℝ}
    (hv : CenteredChargeBound x C v D) {S : Set ℝ} (hS : MeasurableSet S) :
    CenteredChargeBound x C (x.D.energy.P S v) D := by
  intro i
  obtain ⟨y,hy,hn⟩ := hv i
  refine ⟨x.D.energy.P S y, ?_, ?_⟩
  · revert hy
    refine Fin.cases (fun h => projectionGraph hS freqMeas h) (fun j h => ?_) i
    rw [x.C.energy S hS]
    exact projectionGraph (measurable_fst hS)
      (show Measurable (fun p : Four => (p.2 j : ℂ)) by fun_prop) h
  · rw [← ContinuousLinearMap.map_smul_of_tower, ← map_sub]
    exact (response_projection_contract _ hS _).trans hn

private theorem centeredCharge_of_first {C : Four} {v : x.H.E} {K : ℝ}
    (h : x.D.energy.graphBound 1 v K) :
    CenteredChargeBound x C v (K + ‖C‖ * ‖v‖) := by
  obtain ⟨y,hy,hyN⟩ := h
  obtain ⟨z,hz,hzN⟩ := graphOfDomination freqMeas (powerMeas 1) hy zero_le_one
    ((positiveAE (sharpReturn_trueEnergy_nonnegative x) v).mono fun e he => by
      simp only [freq, powerSymbol, Real.rpow_one, Complex.norm_real, Real.norm_of_nonneg he,
        Real.norm_of_nonneg (add_nonneg zero_le_one he), one_mul]
      exact le_add_of_nonneg_left zero_le_one)
  rw [one_mul] at hzN
  exact (CenteredChargeBound.of_energy hz).mono (add_le_add (hzN.trans hyN) le_rfl)

/-- Split the two actual outputs at physical energy U−1. Below it compare by
the Hilbert norm. Above it use the shifted estimate on the actual run alone. -/
theorem centeredCharge_of_eighth_compare {C : Four} {u v : x.H.E} {U B K D : ℝ}
    (hU : 1 ≤ U) (hC : ‖C‖ ≤ U)
    (hNorm : ‖u - v‖ ≤ B) (hHigh : x.D.energy.graphBound 8 u K)
    (hRef : CenteredChargeBound x C v D) :
    CenteredChargeBound x C u (2*U*B + D + 2*U^(-(7:ℝ))*K) := by
  let E := x.D.energy
  let S := Icc (0:ℝ) (U-1)
  have hS : MeasurableSet S := measurableSet_Icc
  have hE := sharpReturn_trueEnergy_nonnegative x
  have hU₀ := zero_lt_one.trans_le hU
  have hh : 1+(U-1) = U := by ring
  have hDiff : ‖E.P S (u-v)‖ ≤ B := (response_projection_contract E hS _).trans hNorm
  have hLo : CenteredChargeBound x C (E.P S (u-v)) (2*U*B) := by
    obtain ⟨q,hq,hqn⟩ := positivePower_of_upper_support E hE zero_le_one (sub_nonneg.mpr hU)
      ((response_projection_supported E hS (u-v)).mono fun _ he => he.2)
    rw [hh, Real.rpow_one] at hqn
    apply (centeredCharge_of_first (C := C) (K := U*B)
      ⟨q,hq,hqn.trans (mul_le_mul_of_nonneg_left hDiff hU₀.le)⟩).mono
    exact (add_le_add le_rfl (mul_le_mul hC hDiff (norm_nonneg _) hU₀.le)).trans_eq (by ring)
  have hHi : CenteredChargeBound x C (E.P Sᶜ u) (2*U^(-(7:ℝ))*K) := by
    have hPower := rareReturn_complement_power E hE (sub_nonneg.mpr hU)
      (show (1:ℝ) ≤ 8 by norm_num) hHigh
    obtain ⟨z,hz,hzn⟩ := rareReturn_complement_power E hE (sub_nonneg.mpr hU)
      (show (0:ℝ) ≤ 8 by norm_num) hHigh
    rw [← (powerZero _ _ _).mp hz, hh] at hzn
    rw [hh] at hPower
    apply (centeredCharge_of_first hPower).mono
    refine (add_le_add le_rfl (mul_le_mul hC hzn (norm_nonneg _) hU₀.le)).trans_eq ?_
    rw [← mul_assoc U, mul_comm U (U ^ (0 - 8:ℝ)), ← Real.rpow_add_one hU₀.ne',
      show (0-8+1:ℝ) = -7 by norm_num, show (1-8:ℝ) = -7 by norm_num]
    ring
  have hSplit : E.P S u + E.P Sᶜ u = u := by
    have h : ind S + ind Sᶜ = (1 : ℝ → ℂ) := by
      funext e
      by_cases he : e ∈ S <;> simp [ind, he]
    rw [← boundedInd E hS, ← boundedInd E hS.compl,
      ← boundedAdd _ (indBB hS) (indBB hS.compl), h, boundedOne]
  have hTotal := (hLo.add (hRef.project hS)).add hHi
  rw [map_sub, sub_add_cancel, hSplit] at hTotal
  exact hTotal

end QG.Scalar.Dynamics.Radiation
