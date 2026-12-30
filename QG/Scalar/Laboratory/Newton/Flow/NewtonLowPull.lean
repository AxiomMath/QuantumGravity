import QG.Scalar.Laboratory.Paths.PathWaitLoaded
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs

/-! The inverse half-energy price of the retained low physical energies. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- At the physical cutoff (L^{1/4}), the first shifted energy graph supplies
the inverse order. Undoing the dilation then costs a further (L^{1/2}). -/
theorem newton_low_pull_first (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    (inverse : PathFirstInverse x) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ u : x.H.E, ‖u‖ ≤ 1 →
      let v := x.D.energy.P (Set.Iic (L ^ (1/4 : ℝ))) u
      (S.fock c.hbar).energy.graphBound (1/2) ((S.scaling L).symm (x.J.symm v))
        (K * L ^ (3/4 : ℝ)) := by
  obtain ⟨C, hC, hinverse⟩ := inverse
  refine ⟨2 * C, mul_nonneg zero_le_two hC, ?_⟩
  intro L hL u hu v
  let E := x.D.energy
  let d := L ^ (1/4 : ℝ)
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hd : 1 ≤ d := Real.one_le_rpow hL (by norm_num)
  have hE := x.D.positive
  have hInd := indBB (measurableSet_Iic (a := d))
  have hDom : ∀ᵐ e ∂E.law u,
      ‖(powerSymbol 1 * ind (Iic d)) e‖ ≤ (2 * d) * ‖(1 : ℝ → ℂ) e‖ := by
    filter_upwards [positiveAE hE u] with e he
    by_cases h : e ≤ d
    · simp only [Pi.mul_apply, ind, indicator_of_mem (show e ∈ Iic d from h),
        Pi.one_apply, mul_one, powerSymbol, Real.rpow_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ 1 + e), norm_one]
      linarith
    · simp [ind, h, hd.trans' zero_le_one]
  obtain ⟨w, hw, hwNorm⟩ := graphOfDomination ((powerMeas 1).mul hInd.1) bbOne.1
    (graphOne E u) (mul_nonneg zero_le_two (zero_le_one.trans hd)) hDom
  have hProj := graphBounded E hInd u
  rw [boundedInd E measurableSet_Iic] at hProj
  have hFirst : Graph (E.power 1) v w := (graphProduct hInd.1 (powerMeas 1) hProj).mpr hw
  obtain ⟨z, hz, hzNorm⟩ := hinverse v w hFirst
  rw [hFree] at hz
  obtain ⟨out, hout, houtNorm⟩ := sharpReturn_inverseScaling_power c S hLpos
    (show 0 ≤ (1/2 : ℝ) by norm_num) hz
  rw [max_eq_right hL] at houtNorm
  refine ⟨out, hout, ?_⟩
  have hBound : ‖w‖ ≤ 2 * d := hwNorm.trans
    (mul_le_of_le_one_right (mul_nonneg zero_le_two (zero_le_one.trans hd)) hu)
  calc
    ‖out‖ ≤ L ^ (1/2 : ℝ) * ‖z‖ := houtNorm
    _ ≤ L ^ (1/2 : ℝ) * (C * (2 * d)) :=
      mul_le_mul_of_nonneg_left (hzNorm.trans (mul_le_mul_of_nonneg_left hBound hC))
        (Real.rpow_nonneg hLpos.le _)
    _ = (2 * C) * L ^ (3/4 : ℝ) := by
      change L ^ (1/2 : ℝ) * (C * (2 * L ^ (1/4 : ℝ))) = _
      rw [show L ^ (3/4 : ℝ) = L ^ (1/2 : ℝ) * L ^ (1/4 : ℝ) by
        rw [← Real.rpow_add hLpos]
        norm_num]
      ring

theorem newton_low_pull (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    (inverse : PathInverse x) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ u : x.H.E, ‖u‖ ≤ 1 →
      let v := x.D.energy.P (Set.Iic (L ^ (1/4 : ℝ))) u
      (S.fock c.hbar).energy.graphBound (1/2) ((S.scaling L).symm (x.J.symm v))
        (K * L ^ (3/4 : ℝ)) :=
  newton_low_pull_first S hFree inverse.first

end QG.Scalar.Laboratory
