import QG.Scalar.Measurements.Stations.QuantumFields.StationWickPull
import QG.Scalar.Measurements.Stations.QuantumFields.StationWickFibre
import QG.Scalar.Measurements.Area.Modular.AreaWickQuadraticGraph

/-! Ordinary energy graph control of the uncut-minus-high Wick quadratic. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Boson.Removal QG.Scalar.Fields QG.Scalar.Laboratory

open private integral_firstLeg from QG.Boson.Removal.Spin
open private areaWick_costPlane_memLp from QG.Scalar.Measurements.Area.Modular.AreaWickQuadraticGraph
open private stationWickPull_energyMeasurable stationWickPull_energyEven from
  QG.Scalar.Measurements.Stations.QuantumFields.StationWickPull

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 512

private theorem stationWickQuadratic_comoving_eq {L : ℝ} (hL : 0 < L)
    (K : Shell 3 → Spins 3 → ℂ) (i : Spins 3) :
    (fun k => resetComovingSymbol L K k i) = rareReturn_dilatedShell L (fun k => K k i) := by
  have hScale : Real.sqrt (L^3) = L^(3/2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    norm_num
  funext k
  simp only [resetComovingSymbol, rareReturn_dilatedShell, hScale, one_div,
    show (-3/2 : ℝ) = -(3/2) by ring, Real.rpow_neg hL.le]

private theorem stationWickQuadratic_comoving_integrable {L J : ℝ} (hL : 0 < L) (n : ℕ)
    {K : Shell 3 → Spins 3 → ℂ} (i : Spins 3) (hK : Measurable (fun k => K k i))
    (hSize : ∀ k, ‖K k i‖ ≤ J * shellMajorant n (k 1)) (d u v : realFrameSpace) :
    Integrable (spinTriple (i 0) (i 1) (i 2) (fun k => resetComovingSymbol L K k i)
      (frameRep d) (frameRep u) (frameRep v)) := by
  let M := shellMajorant n
  let a := L⁻¹
  let b := L^(-3/2 : ℝ)
  have ha : a ≠ 0 := inv_ne_zero hL.ne'
  have hMap : MemLp M 2 (Measure.map (fun k : Space3 => a • k) volume) := by
    rw [Measure.map_addHaar_smul volume ha]
    exact (shellMajorant_mem n).smul_measure ENNReal.ofReal_ne_top
  have hM : MemLp (fun k : Space3 => (b * J) * M (a • k)) 2 volume :=
    (hMap.comp_of_map (measurable_const_smul a).aemeasurable).const_mul _
  rw [stationWickQuadratic_comoving_eq hL K i]
  refine spinTriple_integrable (i 0) (i 1) (i 2) (rareReturn_dilatedShell_measurable L hK)
    hM (fun k => ?_) (frameRep_real d).1 (frameRep_real u).1 (frameRep_real v).1
  rw [rareReturn_dilatedShell, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hL.le _)]
  exact (mul_le_mul_of_nonneg_left (hSize (fun j => a • k j))
    (Real.rpow_nonneg hL.le _)).trans_eq (mul_assoc b J _).symm

/-- The uncut-minus-high quadratic satisfies weighted graph bounds on the
ordinary energy scale with constants uniform in the energy cut and dilation. -/
theorem stationWick_quadratic_graphControl {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) (b : WhiteBasis) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧
      ∀ R : ℝ, 1 ≤ R → ∀ {L : ℝ} (hL : 1 ≤ L) (d : realFrameSpace),
        (∀ m, Amplitude (weightAmp (stationWickWeight m) (frameRep d))) →
        let U := stationWickPull_uncut A (zero_lt_one.trans_le hL)
        let V := stationWickPull_high A (zero_lt_one.trans_le hL) R
        ((U.form d).sub (V.form d)).quadraticPart.GraphControl S b (S.fock c.hbar).energy
          (fun m => C m * Real.sqrt ((1 + Real.log L)^(2*(m+1)+5)) / L *
            normAmp (weightAmp (stationWickWeight (2*(m+1)+1)) (frameRep d))) := by
  classical
  obtain ⟨J, K, hJ, hMeas, _, hKernel, hSize, hZero, hEval⟩ := rareReturn_supported_shear A
  obtain ⟨C, hC, hGraph⟩ := WickForm.graphControl_of_weighted_planes c.quantum S
  let D (m : ℕ) : ℝ :=
    24576 * Real.pi * (3*J)^2 * (16 * (2 : ℝ)^(4*m) * (4+(2*m+5 : ℕ))^(2*m+5))
  have hD (m : ℕ) : 0 < D m := by
    dsimp only [D]
    positivity [Real.pi_pos]
  refine ⟨fun m => C m * Real.sqrt (D (m+1)), fun m => by positivity [hC m, hD (m+1)], ?_⟩
  intro R _hR L hL d hd U V
  have hL₀ := zero_lt_one.trans_le hL
  let Q := faceHighBandWhite (stationWickPull_energyMeasurable c) (stationWickPull_energyEven c) R
  let f := frameRep d
  have hf : Amplitude f := (frameRep_real d).1
  let P := ((U.form d).sub (V.form d)).quadraticPart
  let E : Set Space3 := {k | R < c.hbar * ‖k‖}
  let B : Set (Shell 3) := {k | ∃ i, c.hbar * L * ‖k i‖ ≤ R}
  let K₀ (k : Shell 3) (i : Spins 3) : ℂ := if k ∈ B then 3 * K k i else 0
  let F (i : Spins 3) := firstLeg (i 0) (rareReturn_dilatedShell L (fun k => K₀ k i)) f
  have hB : MeasurableSet B := by
    change MeasurableSet {k : Shell 3 | ∃ i, c.hbar * L * ‖k i‖ ≤ R}
    rw [show {k : Shell 3 | ∃ i, c.hbar * L * ‖k i‖ ≤ R} =
        ⋃ i : Fin 3, {k | c.hbar * L * ‖k i‖ ≤ R} by ext k; simp]
    exact MeasurableSet.iUnion fun i =>
      measurableSet_le (measurable_const.mul (measurable_pi_apply i).norm) measurable_const
  have hK₀ (i : Spins 3) : Measurable (fun k => K₀ k i) :=
    Measurable.ite hB (measurable_const.mul (hMeas i)) measurable_const
  have hBound (k : Shell 3) (i : Spins 3) :
      ‖K₀ k i‖ ≤ (3*J) * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖) := by
    dsimp only [K₀]
    by_cases hk : k ∈ B
    · rw [ite_eq_left hk, norm_mul, Complex.norm_ofNat]
      simpa only [mul_div_assoc, mul_assoc] using
        mul_le_mul_of_nonneg_left (hKernel k i) (show (0 : ℝ) ≤ 3 by norm_num)
    · rw [ite_eq_right hk, norm_zero]
      positivity
  have hCut (k : Shell 3) (i : Spins 3) (hz : A.cut.weight k = 0) : K₀ k i = 0 := by
    simp [K₀, hZero k i hz]
  have hMask (k : Shell 3) (i : Spins 3) :
      rareReturn_dilatedShell L (fun k => K₀ k i) k =
        if ∀ j, R < c.hbar * ‖k j‖ then 0 else 3 * resetComovingSymbol L K k i := by
    have hScale (x : Space3) : c.hbar * L * ‖L⁻¹ • x‖ = c.hbar * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL₀.le), ← mul_assoc,
        mul_assoc c.hbar, mul_inv_cancel₀ hL₀.ne', mul_one]
    have hk : ((fun j => L⁻¹ • k j) : Shell 3) ∈ B ↔ ¬∀ j, R < c.hbar * ‖k j‖ := by
      change (∃ j, c.hbar * L * ‖L⁻¹ • k j‖ ≤ R) ↔ _
      simp only [hScale, not_forall, not_lt]
    have hEq := congrFun (stationWickQuadratic_comoving_eq hL₀ K i) k
    change resetComovingSymbol L K k i = _ at hEq
    rw [hEq]
    by_cases hHigh : ∀ j, R < c.hbar * ‖k j‖
    · simp only [rareReturn_dilatedShell, K₀, ite_eq_right (fun h => hk.mp h hHigh),
        ite_eq_left hHigh, mul_zero]
    · simp only [rareReturn_dilatedShell, K₀, ite_eq_left (hk.mpr hHigh), ite_eq_right hHigh]
      ring
  have hRep (u : realFrameSpace) : frameRep (Q u) =ᵐ[volume] E.indicator (frameRep u) :=
    faceHighBandWhite_rep (stationWickPull_energyMeasurable c) (stationWickPull_energyEven c) R u
  have hTriple (i : Spins 3) (u v : realFrameSpace) :
      (∫ p, spinTriple (i 0) (i 1) (i 2) (rareReturn_dilatedShell L (fun k => K₀ k i))
        f (frameRep u) (frameRep v) p) =
      (3 : ℂ) * ((∫ p, spinTriple (i 0) (i 1) (i 2) (fun k => resetComovingSymbol L K k i)
        f (frameRep u) (frameRep v) p) -
        (∫ p, spinTriple (i 0) (i 1) (i 2) (fun k => resetComovingSymbol L K k i)
          (frameRep (Q d)) (frameRep (Q u)) (frameRep (Q v)) p)) := by
    rw [← integral_sub
      (stationWickQuadratic_comoving_integrable hL₀ A.cut.first i (hMeas i) (fun k => hSize k i 1) d u v)
      (stationWickQuadratic_comoving_integrable hL₀ A.cut.first i (hMeas i) (fun k => hSize k i 1)
        (Q d) (Q u) (Q v)), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [plane_leg_congr (hRep d) 0, plane_leg_congr (hRep u) 1,
      plane_leg_congr (hRep v) 2] with p hp hq hr
    change frameRep (Q d) p.1 = E.indicator f p.1 at hp
    change frameRep (Q u) p.2 = E.indicator (frameRep u) p.2 at hq
    change frameRep (Q v) (-p.1-p.2) = E.indicator (frameRep v) (-p.1-p.2) at hr
    by_cases hHigh : ∀ j, R < c.hbar * ‖planeTriple p j‖
    · rw [Set.indicator_of_mem (show p.1 ∈ E from hHigh 0)] at hp
      rw [Set.indicator_of_mem (show p.2 ∈ E from hHigh 1)] at hq
      rw [Set.indicator_of_mem (show -p.1-p.2 ∈ E from hHigh 2)] at hr
      simp only [spinTriple, hMask, ite_eq_left hHigh, hp, hq, hr, f, zero_mul, sub_self, mul_zero]
    · have hProjected : spinTriple (i 0) (i 1) (i 2) (fun k => resetComovingSymbol L K k i)
          (frameRep (Q d)) (frameRep (Q u)) (frameRep (Q v)) p = 0 := by
        obtain ⟨j, hj⟩ := not_forall.mp hHigh
        fin_cases j
        · rw [Set.indicator_of_notMem (show p.1 ∉ E from hj)] at hp
          simp [spinTriple, hp]
        · rw [Set.indicator_of_notMem (show p.2 ∉ E from hj)] at hq
          simp [spinTriple, hq]
        · rw [Set.indicator_of_notMem (show -p.1-p.2 ∉ E from hj)] at hr
          simp [spinTriple, hr]
      rw [hProjected, sub_zero]
      simp only [spinTriple, hMask, ite_eq_right hHigh]
      ring
  have hP (u v : realFrameSpace) : P.B u v = ∑ i : Spins 3, (∫ p, F i p *
      frameRep u p.1 (i 1) * frameRep v p.2 (i 2)).re := by
    change 3 * U.A d u v - 3 * V.A d u v = _
    dsimp only [U, V]
    rw [stationWickPull_uncut_eval, stationWickPull_high_eval]
    dsimp only
    rw [resetComovingTrilinear_eq A hL₀ hEval, resetComovingTrilinear_eq A hL₀ hEval]
    simp only [Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [F]
    rw [integral_firstLeg, hTriple]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.sub_re]
    ring
  let W (m : ℕ) := weightAmp (stationWickWeight (2*(m+1)+1)) f
  let M (m : ℕ) := Real.sqrt (D (m+1)) * Real.sqrt ((1 + Real.log L)^(2*(m+1)+5)) / L *
    normAmp (W m)
  have hM (m : ℕ) : 0 ≤ M m := by
    dsimp only [M, normAmp]
    positivity
  have hCost (m : ℕ) (i : Spins 3) := stationWick_outgoing_removal_bound A.cut
    (show 0 ≤ 3*J by positivity) hK₀ hBound hCut hL hf (m+1) (hd _) i
  have hSq (m : ℕ) (i : Spins 3) : (∫ p, ‖costPlane (m+1) (F i) p‖^2) ≤ (M m)^2 := by
    refine (hCost m i).2.trans ?_
    have hLog : 0 ≤ (1 + Real.log L)^(2*(m+1)+5) := by positivity [Real.log_nonneg hL]
    change D (m+1) * (1 + Real.log L)^(2*(m+1)+5) / L^2 *
      (∫ k, ‖W m k (i 0)‖^2) ≤ (M m)^2
    dsimp only [M]
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (hD _).le, Real.sq_sqrt hLog]
    exact mul_le_mul_of_nonneg_left (component_sq_le (i 0) (hd _)) (by positivity [hD (m+1)])
  have hMem (i : Spins 3) : MemLp (F i) 2 volume :=
    areaWick_costPlane_memLp
      (firstLeg_meas (i 0) (rareReturn_dilatedShell_measurable L (hK₀ i)) hf)
      ((hCost 0 i).1)
  have h := hGraph b P F M rfl rfl hM hP hMem (fun m i => (hCost m i).1) hSq
  convert h using 2
  dsimp only [M]
  ring

end QG.Scalar.Measurements.Stations
