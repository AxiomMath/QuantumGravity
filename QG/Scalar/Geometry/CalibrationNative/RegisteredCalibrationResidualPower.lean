import QG.Scalar.Geometry.CalibrationNative.RegisteredCalibrationNativeCube
import QG.Scalar.Measurements.Area.Modular.AreaWickQuadraticGraph
import QG.Scalar.Integration.Calibration.SelectedCutCenteredColumns

/-! Full comoving free-energy graph on the actual Wick residual. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Geometry

open QG.Scalar.Integration

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Geometry
open private weighted_amp_smul normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private weightAmp_budget labelWeight_nonneg labelWeight_mono from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

/-- The literal quadratic has polynomial log price on the original
comoving free energy, with no support hypothesis on the incident label. -/
theorem calibration_comovingQuadratic_power {c : Constants} {H : Hilbert}
    (E : Shear c) (S : Sectors H) (B : WhiteBasis) (m : ℕ) {U : ℝ} (hU : 0 ≤ U) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight (2*(m+1)+1)) f) ≤ U →
      ∀ {v w : H.E}, Graph ((S.fock c.hbar).energy.power m) v w →
      let g := dilate L ((L : ℂ) • f)
      let Q := (E.form (shift g)).quadraticPart.pullback (dilationFrame (zero_lt_one.trans_le hL))
      (S.fock c.hbar).energy.graphBound m (Q.action S B (-1 / c.hbar) v)
        (C * (1 + Real.log L)^((m+4)*3*m) * ‖w‖) := by
  let A := (S.fock c.hbar).energy
  let τ : ℝ := -1 / c.hbar
  have hE := S.energyScale c.quantum
  obtain ⟨D, hD, hGraph⟩ := QG.Scalar.Laboratory.areaWick_quadratic_graphControl E S B c.quantum hE
  obtain ⟨_, _, hPhysical⟩ := E.quadratic_graphControl S B hE
  let F := ∑ j ∈ Finset.range (m+1), D j * U
  have hF : 0 ≤ F := Finset.sum_nonneg fun j _ => mul_nonneg (hD j).le hU
  let T := 3 * (1+F) * |τ| + 5
  refine ⟨(4*T^3*Real.exp 2)^m, by dsimp only [T]; positivity, ?_⟩
  intro L hL f hf hfW hSize v w hv g Q
  let P := 1 + Real.log L
  have hP : 1 ≤ P := by dsimp only [P]; linarith [Real.log_nonneg hL]
  have hL₀ := zero_lt_one.trans_le hL
  have hScaled (j : ℕ) : Amplitude (weightAmp (labelWeight j) ((L : ℂ) • f)) := by
    rw [weighted_amp_smul]
    exact amplitude_smul _ (hfW j)
  let K (j : ℕ) := D j * Real.sqrt (P^(2*(j+1)+5)) / L *
    normAmp (weightAmp (labelWeight (2*(j+1)+1)) ((L : ℂ) • f))
  have hG : Q.GraphControl S B A K := hGraph hL (amplitude_smul _ hf) hScaled
  have hg : Amplitude g := dilate_valid hL₀ (amplitude_smul _ hf)
  have hgW : Amplitude (weightAmp (labelWeight 0) g) :=
    labelWeight_dilate_valid _ hL₀ (amplitude_smul _ hf) (hScaled _)
  obtain ⟨z, hz, hzN⟩ := wickPowerPolynomial_of_scalarThirdDifference S B Q hE.nonnegative hG
    (selected_pullback_thirdScalar E S B hL₀ (shift g) (hPhysical g hg hgW) hG) m τ hv
  refine ⟨z, hz, hzN.trans ?_⟩
  have hPrice (j : ℕ) (hj : j ∈ Finset.range (m+1)) : K j ≤ (D j * U) * P^(m+4) := by
    have hjm : j ≤ m := by simpa using Finset.mem_range.mp hj
    have hW : normAmp (weightAmp (labelWeight (2*(j+1)+1)) f) ≤ U := by
      refine (weightAmp_budget hf (LabelBounds.measurable_labelWeight _) (hfW (2*(m+1)+1))
        zero_le_one (fun k => ?_)).2.trans (by simpa using hSize)
      rw [abs_of_nonneg (labelWeight_nonneg _ _), abs_of_nonneg (labelWeight_nonneg _ _), one_mul]
      exact labelWeight_mono (by omega) k
    have hSqrt : Real.sqrt (P^(2*(j+1)+5)) ≤ P^(m+4) := by
      apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
      rw [← pow_mul]
      exact pow_le_pow_right₀ hP (by omega)
    dsimp only [K]
    rw [weighted_amp_smul, normAmp_smul_eq (hfW _), Complex.norm_real, Real.norm_of_nonneg hL₀.le]
    calc
      _ = D j * Real.sqrt (P^(2*(j+1)+5)) * normAmp (weightAmp (labelWeight (2*(j+1)+1)) f) := by
        field_simp
      _ ≤ D j * P^(m+4) * U := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hSqrt (hD j).le) hW
          (Real.sqrt_nonneg _) (by positivity [hD j])
      _ = _ := by ring
  have hSum : (∑ j ∈ Finset.range (m+1), K j) ≤ F * P^(m+4) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hPrice
  have hOne : 1 ≤ P^(m+4) := one_le_pow₀ hP
  have hBase : 3*(1 + ∑ j ∈ Finset.range (m+1), K j)*|τ| + 5 ≤ T * P^(m+4) := by
    calc
      _ ≤ 3*((1+F)*P^(m+4))*|τ| + 5*P^(m+4) := by
        rw [add_mul, one_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add hOne hSum) (by norm_num)) (abs_nonneg _))
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hOne (by norm_num : 0 ≤ (5 : ℝ)))
      _ = _ := by dsimp only [T]; ring
  have hBase₀ : 0 ≤ 3*(1 + ∑ j ∈ Finset.range (m+1), K j)*|τ| + 5 := by
    have hNonneg : 0 ≤ ∑ j ∈ Finset.range (m+1), K j := Finset.sum_nonneg fun j _ => hG.nonneg j
    positivity
  calc
    _ ≤ (4*(T * P^(m+4))^3*Real.exp 2)^m * ‖w‖ := by gcongr
    _ = _ := by
      change _ = (4*T^3*Real.exp 2)^m * P^((m+4)*3*m) * ‖w‖
      simp only [mul_pow, ← pow_mul]
      ring

/-- The input graph is checked after the same ordinary recentering and
the exact pulled-back quadratic as in the registered Weyl word. -/
theorem calibration_comovingResidual_power {c : Constants} {H : Hilbert}
    (E : Shear c) (S : Sectors H) (B : WhiteBasis) (m : ℕ) {U : ℝ} (hU : 0 ≤ U) :
    ∃ C > (0 : ℝ), ∃ D > (0 : ℝ), ∀ {L : ℝ} (_hL : 1 ≤ L) {f s : Amp},
      Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight (2*(m+1)+1)) f) ≤ U →
      Amplitude s → Amplitude (weightAmp (labelWeight (m+2)) s) →
      ∀ {v w : H.E}, Graph ((S.fock c.hbar).energy.power m) v w →
      let g := dilate L ((L : ℂ) • f)
      let W := normAmp (weightAmp (labelWeight (m+2)) s)
      (S.fock c.hbar).energy.graphBound m
        (selectedCutResidual E S B L g (dilate L s) (S.scaling L v))
        (C * (1 + Real.log L)^((m+4)*3*m) * (1 + D*W + c.hbar*W^2)^m * ‖w‖) := by
  obtain ⟨C, hC, hQuad⟩ := calibration_comovingQuadratic_power E S B m hU
  obtain ⟨D, hD, hWeyl⟩ := ordinaryDisplacement_powerPolynomial c.quantum S m
  refine ⟨C, hC, D, hD, ?_⟩
  intro L hL f s hf hfW hfN hs hsW v w hv g W
  rw [selectedCutResidual_comoving E S B (zero_lt_one.trans_le hL) g hs]
  obtain ⟨u, hu, huN⟩ := hWeyl hs hsW hv
  obtain ⟨z, hz, hzN⟩ := hQuad hL hf hfW hfN hu
  refine ⟨z, hz, hzN.trans ?_⟩
  have hLog : 0 ≤ 1 + Real.log L := by positivity [Real.log_nonneg hL]
  exact (mul_le_mul_of_nonneg_left huN (by positivity : 0 ≤ C * (1 + Real.log L)^((m+4)*3*m))).trans_eq
    (by dsimp only [W]; ring)

/-- On the exact physical reading this gives the centered native power,
using the comoving input core and the original center. Only the same order
of the input graph enters the norm estimate. -/
theorem calibration_nativeCenteredPower_of_weightedInput {c : Constants} {x : Realized c}
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (m : ℕ)
    {U : ℝ} (hU : 0 ≤ U) :
    ∃ C > (0 : ℝ), ∃ D > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∀ {L : ℝ}, 1 ≤ L → ∀ {f s : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight (2*(m+1)+1)) f) ≤ U →
      Amplitude s → (∀ j, Amplitude (weightAmp (labelWeight j) s)) →
      ∀ {v : x.H.E} (hv : v ∈ movingEnergyCore (S.fock c.hbar).energy),
      let g := dilate L ((L : ℂ) • f)
      let a := selectedCutCenter E L g
      (∀ j, Amplitude (weightAmp (labelWeight j) a)) →
      let b := selectedReceiverCenterEnergy E L g
      let A := x.F.energy
      let y := E.W S B g (x.F.D (dilate L s) (S.scaling L v))
      let W := normAmp (weightAmp (labelWeight (m+2)) s)
      ∃ z : x.H.E, Graph (A.mult fun e => ((e - L*b : ℝ) : ℂ)^m) y z ∧
        ‖z‖ ≤ (K * normAmp (weightAmp (labelWeight (m+1)) a) + 2)^m *
          (C * (1 + Real.log L)^((m+4)*3*m) * (1 + D*W + c.hbar*W^2)^m *
            ‖movingCorePower (S.fock c.hbar).energy m ⟨v,hv⟩‖) := by
  obtain ⟨K, hK, hCentered⟩ := calibrationNativeCenteredPower_of_comovingResidual E S B hF m
  obtain ⟨C, hC, D, hD, hRes⟩ := calibration_comovingResidual_power E S B m hU
  refine ⟨C, hC, D, hD, K, hK, ?_⟩
  intro L hL f s hf hfW hfN hs hsW v hv g a haW b A y W
  have hLp := zero_lt_one.trans_le hL
  have hg : Amplitude g := dilate_valid hLp (amplitude_smul _ hf)
  have ha : Amplitude a := by
    unfold a selectedCutCenter cutWeylOrdinaryLabel
    exact line_valid (dilate_valid (inv_pos.mpr hLp) (amplitude_add hg (config_valid _))) _
  let V := selectedCutResidual E S B L g (dilate L s) (S.scaling L v)
  have hV : V ∈ movingEnergyCore (S.fock c.hbar).energy := by
    apply (Submodule.mem_iInf _).mpr
    intro j
    let Uj := normAmp (weightAmp (labelWeight (2*(j+1)+1)) f)
    obtain ⟨_, _, _, _, hb⟩ := calibration_comovingResidual_power E S B j
      (show 0 ≤ Uj from Real.sqrt_nonneg _)
    obtain ⟨z, hz, _⟩ := hb hL hf hfW (le_refl Uj) hs (hsW (j+2))
      (movingCorePower_graph _ j ⟨v,hv⟩)
    exact hz.choose
  obtain ⟨z, hz, hzN⟩ := hCentered hL hg (dilate L s) ha haW hV
  refine ⟨z, hz, hzN.trans ?_⟩
  obtain ⟨u, hu, huN⟩ := hRes hL hf hfW hfN hs (hsW (m+2))
    (movingCorePower_graph _ m ⟨v,hv⟩)
  rw [graphUnique (movingCorePower_graph _ m ⟨V,hV⟩) hu]
  have hPrice : 0 ≤ (K * normAmp (weightAmp (labelWeight (m+1)) a) + 2)^m :=
    pow_nonneg (add_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) (by norm_num)) _
  exact mul_le_mul_of_nonneg_left huN hPrice

/-- On the exact physical reading this gives the centered native cube,
using the comoving input core and the original center. Only order three
of the input graph enters the norm estimate. -/
theorem calibration_nativeCube_of_weightedInput {c : Constants} {x : Realized c}
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    {U : ℝ} (hU : 0 ≤ U) :
    ∃ C > (0 : ℝ), ∃ D > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∀ {L : ℝ}, 1 ≤ L → ∀ {f s : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 9) f) ≤ U →
      Amplitude s → (∀ j, Amplitude (weightAmp (labelWeight j) s)) →
      ∀ {v : x.H.E} (hv : v ∈ movingEnergyCore (S.fock c.hbar).energy),
      let g := dilate L ((L : ℂ) • f)
      let a := selectedCutCenter E L g
      (∀ j, Amplitude (weightAmp (labelWeight j) a)) →
      let b := selectedReceiverCenterEnergy E L g
      let A := x.F.energy
      let y := E.W S B g (x.F.D (dilate L s) (S.scaling L v))
      let W := normAmp (weightAmp (labelWeight 5) s)
      ∃ z : x.H.E, Graph (A.mult fun e => ((e - L*b : ℝ) : ℂ)^3) y z ∧
        ‖z‖ ≤ (K * normAmp (weightAmp (labelWeight 4) a) + 2)^3 *
          (C * (1 + Real.log L)^63 * (1 + D*W + c.hbar*W^2)^3 *
            ‖movingCorePower (S.fock c.hbar).energy 3 ⟨v,hv⟩‖) :=
  calibration_nativeCenteredPower_of_weightedInput E S B hF 3 hU

end QG.Scalar.Geometry
