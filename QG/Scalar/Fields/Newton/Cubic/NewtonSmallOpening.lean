import QG.ScalarModel.Newton
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
import QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
import QG.Scalar.Integration.Propagation.RegisteredChargeFreeGraph
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Scalar.Integration.Emission.RegisteredSignedWait

/-! Uniform first-energy control on signed commuting opening rays. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Integration
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private weightAmp_real_smul ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private freeEnergyFrequency_measurable from QG.Scalar.Integration.Calibration.OrdinaryEnergyConjugation
open private center_budget weightAmp_budget labelWeight_nonneg frequency_labelWeight_le
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

private theorem newtonOrdinary_shifted_graph {H : Hilbert} (c : Constants) (S : Sectors H) (z : Label) :
    ∃ K ≥ (0 : ℝ), ∀ L : ℝ, 1 ≤ L → ∀ b : ℝ,
      (S.fock c.hbar).energy.graphBound 1
        (S.scaling L (S.displacement (L • (b • amplitude c.hbar z)) S.vac))
        (K * (1 + L * b ^ 2 + |b|)) := by
  let f := amplitude c.hbar z
  let W := freeEnergyFrequency c.hbar
  let E := (S.fock c.hbar).energy
  let a := (pairAmp f (weightAmp W f)).re
  have hf : Amplitude f := amplitude_valid c.quantum z
  have hf₁ : Amplitude (weightAmp (labelWeight 1) f) := weighted_amplitude_valid 1 c.quantum z
  have hf₂ : Amplitude (weightAmp (labelWeight 2) f) := weighted_amplitude_valid 2 c.quantum z
  have hw : Amplitude (weightAmp W f) := (center_budget c.quantum.le hf (by decide) hf₁).1
  have hw₁ : Amplitude (weightAmp W (weightAmp (labelWeight 1) f)) := by
    have hProduct : weightAmp W (weightAmp (labelWeight 1) f) =
        weightAmp (fun k => W k * labelWeight 1 k) f := by
      funext k i
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
    rw [hProduct]
    refine (weightAmp_budget hf ((freeEnergyFrequency_measurable c.hbar).mul
      (LabelBounds.measurable_labelWeight 1)) hf₂ c.quantum.le fun k => ?_).1
    have hW : 0 ≤ W k := mul_nonneg c.quantum.le (norm_nonneg k)
    change |W k * labelWeight 1 k| ≤ c.hbar * |labelWeight 2 k|
    rw [abs_of_nonneg (mul_nonneg hW (labelWeight_nonneg 1 k)), abs_of_nonneg (labelWeight_nonneg 2 k)]
    exact frequency_labelWeight_le c.quantum.le (by decide) k
  let g := ordinaryFreeEnergyLinearLabel c.hbar f
  have hg : Amplitude g := amplitude_smul Complex.I hw
  obtain ⟨X, hX⟩ := ordinaryStone_exists S hg
  obtain ⟨y, hy, _⟩ := ordinary_vacuum_graph S hg hX
  have hVac : Graph E.operator S.vac 0 := vacuum_energy (S.fock c.hbar)
  let K := 1 + |a| + ‖y‖
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K, hK, fun L hL b => ?_⟩
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let U := (S.displacement (L • (b • f))).trans (S.scaling L)
  have hlabel : ordinaryFreeEnergyLinearLabel c.hbar (b • f) = b • g := by
    unfold ordinaryFreeEnergyLinearLabel
    rw [weightAmp_real_smul, smul_comm]
    rfl
  obtain ⟨Y, hY⟩ := ordinaryStone_exists S (line_valid hg b)
  have hyb := ordinary_graph_real_smul S b hX hY hy
  rw [← hlabel] at hY
  have hfb : Amplitude (b • f) := line_valid hf b
  have hfb₁ : Amplitude (weightAmp (labelWeight 1) (b • f)) := by
    rw [weightAmp_real_smul]
    exact line_valid hf₁ b
  have hwb : Amplitude (weightAmp W (b • f)) := by
    rw [weightAmp_real_smul]
    exact line_valid hw b
  have hwb₁ : Amplitude (weightAmp W (weightAmp (labelWeight 1) (b • f))) := by
    rw [weightAmp_real_smul, weightAmp_real_smul]
    exact line_valid hw₁ b
  have ha : (pairAmp (b • f) (weightAmp W (b • f))).re = b ^ 2 * a := by
    rw [weightAmp_real_smul]
    change (pairAmp ((b : ℂ) • f) ((b : ℂ) • weightAmp W f)).re = _
    rw [pair_smul_left, pair_smul_right, Complex.conj_ofReal, ← mul_assoc, ← pow_two,
      ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hc := RegisteredQuiet.charge_free_graph S c hL₀ hfb hfb₁ hwb hwb₁ hY hVac hyb
  change Graph (E.mult (fun t => ((t / L - (pairAmp (b • f) (weightAmp W (b • f))).re : ℝ) : ℂ)))
    (U S.vac) (U (((L⁻¹ : ℝ) : ℂ) • (b • y) + ((L⁻¹ : ℝ) : ℂ)^2 • (0 : H.E))) at hc
  rw [ha, smul_zero, add_zero] at hc
  let d : ℝ → ℂ := fun t => ((t / L - b ^ 2 * a : ℝ) : ℂ)
  have hd : Measurable d := by unfold d; fun_prop
  have hs : d + (fun _ : ℝ => ((b ^ 2 * a : ℝ) : ℂ)) = fun t : ℝ => ((t / L : ℝ) : ℂ) := by
    funext t
    change ((t / L - b ^ 2 * a : ℝ) : ℂ) + ((b ^ 2 * a : ℝ) : ℂ) = _
    rw [← Complex.ofReal_add, sub_add_cancel]
  have hAdd := graphAdd hd measurable_const hc (graphConst E (U S.vac) ((b ^ 2 * a : ℝ) : ℂ))
  change Graph (E.mult (d + (fun _ : ℝ => ((b ^ 2 * a : ℝ) : ℂ)))) _ _ at hAdd
  rw [hs, ← map_smul U, ← map_add U] at hAdd
  have ht : Measurable (fun t : ℝ => ((t / L : ℝ) : ℂ)) := by fun_prop
  have hUnscale := graphSmul ht hAdd (L : ℂ)
  have hSymbol : (L : ℂ) • (fun t : ℝ => ((t / L : ℝ) : ℂ)) = fun t : ℝ => (t : ℂ) := by
    funext t
    change (L : ℂ) * ((t / L : ℝ) : ℂ) = (t : ℂ)
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hL₀.ne']
  rw [hSymbol, ← map_smul U, smul_add, smul_smul, smul_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_inv_cancel₀ hL₀.ne', Complex.ofReal_one, one_smul] at hUnscale
  have hE : Graph E.operator (U S.vac) (U (b • y + ((L * (b ^ 2 * a) : ℝ) : ℂ) • S.vac)) := hUnscale
  refine ⟨_, (powerOne E _ _).mpr hE, ?_⟩
  have hScale : 0 ≤ L * b ^ 2 := mul_nonneg hL₀.le (sq_nonneg b)
  calc
    ‖U (b • y + ((L * (b ^ 2 * a) : ℝ) : ℂ) • S.vac) + U S.vac‖
      ≤ ‖b • y‖ + ‖((L * (b ^ 2 * a) : ℝ) : ℂ) • S.vac‖ + ‖S.vac‖ := by
        exact (norm_add_le _ _).trans (by
          rw [U.norm_map, U.norm_map]
          exact add_le_add (norm_add_le _ _) le_rfl)
    _ = 1 + L * b ^ 2 * |a| + |b| * ‖y‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, S.vac_norm,
        mul_one, ← mul_assoc L, abs_mul, abs_of_nonneg hScale]
      ring
    _ ≤ K * (1 + L * b ^ 2 + |b|) := by
      have hK₁ : 1 ≤ K := by dsimp only [K]; linarith [abs_nonneg a, norm_nonneg y]
      have hKa : |a| ≤ K := by dsimp only [K]; linarith [norm_nonneg y]
      have hKy : ‖y‖ ≤ K := by dsimp only [K]; linarith [abs_nonneg a]
      rw [mul_add, mul_add, mul_one, mul_comm K (L * b ^ 2), mul_comm K |b|]
      exact add_le_add (add_le_add hK₁ (mul_le_mul_of_nonneg_left hKa hScale))
        (mul_le_mul_of_nonneg_left hKy (abs_nonneg b))

/-- On the full signed commuting ray, the true shifted first energy of the
actual opening is bounded uniformly in its scale and strength. -/
theorem newtonSmallOpening_graphBound {c : Constants} {x : Realized c} {f : Factors x}
    (hAssigned : Assigned x f) (hOrders : RegisteredCutOrders x) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (z : Label) (hz : commutingShift z = 0) :
    ∃ C ≥ (0 : ℝ), ∀ L : ℝ, 1 ≤ L → ∀ b : ℝ,
      x.D.energy.graphBound 1 (launch w (b • z) L) (C * (1 + L * b ^ 2 + |b|)) := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have ho : x.o = S.vac := by
    change x.C.D.S.vacuum = S.vac
    rw [x.Q.vacuum, hx]
    rfl
  have hJ : x.J S.vac = x.o := ho ▸ fieldMap_preserves_vacuum hAssigned
  obtain ⟨K, hK, hFree⟩ := newtonOrdinary_shifted_graph c S z
  obtain ⟨M, hM, hForward⟩ := hOrders.forward 1 zero_le_one
  refine ⟨M * K, mul_nonneg hM hK, fun L hL b => ?_⟩
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let a := amplitude c.hbar z
  let v := S.scaling L (S.displacement (L • (b • a)) S.vac)
  have hAmp : Amplitude (L • (b • a)) := line_valid (line_valid (amplitude_valid c.quantum z) b) L
  have hDilate : dilate L (L • (b • a)) = (L * b) • dilate L a := by
    rw [smul_smul]
    exact dilate_smul_amp _ _ _
  have hDilateB : dilate L (b • a) = b • dilate L a := by
    change dilate L ((b : ℂ) • a) = (b : ℂ) • dilate L a
    exact dilate_smul_amp L b a
  have hLaunch : launch w (b • z) L = x.J v := by
    rw [launch, amplitude_smul_label, show L • dilate L (b • a) = (L * b) • dilate L a by
      rw [hDilateB, smul_smul], ← hJ]
    rw [sharpReturn_firstKick_eq_ordinary A S B hx w z hz hL₀ b]
    dsimp only [v]
    rw [S.scaling_displacement hL₀ hAmp, S.scaling_vac hL₀, hDilate]
  obtain ⟨y, hy, hPrice⟩ := hFree L hL b
  have hy' : Graph (x.F.energy.power 1) v y := by rw [hF]; exact hy
  obtain ⟨u, hu, hBound⟩ := hForward v y hy'
  rw [hLaunch]
  exact ⟨u, hu, hBound.trans ((mul_le_mul_of_nonneg_left hPrice hM).trans_eq (mul_assoc _ _ _).symm)⟩

/-- Scalar momentum launches are commuting rays at every signed strength. -/
theorem newtonSmallOpening_momentum_graphBound {c : Constants} {x : Realized c} {f : Factors x}
    (hAssigned : Assigned x f) (hOrders : RegisteredCutOrders x) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (p : Test) :
    ∃ C ≥ (0 : ℝ), ∀ L : ℝ, 1 ≤ L → ∀ b : ℝ,
      x.D.energy.graphBound 1 (launch w (b • momentumPulse p) L) (C * (1 + L * b ^ 2 + |b|)) := by
  apply newtonSmallOpening_graphBound hAssigned hOrders w A S B hx
  funext k i
  have hZero : transform (0 : Test) k = 0 := by
    rw [← Labels.transformSchwartz_apply, map_zero, zero_apply]
  rcases i with ij | u
  · simpa [momentumPulse, commutingShift, fourierSlice, sc] using hZero
  · cases u
    simp [momentumPulse, commutingShift, fourierSlice_zero, sc]

end QG.Scalar.Fields
