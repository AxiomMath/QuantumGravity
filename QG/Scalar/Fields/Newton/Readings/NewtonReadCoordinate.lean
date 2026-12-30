import QG.Scalar.Fields.Transfers.MovingAdditiveCenter
import QG.Scalar.Fields.Newton.Readings.NewtonReadings
import QG.Scalar.Fields.Newton.Profiles.NewtonBandScaling
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Spectral.Transport

/-! The exact centred reading on the displaced and dilated Fock wave. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Recognition Boson QG.Spectral
open private weightAmp_budget labelWeight_nonneg labelWeight_ge_one frequency_labelWeight_le
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The two graph actions combine to the centred laboratory coordinate
after displacement and scaling on the same energy core. -/
theorem newton_read_coordinate {c : Constants} {H : Hilbert} (S : Sectors H)
    {L r κ : ℝ} (hL : 0 < L) (hr : 0 < r) (hκ : 0 ≤ κ)
    {w : Space3 → ℝ} (hw : Measurable w) (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖))
    {f : Amp} (hf : Amplitude f) (hfW : ∀ j, Amplitude (weightAmp (labelWeight j) f)) :
    let E := (S.fock c.hbar).energy
    let w' := newtonPulledWeight L r w
    let hw' := (newton_pulled_weight (c := c) hL hr hw hW).1
    ∀ (A B : Module.End ℂ (movingEnergyCore E)) (X : Spectrum H),
      Stone X (fun s => S.displacement (s • (Complex.I • weightAmp w' f))) →
      (∀ v, Graph (Spectrum.operator ((sharpAdditiveObservable w' hw').spectral S)) v.1 (A v).1) →
      (∀ v, Graph X.operator v.1 (B v).1) →
      let U := (S.displacement (L • f)).trans (S.scaling L)
      let T := ((L⁻¹ : ℝ) : ℂ) • B + ((L⁻¹ : ℝ) : ℂ)^2 • A
      ∀ (v : movingEnergyCore E) n, ∀ᵐ k ∂volume, S.wave n (U (T v).1) k =
        (((∑ j, w (k j)) / r - newtonReading f L r w : ℝ) : ℂ) • S.wave n (U v.1) k := by
  intro E w' hw' A B X hX hA hB U T v n
  let C := L / r * κ
  have hC : 0 ≤ C := by unfold C; positivity
  have hPrice (k : Space3) : |w' k| ≤ C * (c.hbar * ‖k‖) :=
    (newton_pulled_weight (c := c) hL hr hw hW).2.1 k
  have hDom (j : ℕ) (k : Space3) :
      |w' k| * labelWeight j k ≤ C * c.hbar * labelWeight (j + 1) k := by
    calc
      _ ≤ C * (c.hbar * ‖k‖) * labelWeight j k :=
        mul_le_mul_of_nonneg_right (hPrice k) (labelWeight_nonneg j k)
      _ = C * ((c.hbar * ‖k‖) * labelWeight j k) := by ring
      _ ≤ C * (c.hbar * labelWeight (j + 1) k) :=
        mul_le_mul_of_nonneg_left (frequency_labelWeight_le c.quantum.le le_rfl k) hC
      _ = _ := by ring
  have hCost := mul_nonneg hC c.quantum.le
  have hfw : Amplitude (weightAmp w' f) :=
    (weightAmp_budget hf hw' (hfW 1) hCost fun k => by
      rw [abs_of_nonneg (labelWeight_nonneg 1 k)]
      exact (le_mul_of_one_le_right (abs_nonneg _) (labelWeight_ge_one 0 k)).trans (hDom 0 k)).1
  have hfw₁ : Amplitude (weightAmp w' (weightAmp (labelWeight 1) f)) := by
    have hMul : weightAmp w' (weightAmp (labelWeight 1) f) =
        weightAmp (fun k => w' k * labelWeight 1 k) f := by
      funext k
      simp only [weightAmp, Complex.ofReal_mul, mul_smul]
    rw [hMul]
    exact (weightAmp_budget hf (hw'.mul (LabelBounds.measurable_labelWeight 1)) (hfW 2) hCost
      (fun k => by
        change |w' k * labelWeight 1 k| ≤ C * c.hbar * |labelWeight 2 k|
        rw [abs_mul, abs_of_nonneg (labelWeight_nonneg 1 k),
          abs_of_nonneg (labelWeight_nonneg 2 k)]
        exact hDom 1 k)).1
  let P := sharpAdditiveObservable w' hw'
  let D := S.displacement (L • f)
  let g (t : ℝ) : ℂ := (((L⁻¹)^2 * t - newtonReading f L r w : ℝ) : ℂ)
  have hg : Measurable g := ((measurable_const.mul measurable_id).sub_const _).complex_ofReal
  have hPair := (movingCore_additive_centered_pair S c.quantum hw' hf (hfW 1) hfw hfw₁
    (β := 1) (inv_pos.mpr hL) hX A B hA hB v).1
  have hGraph : Graph ((P.spectral S).mult g) (D v.1) (D (T v).1) := by
    simpa only [P, D, g, w', T, inv_inv, one_mul, Complex.ofReal_one, one_smul, newtonReading]
      using hPair
  let Q := sharpAdditiveObservable (fun k => w' (L • k)) (hw'.comp (measurable_const_smul L))
  have hTransport : Transported (P.spectral S) (Q.spectral S) (S.scaling L) :=
    fun _ hs x => (newton_band_scaling S hw' hL hs x).symm
  have hWave : Graph ((Q.spectral S).mult g) (U v.1) (U (T v).1) :=
    (transportGraph hTransport hg (D v.1) (D (T v).1)).mp hGraph
  filter_upwards [(Q.spectral_graph S hg (U v.1) (U (T v).1)).mp hWave n] with k hk
  change S.wave n (U (T v).1) k =
    g (∑ j, w' (L • k j)) • S.wave n (U v.1) k at hk
  have hReading : (L⁻¹)^2 * (∑ j, w' (L • k j)) = (∑ j, w (k j)) / r := by
    rw [inv_pow, div_eq_mul_inv, mul_comm ((L^2)⁻¹)]
    exact (newton_pulled_weight (c := c) hL hr hw hW).2.2 k
  simpa only [g, hReading] using hk

end QG.Scalar.Fields
