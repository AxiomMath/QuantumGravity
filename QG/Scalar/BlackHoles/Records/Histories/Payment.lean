import QG.Scalar.BlackHoles.Records.Histories.ClockAverage
import QG.Scalar.BlackHoles.Records.OpticalTransport.DrivenMass
import QG.Scalar.BlackHoles.Records.Histories.EnergyBalance

/-! The bare payment measured by the actual run differs from the
clock-averaged history payment by its complete comparison error. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.RecordTape Witness Recognition
open ScalarModel.BH.Driven (Mesh Path price)
open Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {z : Q.Settings}

def historyPayment (Q : Plan M A i h d ε C δ) (z : Q.Settings)
    (l : Q.timing.Port) (ρ : ℝ) : ℂ :=
  ∑ π : Path Q.timing,
    (↑(price Q.timing l * ((π l).val : ℝ)) : ℂ) *
      loadedPair Q.timing Q.load z π (ket (0 : Fin 3)) (ket (0 : Fin 3)) ρ

theorem historyPayment_average (Q : Plan M A i h d ε C δ) (l : Q.timing.Port) (ρ : ℝ) :
    uniformAverage (fun z => historyPayment Q z l ρ) =
      (↑(∑ π : Path Q.timing, price Q.timing l * ((π l).val : ℝ) *
        ScalarModel.BH.Driven.probability Q.timing π) : ℂ) := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have hv : ‖ket (0 : Fin 3)‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 3) ℂ).norm_eq_one 0
  simp only [historyPayment, stepAverage_sum, stepAverage_mul_left, loadedPair_average Q.timing
    Q.load hR, inner_self_eq_norm_sq_to_K, hv, RCLike.ofReal_one, one_pow, mul_one,
    Complex.ofReal_sum, Complex.ofReal_mul]

variable (V : Run Q z)

theorem offsetAverage_payment (W : QG.Canonical.GuideOffset.Window Q.radiation ε)
    (D : Channel Letters Q.tape.H) (hD : offsetAverage V.inverse Q.dial D.pull)
    (l : Q.timing.Port) :
    (∑ s : Q.tape.String, payment Q l s * ((stateAt 0).read (D.pull (diag s))).re) =
      (∫ ρ, historyPayment Q z l ρ ∂dialMeasure Q.dial).re := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  let g (n : Q.timing.Port → ℕ) : ℂ := (↑(price Q.timing l * (n l : ℝ)) : ℂ)
  let T := tapeStatistic (fun s => (payment Q l s : ℂ))
  let v : Letters.E := ket (0 : Fin 3)
  have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℂ).norm_eq_one 0
  have he : (stateAt (0 : Fin 3)).read (D.pull T) = ⟪v,D.pull T v⟫_ℂ := pureRead v hv _
  rw [← read_tapeStatistic_re, show tapeStatistic (fun s => (payment Q l s : ℂ)) = T from rfl,
    he, offsetAverage_dialEntry Q.load Q.radiation V.inverse Q.dial hD]
  congr 1
  apply integral_congr_ae
  filter_upwards [dialMeasure_ae_window Q.dial hR] with ρ hρ
  rw [comparison_read_eq V.inverse W hρ]
  exact comparison_statistic Q.load V.inverse.oldInput W z g ρ v v

theorem barePay_history_error (W : QG.Canonical.GuideOffset.Window Q.radiation ε)
    (D : Channel Letters Q.tape.H) (hD : offsetAverage V.inverse Q.dial D.pull)
    {e B₀ : ℝ} (he : ErrorLE V.read.record.pull D.pull e) (hB : 0 < B₀)
    (l : Q.timing.Port) (hpay : ∀ s, |payment Q l s| ≤ B₀) :
    |barePay V l - (∫ ρ, historyPayment Q z l ρ ∂dialMeasure Q.dial).re| ≤ B₀ * e := by
  rw [← offsetAverage_payment V W D hD l, barePay, ← read_tapeStatistic_re,
    ← read_tapeStatistic_re, ← Complex.sub_re]
  have hp (s : Q.tape.String) : ‖(payment Q l s : ℂ)‖ ≤ B₀ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hpay s
  exact (Complex.abs_re_le_norm _).trans
    (tapeStatistic_error he (stateAt (0 : Fin 3)) (fun s => (payment Q l s : ℂ)) hB hp)

end QG.Scalar.Records
