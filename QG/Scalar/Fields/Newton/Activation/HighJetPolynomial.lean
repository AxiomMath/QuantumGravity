import QG.Scalar.Fields.Newton.Readings.HighSecondPolynomial
import QG.Scalar.Fields.Newton.Activation.HighJetSandwich
import QG.Scalar.Fields.Newton.Activation.HighTaylorRegular
import QG.Scalar.Fields.Newton.Activation.HighTaylorOrder

/-! The saturation and slack polynomials evaluated on the actual measured operators. -/

noncomputable section

open Filter Set
open scoped Polynomial ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (completedSectors.fock c.hbar).energy
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core
variable {I : Set ℝ} {L : ℕ → ℝ} {y : ℕ → ℝ → Amp}
    {T U : ℕ → Op completedHilbert} {t u : ℕ → Amp → ℝ}
    {B D W Q : ℕ → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}

/-- The degree of the fitted polynomial can vary with the scale. The
reference derivatives need only control each fixed order eventually. -/
theorem HighJet.polynomial (h : HighJet c I L y T t) (hL : Tendsto L atTop atTop)
    (hI : IsCompact I) (hNonempty : I.Nonempty) {d : ℝ} (hd : 0 < d)
    {g : ℕ → ℝ → ℝ} (hg : ∀ n, ContDiff ℝ ∞ (g n)) (p : ℕ → ℝ[X])
    (hPrice : ∀ k, subpower atTop (Real.log ∘ L)
      (fun n => highPolynomialPrice d (g n) k) 0)
    (hStage : ∀ k : ℕ, 3 ≤ k → ∀ᶠ n in atTop, ∀ s ∈ I,
      let x := t n (toAmp c (y n s))
      ∃ R, IsSelfAdjoint (T n) ∧ ‖T n‖ ≤ R ∧
        (∀ z ∈ Icc (-R) R, |(p n).eval z| ≤ 2) ∧
        (∀ j ≤ k, ∀ z ∈ Icc (-d) d,
          |iteratedDeriv j (p n).eval z - iteratedDeriv j (g n) z| ≤ 1) ∧
        |x| ≤ d ∧ (R ≤ d ∨ |x| ≤ d/2)) :
    HighJet c I L y (fun n => Polynomial.aeval (T n) (p n))
      (fun n f => (p n).eval (t n f)) := by
  obtain ⟨B,D,hVar,hSecond,h⟩ := h
  let x (n : ℕ) (s : ℝ) := t n (toAmp c (y n s))
  let a (n : ℕ) (s : ℝ) := highPolynomialCoefficient (p n) (x n s)
  let Y (n : ℕ) (s : ℝ) := T n - x n s • 1
  let Z (n : ℕ) := Polynomial.aeval (T n) (p n)
  let C (n k : ℕ) := highPolynomialPrice d (g n) k
  have hTest (k : ℕ) (hk : 3 ≤ k) :
      ∀ᶠ n in atTop, ∀ s ∈ I, ‖Z n‖ ≤ C n k ∧ (∀ j < k, |a n s j| ≤ C n k) ∧
        ∀ w : completedHilbert.E,
          ‖Z n w - (∑ j ∈ Finset.range k, a n s j • (Y n s)^j) w‖ ≤
            C n k * ‖((Y n s)^k) w‖ := by
    filter_upwards [hStage k hk] with n hn
    intro s hs
    obtain ⟨R,hT,hNorm,hBound,hJets,hx,hMargin⟩ := hn s hs
    exact high_polynomial_stage hd (hg n) hk (p n) hT hNorm hBound hJets hx hMargin
  have hA (j : ℕ) : HighScalar I L (fun n s => a n s j) := by
    refine ⟨⟨_,hPrice (j+3),?_⟩,?_⟩
    · filter_upwards [hTest (j+3) (by omega)] with n hn
      exact fun s hs => (hn s hs).2.1 j (by omega)
    · exact h.continuous.mono fun n hn =>
        (highPolynomialCoefficient_continuous (p n) j).comp_continuousOn hn
  have hNorm : subpower atTop L (fun n => ‖Z n‖) 0 := by
    obtain ⟨s,hs⟩ := hNonempty
    refine high_subpower_mono (high_subpower_log hL (hPrice 3)) ?_
    filter_upwards [hTest 3 le_rfl] with n hn
    exact (abs_of_nonneg (norm_nonneg _)).trans_le (hn s hs).1
  let U (n : ℕ) (s : ℝ) := (a n s 1:ℂ) • B n s
  let Q (n : ℕ) (s : ℝ) := (a n s 1:ℂ) • D n s + (a n s 2:ℂ) • (B n s * B n s)
  have hQ : HighQuadratic c I L Q := by
    have hSquare : HighQuadratic c I L (fun n s => B n s * B n s) := high_line_square hL h
    exact (h.forms.smul (hA 1) hL hI).add (hSquare.smul (hA 2) hL hI) hL
  let e (n : ℕ) : ℂ := ((L n)⁻¹:ℝ)
  have hOrders (k : ℕ) (hk : 3 ≤ k) :
      HighOrder c I L 1 (fun n s => e n • U n s) ∧
      HighOrder c I L 2 (fun n s => (e n)^2 • Q n s) ∧
      ∃ P : ℕ → ℝ → EndJ, (∀ᶠ n in atTop, ∃ b, BroadRegular J I b (P n)) ∧
        HighOrder c I L 3 (fun n s =>
          P n s - (Complex.ofReal ((p n).eval (x n s)) • 1 + e n • U n s + (e n)^2 • Q n s)) ∧
        HighApprox c I L y Z k P := by
    obtain ⟨P,hReg,hP,hCol⟩ := h.expansion k hk
    let A (n : ℕ) (s : ℝ) := P n s - (x n s:ℂ) • (1 : EndJ)
    have hCent : HighOrder c I L 1 A := (h.centered hL hP).1
    have hRem : HighOrder c I L 3 (fun n s =>
        A n s - (e n • B n s + (e n)^2 • D n s)) := by
      refine hP.congr (.of_forall fun n s _ => ?_)
      dsimp only [A,x,e]
      rw [add_assoc,sub_sub]
    obtain ⟨h₁,h₂,h₃⟩ := high_taylor_order (u := a) hL hk
      (fun j _ => (hA j).price hL) h.first h.second hCent hRem
    refine ⟨h₁,h₂,fun n s => ∑ j ∈ Finset.range k, (a n s j:ℂ) • (A n s)^j,
      ?_,?_,high_approx_taylor (u := a) hL hk (hCol.centered x) hCent
        (h.centered_price hL) (high_subpower_log hL (hPrice k)) ?_⟩
    · filter_upwards [hReg,h.continuous] with n hn hc
      obtain ⟨m,hm⟩ := hn
      exact high_regular_taylor (completedSectors.joint_nonnegative c.quantum zero_le_one)
        hI hm hc (p n) k
    · refine h₃.congr (.of_forall fun n s _ => ?_)
      dsimp only [a,U,Q]
      rw [highPolynomialCoefficient_zero]
    · exact (hTest k hk).mono fun _ hn s hs => (hn s hs).2
  have hVal : HighScalar I L (fun n s => (p n).eval (x n s)) := by
    simpa only [a,highPolynomialCoefficient_zero] using hA 0
  have hDeriv : HighScalar I L (fun n s => deriv (p n).eval (x n s)) := by
    simpa only [a,highPolynomialCoefficient_one] using hA 1
  have hLead := hOrders 3 le_rfl
  refine ⟨U,Q,?_,?_,hNorm,hVal.bound,hVal.continuous,?_,(hA 1).regular hI h.regular,
    hQ.1,hQ.2,hLead.1,hLead.2.1,fun k hk => (hOrders k hk).2.2⟩
  · filter_upwards [hVar,(hA 1).continuous,(hA 2).continuous] with n hv h₁ h₂
    obtain ⟨u,hu,hB⟩ := hv.1
    exact ⟨(hv.smul h₁).1,(hv.2.smul h₁).add ((HighHessian.product hu hu hB hB).smul h₂)⟩
  · obtain ⟨_,_,hB⟩ := h.line
    filter_upwards [hSecond,hB] with n hn hb s hs
    obtain ⟨_,hp,_⟩ := hb s hs
    exact (hn s hs).polynomial hp (p n)
  · simpa only [U,a,highPolynomialCoefficient_one,x] using high_polynomial_line hL h p hDeriv.bound

end QG.Scalar.Fields
