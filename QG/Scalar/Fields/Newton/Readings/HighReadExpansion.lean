import QG.Scalar.Fields.Newton.Readings.HighSecondRead
import QG.Scalar.Fields.Newton.Activation.HighJet
import QG.Scalar.Fields.Newton.Spin.HighRawOrder
import QG.Scalar.Fields.Newton.Readings.HighReadCost
import QG.Scalar.Fields.Newton.Readings.HighReadSmooth
import QG.Scalar.Fields.Newton.Readings.HighReadGradient
import QG.Scalar.Fields.Newton.Readings.HighReadCurvature

/-! Physical reading expansions from fixed-order prices on the same curve. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (completedSectors.fock c.hbar).energy
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

private theorem high_read_scaled_radius {l R : ℝ} (hl : 1 ≤ l)
    (hR : R ≤ l^(41/100:ℝ)) : l⁻¹ * Real.sqrt R ≤ 1 := by
  have hl₀ := zero_lt_one.trans_le hl
  rw [inv_mul_le_iff₀ hl₀, mul_one, Real.sqrt_le_left hl₀.le, ← Real.rpow_two]
  exact hR.trans (Real.rpow_le_rpow_of_exponent_le hl (by norm_num))

/-- The physical operator has the fixed first and quadratic reading
layers and the exact ordered Taylor polynomial at every requested
precision, with all prices taken from the supplied curve estimates. -/
theorem high_read_expansion {d : ℕ} {I : Set ℝ} {L r K B : ℕ → ℝ}
    {y : ℕ → ℝ → Amp} {T : ℕ → Op completedHilbert} {g : ℕ → (Fin d → ℝ) → ℝ}
    {w : ℕ → Fin d → Space3 → ℝ} {A : ℕ → Fin d → EndJ} {U : ℕ → Fin d → ℝ → EndJ}
    {C : ℕ → ℕ → ℝ}
    (hI : IsCompact I) (hL : Tendsto L atTop atTop)
    (hOp : subpower atTop L (fun n => ‖T n‖) 0)
    (hData : ∀ᶠ n in atTop,
      ContDiff ℝ ∞ (g n) ∧
      (∀ m k, |g n (newtonReadings (r n) (w n) (n := m) k)| ≤ B n) ∧
      (∀ (z : completedHilbert.E) m, ∀ᵐ k ∂volume,
        completedSectors.wave m (T n z) k =
          (g n (newtonReadings (r n) (w n) k) : ℂ) • completedSectors.wave m z k) ∧
      (∃ hw', HighReadCurve c (L n) (r n) (w n) hw' I (fun s => toAmp c (y n s)) (K n) (A n) (U n)) ∧
      BroadSmoothCurve I (fun s => toAmp c (y n s)) ∧
      (∃ κ ≥ (0 : ℝ), ∀ j k, |newtonPulledWeight (L n) (r n) (w n j) k| ≤ κ * (c.hbar * ‖k‖)) ∧
      (∃ ρ : Fin d → ℝ, ∀ j,
        (ρ j = 0 ∧ ∃ M : ℝ, ∀ k, newtonPulledWeight (L n) (r n) (w n j) k ≠ 0 → ‖k‖ ≤ M) ∨
        (∀ k, newtonPulledWeight (L n) (r n) (w n j) k = ρ j * (c.hbar * ‖k‖))))
    (hC : ∀ n p, 1 ≤ C n p)
    (hPay : ∀ p, subpower atTop (Real.log ∘ L) (fun n => C n p) 0)
    (hCost : ∀ᶠ n in atTop, ∀ s ∈ I, ∀ p,
      HighReadCost c (g n) (L n) (r n) (w n) (toAmp c (y n s)) (A n) (fun j => U n j s) p (B n) (C n p)) :
    HighJet c I L y T
      (fun n a => g n (fun j => newtonReading a (L n) (r n) (w n j))) := by
  let f (n : ℕ) (s : ℝ) := toAmp c (y n s)
  let x (n : ℕ) (s : ℝ) (j : Fin d) := newtonReading (f n s) (L n) (r n) (w n j)
  let u (n : ℕ) (s : ℝ) (j : Fin d) :=
    Complex.I • weightAmp (newtonPulledWeight (L n) (r n) (w n j)) (f n s)
  let t (n : ℕ) (a : Amp) := g n (fun j => newtonReading a (L n) (r n) (w n j))
  let F (n : ℕ) (s : ℝ) := newtonReadLayer (g n) (x n s) (fun j => U n j s) 1
  let Q (n : ℕ) (s : ℝ) :=
    newtonReadLayer (g n) (x n s) (A n) 1 + newtonReadLayer (g n) (x n s) (fun j => U n j s) 2
  let P (k n : ℕ) (s : ℝ) :=
    newtonReadPolynomial (g n) (x n s)
      (fun j => (((L n)⁻¹ : ℝ) : ℂ) • U n j s + (((L n)⁻¹ : ℝ) : ℂ)^2 • A n j) k
  have hJ : (J).nonnegative := completedSectors.joint_nonnegative c.quantum zero_le_one
  have hSmooth : ∀ᶠ n in atTop, ContinuousOn (fun s => t n (f n s)) I ∧
      BroadRegular J I 1 (F n) ∧ BroadRegular J I 2 (Q n) ∧ ∀ k, BroadRegular J I k (P k n) := by
    filter_upwards [hData] with n hn
    obtain ⟨hg, _, _, ⟨hw', hCurve⟩, _⟩ := hn
    obtain ⟨hScalar, hFirst, hSecond, hPoly⟩ := hCurve.smooth hI (g n) hg
    exact ⟨hScalar, hFirst, hSecond, fun k => hPoly (((L n)⁻¹ : ℝ) : ℂ) k⟩
  refine ⟨F, Q, ?_, ?_, ⟨hOp, ?_, hSmooth.mono (fun _ hn => hn.1), ?_,
    hSmooth.mono (fun _ hn => hn.2.1), ?_, ?_, ?_, ?_, ?_⟩⟩
  · filter_upwards [hData] with n hn
    obtain ⟨hg, _, _, ⟨_, hCurve⟩, hf, ⟨κ, hκ, hW⟩, ρ, hSupp⟩ := hn
    obtain ⟨hc, R, hR, hH⟩ := hCurve.hessian hg hf hκ hW ρ hSupp
    exact ⟨hCurve.gradient hg (hCurve.directions hf hκ hW), _, R, hc, hR, hH⟩
  · filter_upwards [hData] with n hn
    obtain ⟨hg, _, _, ⟨_, hCurve⟩, hf, ⟨κ, hκ, hW⟩, _⟩ := hn
    exact hCurve.second hg hf hκ hW
  · exact ⟨fun n => C n 0, hPay 0, hCost.mono (fun n hn s hs => (hn s hs 0).scalar)⟩
  · refine ⟨C, hPay, ?_⟩
    filter_upwards [hCost] with n hn
    intro s hs
    exact ⟨newtonReadDirection (g n) (x n s) (u n s), (hn s hs 321).line,
      fun p => (hn s hs p).label⟩
  · filter_upwards [hCost, hSmooth] with n hn hReg
    have hQ := hReg.2.2.1
    refine ⟨fun s hs => (hn s hs 0).symmetric, hQ.1, ?_, ?_⟩
    · intro m
      obtain ⟨M, hM, hGraph⟩ := hQ.2 m
      exact ⟨M, hM, fun s hs => movingCoreBound_mono_input hJ (by omega) hM (hGraph s hs)⟩
    · intro p _
      exact ⟨C n p, zero_le_one.trans (hC n p), fun s hs => (hn s hs p).form J (Or.inl rfl)⟩
  · intro p _
    exact ⟨fun n => C n p, hPay p, hCost.mono (fun n hn s hs => (hn s hs p).form)⟩
  · intro m
    refine ⟨m+1, fun ξ hξ => ?_⟩
    filter_upwards [hCost, high_log_price hL (hPay m) hξ, hL.eventually_ge_atTop 1] with n hn hPrice hl
    intro s hs G R hG hRmax D v hv
    have hR₀ : 0 ≤ R := zero_le_one.trans (hG.elim And.right (fun h => h.2.ge))
    have he : 0 ≤ (L n)⁻¹ := inv_nonneg.mpr (zero_le_one.trans hl)
    have hNorm : ‖(((L n)⁻¹ : ℝ) : ℂ)‖ = (L n)⁻¹ :=
      (Complex.norm_real _).trans (Real.norm_of_nonneg he)
    have h := (((hn s hs m).order G R hG (high_read_scaled_radius hl hRmax) m le_rfl).1 v hv).smul
      (((L n)⁻¹ : ℝ) : ℂ)
    rw [hNorm] at h
    rw [LinearMap.smul_apply, Submodule.coe_smul]
    refine h.mono hR₀ ?_
    rw [pow_one]
    calc
      _ = C n m * ((L n)⁻¹ * Real.sqrt R) * D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPrice
        (mul_nonneg he (Real.sqrt_nonneg _))) ((norm_nonneg _).trans hv.norm)
  · intro m
    refine ⟨m+2, fun ξ hξ => ?_⟩
    filter_upwards [hCost, high_log_price hL (hPay m) hξ, hL.eventually_ge_atTop 1] with n hn hPrice hl
    intro s hs G R hG hRmax D v hv
    have hR₀ : 0 ≤ R := zero_le_one.trans (hG.elim And.right (fun h => h.2.ge))
    have hNorm : ‖(((L n)⁻¹ : ℝ) : ℂ)‖ = (L n)⁻¹ :=
      (Complex.norm_real _).trans (Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hl)))
    have h := (((hn s hs m).order G R hG (high_read_scaled_radius hl hRmax) m le_rfl).2.1 v hv).smul
      ((((L n)⁻¹ : ℝ) : ℂ)^2)
    rw [norm_pow, hNorm] at h
    rw [LinearMap.smul_apply, Submodule.coe_smul]
    refine h.mono hR₀ ?_
    calc
      _ = C n m * ((L n)⁻¹ * Real.sqrt R)^2 * D := by rw [mul_pow, Real.sq_sqrt hR₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPrice
        (sq_nonneg _)) ((norm_nonneg _).trans hv.norm)
  · intro k hk
    refine ⟨P k, hSmooth.mono (fun n hn => ⟨k, hn.2.2.2 k⟩), ?_, ?_⟩
    · intro m
      let p := max m k
      refine ⟨m+k, fun ξ hξ => ?_⟩
      filter_upwards [hCost, high_log_price hL (hPay p) hξ, hL.eventually_ge_atTop 1] with n hn hPrice hl
      intro s hs G R hG hRmax D v hv
      have hR₀ : 0 ≤ R := zero_le_one.trans (hG.elim And.right (fun h => h.2.ge))
      have hSmall := high_read_scaled_radius hl hRmax
      have h := ((hn s hs p).order G R hG hSmall m (le_max_left _ _)).2.2 k hk (le_max_right _ _) v hv
      exact h.mono hR₀ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPrice
        (pow_nonneg (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hl)) (Real.sqrt_nonneg _)) _))
        ((norm_nonneg _).trans hv.norm))
    · intro φ hφ s hs _ R D v hv ξ hξ
      filter_upwards [hφ.eventually hData, hφ.eventually hCost, hs, hv.1,
        high_inputs_ball hv (k+1), hφ.eventually (high_log_price hL (hPay k) hξ),
        hφ.eventually (hL.eventually_ge_atTop 1)] with n hData' hCost' hs' hRange hBall hPrice hl
      obtain ⟨_, hBound, hWave, _⟩ := hData'
      let l := L (φ n)
      let V := pulseLabFrame (base c) completedSectors l (l • f (φ n) (s n))
      let q := l⁻¹ * Real.sqrt (R n)
      have hSmall : q ≤ 1 := high_read_scaled_radius hl hRange.2.1
      have hq : 0 ≤ q := mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hl)) (Real.sqrt_nonneg _)
      have h := (hCost' (s n) hs' k).remainder k hk le_rfl hRange.1 hSmall (T (φ n))
        hBound (v n) hBall (hWave (V (v n).val))
      have hD := (norm_nonneg _).trans hBall.norm
      refine h.trans ?_
      calc
        _ ≤ l^ξ * q^(k+1) * D n := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hPrice (pow_nonneg hq _)) hD
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hq hSmall (Nat.le_succ _)) (Real.rpow_nonneg (zero_le_one.trans hl) _)) hD

end QG.Scalar.Fields
