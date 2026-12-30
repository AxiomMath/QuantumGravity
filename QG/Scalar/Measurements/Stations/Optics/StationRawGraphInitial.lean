import QG.Scalar.Geometry.Flow.WordNorm
import QG.Scalar.Measurements.Stations.Pulses.StationPrefixPerturb

/-! Convert the station graph bounds at orders zero and four into energy bounds. -/

noncomputable section

open QG.ScalarModel QG.Boson

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open private prefixNorm_add from QG.Scalar.Measurements.Stations.Pulses.StationPrefixPerturb
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Split the multiplier at the array frequency. The fourth-order bound
controls the upper part for each energy order through three. -/
theorem stationRawGraph_initial (c : Constants) {b n C : ℝ} (hb : 0 < b) (hn : 0 < n)
    (hω : 1 ≤ n/b) {f : Amp} (hf : Amplitude f) (h₀ : normAmp f ≤ C)
    (h₄ : Amplitude (weightedAmp f (fun p => (1+b*‖p‖)^4)))
    (hBound : normAmp (weightedAmp f (fun p => (1+b*‖p‖)^4)) ≤ n^4*C)
    (l : ℕ) (hl : l ≤ 3) :
    let ω := n/b
    X l (toEnergy c f) ∧ xNorm l (toEnergy c f) ≤
      16*Real.sqrt c.hbar*C*ω^l*Real.sqrt ω := by
  intro ω
  have hω₀ : 0 ≤ ω := zero_le_one.trans hω
  have hωpos : 0 < ω := zero_lt_one.trans_le hω
  have hbω : b*ω = n := by dsimp only [ω]; field_simp
  let w (p : Space3) := bracket p^l * Real.sqrt (c.hbar*‖p‖)
  let u (p : Space3) := 1 + (1+b*‖p‖)^4/n^4
  let D := 8*Real.sqrt c.hbar*ω^l*Real.sqrt ω
  have hD : 0 ≤ D := by unfold D; positivity
  have hu (p : Space3) : 0 < u p := by unfold u; positivity
  have hW (p : Space3) : 0 ≤ w p := by unfold w bracket; positivity
  have hMul (p : Space3) (s : ℝ) (hs : 1 ≤ s) (hp : ‖p‖ ≤ ω*s) :
      w p ≤ D*s^(l+1) := by
    have hs₀ := zero_le_one.trans hs
    have hOne : 1 ≤ ω*s := hω.trans (le_mul_of_one_le_right hω₀ hs)
    have hBr : bracket p ≤ 1+‖p‖ := by
      unfold bracket
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by nlinarith only [norm_nonneg p]⟩
    have hBr' : bracket p ≤ 2*ω*s := by linarith only [hBr,hOne,hp]
    have hsSquare : s ≤ s^2 := by
      simpa only [pow_two] using le_mul_of_one_le_right hs₀ hs
    have hSqrt : Real.sqrt ‖p‖ ≤ Real.sqrt ω*s := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt hω₀]
      exact hp.trans (mul_le_mul_of_nonneg_left hsSquare hω₀)
    calc
      w p ≤ (2*ω*s)^l * (Real.sqrt c.hbar*(Real.sqrt ω*s)) := by
        unfold w
        rw [Real.sqrt_mul c.quantum.le]
        exact mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hBr' _)
          (mul_le_mul_of_nonneg_left hSqrt (Real.sqrt_nonneg _)) (by positivity) (by positivity)
      _ = (2:ℝ)^l * (Real.sqrt c.hbar*ω^l*Real.sqrt ω*s^(l+1)) := by
        rw [mul_pow,mul_pow,pow_succ]
        ring
      _ ≤ 8 * (Real.sqrt c.hbar*ω^l*Real.sqrt ω*s^(l+1)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl).trans_eq (by norm_num)
      _ = D*s^(l+1) := by unfold D; ring
  have hPoint (p : Space3) : w p ≤ D*u p := by
    by_cases hp : ‖p‖ ≤ ω
    · have hLow := hMul p 1 le_rfl (by simpa only [mul_one] using hp)
      rw [one_pow,mul_one] at hLow
      exact hLow.trans (le_mul_of_one_le_right hD (by unfold u; exact le_add_of_nonneg_right (by positivity)))
    · let s := (1+b*‖p‖)/n
      have hn' : n ≤ 1+b*‖p‖ := by
        rw [← hbω]
        exact (mul_le_mul_of_nonneg_left (le_of_not_ge hp) hb.le).trans (le_add_of_nonneg_left zero_le_one)
      have hs : 1 ≤ s := (le_div_iff₀ hn).mpr (by simpa only [one_mul] using hn')
      have hR : ‖p‖ ≤ ω*s := by
        rw [show ω*s = (1+b*‖p‖)/b by dsimp only [ω,s]; field_simp]
        apply (le_div_iff₀ hb).mpr
        rw [mul_comm ‖p‖ b]
        exact le_add_of_nonneg_left zero_le_one
      have hP := pow_le_pow_right₀ hs (show l+1 ≤ 4 by omega)
      exact ((hMul p s hs hR).trans (mul_le_mul_of_nonneg_left hP hD)).trans
        (mul_le_mul_of_nonneg_left (by
          rw [show s^4 = (1+b*‖p‖)^4/n^4 by unfold s; rw [div_pow]]
          exact le_add_of_nonneg_left (zero_le_one : (0:ℝ) ≤ 1)) hD)
  let high := weightedAmp f (fun p => (1+b*‖p‖)^4)
  let U := weightedAmp f u
  have hU : U = f + (n^4)⁻¹ • high := by
    funext p
    change (1+(1+b*‖p‖)^4/n^4) • f p =
      f p + (n^4)⁻¹ • ((1+b*‖p‖)^4 • f p)
    rw [add_smul,one_smul,smul_smul,div_eq_inv_mul]
  have hInv : 0 ≤ (n^4)⁻¹ := by positivity
  have hUValid : Amplitude U := hU.symm ▸ amplitude_add hf (QG.Scalar.Fields.line_valid h₄ _)
  have hUNorm : normAmp U ≤ 2*C := by
    rw [hU]
    have hInvNorm : normAmp ((n^4)⁻¹ • high) ≤ C := by
      rw [normAmp_real_smul _ h₄, abs_of_nonneg hInv]
      exact (mul_le_mul_of_nonneg_left hBound hInv).trans_eq (by
        rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hn.ne'),one_mul])
    exact (prefixNorm_add hf (QG.Scalar.Fields.line_valid h₄ _)).trans
      ((add_le_add h₀ hInvNorm).trans_eq (by ring))
  let v (p : Space3) := w p/u p
  have hv : Measurable v := by unfold v w u bracket; fun_prop
  have hvB (p : Space3) : |v p| ≤ D*bracket p^0 := by
    rw [pow_zero,mul_one,show v p = w p/u p from rfl,abs_of_nonneg (div_nonneg (hW p) (hu p).le)]
    exact (div_le_iff₀ (hu p)).mpr (hPoint p)
  have hx : X 0 U := by
    have he : xWeight 0 U = U := by
      funext p
      simp only [xWeight,weightedAmp,pow_zero,one_smul]
    simpa only [X,he] using hUValid
  have he : xWeight l (toEnergy c f) = weightedAmp U v := by
    funext p
    change bracket p^l • (Real.sqrt (c.hbar*‖p‖) • f p) = (w p/u p) • (u p • f p)
    rw [smul_smul,smul_smul,div_mul_cancel₀ _ (hu p).ne']
  obtain ⟨hValid,hNorm⟩ := weighted_amplitude_of_X hx hv hvB
  rw [xNorm_zero_eq_normAmp] at hNorm
  constructor
  · change Amplitude (xWeight l (toEnergy c f))
    rw [he]
    exact hValid
  · rw [xNorm,he]
    exact (hNorm.trans (mul_le_mul_of_nonneg_left hUNorm hD)).trans_eq (by unfold D; ring)

end QG.Scalar.Measurements.Stations
