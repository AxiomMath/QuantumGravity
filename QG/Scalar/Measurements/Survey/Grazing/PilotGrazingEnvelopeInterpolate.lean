import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingEnvelopeCompact
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! A compact family of envelopes tolerates scalar amplification when its
members have a correspondingly small squared L² norm. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MeasureTheory Set QG.ScalarModel
open scoped ContDiff FourierTransform SchwartzMap

set_option autoImplicit false
set_option maxHeartbeats 1000000

private abbrev Envelope := 𝓢(Space3, ℂ)

private theorem product_le_square_sum (x y : ℝ) : x*y ≤ x^2 + y^2 := by
  nlinarith only [sq_nonneg (x-y), sq_nonneg x, sq_nonneg y]

/-- Interpolating a Fourier derivative against uniform Schwartz decay controls
every seminorm of the amplified envelope. -/
theorem pilotGrazingEnvelopeInterpolate {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧
    ∀ (a : ℝ), 1 ≤ a → ∀ f ∈ U, a^8 * (∫ x, ‖f x‖^2) ≤ 1 → (a:ℂ) • f ∈ V := by
  let inverse := FourierTransform.fourierInvCLM ℂ Envelope
  let W := U ∪ inverse '' U
  have hW : IsCompact W := hU.union (hU.image inverse.continuous)
  have hBounds (q : ℕ × ℕ) :
      ∃ B : ℝ, ∀ f ∈ W, schwartzSeminormFamily ℝ Space3 ℂ q f ≤ B := by
    have hContinuous := (schwartz_withSeminorms ℝ Space3 ℂ).continuous_seminorm q
    obtain ⟨B, hB⟩ := hW.bddAbove_image hContinuous.continuousOn
    exact ⟨B, fun f hf => hB ⟨f, hf, rfl⟩⟩
  choose B hB using hBounds
  let weight (x : Space3) := 1 + ‖x‖
  have hWeight (x : Space3) : 0 < weight x := by dsimp [weight]; positivity
  let decay (x : Space3) := ((weight x)^2)⁻¹
  have hDecay : Integrable (fun x => (decay x)^2) volume := by
    have hEq (x : Space3) : (1 + ‖x‖) ^ (-(4 : ℝ)) = (decay x)^2 := by
      rw [Real.rpow_neg (by positivity)]
      calc
        _ = (((1 + ‖x‖) ^ (4:ℕ))⁻¹) := congrArg Inv.inv (Real.rpow_natCast _ 4)
        _ = _ := by simp only [decay, weight, inv_pow, ← pow_mul]
    simpa only [hEq] using (integrable_one_add_norm (μ := (volume : Measure Space3)) (r := 4)
      (by rw [show Module.finrank ℝ Space3 = 3 from finrank_euclideanSpace_fin]; norm_num))
  let J := ∫ x, (decay x)^2
  let C (q : ℕ) := (2:ℝ)^(q-1) * (B (0,0) + B (q,0))
  have hWeighted (q : ℕ) (g : Envelope) (hg : g ∈ W) (x : Space3) :
      (weight x)^q * ‖g x‖ ≤ C q := by
    have hPower := add_pow_le (zero_le_one : (0:ℝ) ≤ 1) (norm_nonneg x) q
    have hPoint (j : ℕ) : ‖x‖^j * ‖g x‖ ≤ B (j,0) := by
      simpa only [norm_iteratedFDeriv_zero] using
        (SchwartzMap.le_seminorm ℝ j 0 g x).trans (hB (j,0) g hg)
    calc
      _ ≤ (2:ℝ)^(q-1) * (1^q + ‖x‖^q) * ‖g x‖ :=
        mul_le_mul_of_nonneg_right hPower (norm_nonneg _)
      _ = (2:ℝ)^(q-1) * (‖x‖^0 * ‖g x‖ + ‖x‖^q * ‖g x‖) := by simp only [one_pow, pow_zero]; ring
      _ ≤ C q := mul_le_mul_of_nonneg_left (add_le_add (hPoint 0) (hPoint q)) (by positivity)
  let M (j : ℕ) := (1 + (C ((j+2)*2+2))^2) * J + 1
  let D (n : ℕ) := (2 * Real.pi)^n * ∑ j ∈ Finset.range (n+1), M j
  let S (q : ℕ × ℕ) := Real.sqrt (D q.2 * B (2*q.1,q.2))
  obtain ⟨V, hV, hBox⟩ := pilotGrazingEnvelopeCompact S
  refine ⟨V, hV, fun a ha f hf hSmall => hBox _ ?_⟩
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  let g := inverse f
  have hg : g ∈ W := Or.inr ⟨f,hf,rfl⟩
  have hInv : 𝓕 g = f := FourierTransform.fourier_fourierInv_eq f
  have hFourier : 𝓕 (g : Space3 → ℂ) = (f : Space3 → ℂ) := by
    rw [← SchwartzMap.fourier_coe, hInv]
  have hL2 : a^8 * (∫ x, ‖g x‖^2) ≤ 1 := by
    rwa [← SchwartzMap.integral_norm_sq_fourier g, hInv]
  have hL2Int : Integrable (fun x => ‖g x‖^2) volume :=
    (g.memLp 2 (volume : Measure Space3)).integrable_norm_pow (by decide)
  have hMoment (j : ℕ) : a^2 * (∫ x, ‖x‖^j * ‖g x‖) ≤ M j := by
    let K := C ((j+2)*2+2)
    have hMajor : Integrable (fun x => (1+K^2)*(decay x)^2 + a^8*‖g x‖^2) volume :=
      (hDecay.const_mul _).add (hL2Int.const_mul _)
    rw [← integral_const_mul]
    calc
      _ ≤ ∫ x, (1+K^2)*(decay x)^2 + a^8*‖g x‖^2 := by
        apply integral_mono ((g.integrable_pow_mul volume j).const_mul _) hMajor
        intro x
        let w := weight x
        let z := ‖g x‖
        let q := w^(j+2)
        let d := decay x
        have hw : 0 < w := hWeight x
        have hRecip : d*w^2 = 1 := inv_mul_cancel₀ (pow_pos hw _).ne'
        have hHigh : q^2*z ≤ K*d := by
          change (w^(j+2))^2*z ≤ K*(w^2)⁻¹
          rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hw _), ← pow_mul, mul_right_comm, ← pow_add]
          exact hWeighted _ g hg x
        calc
          _ ≤ a^2 * (w^j*z) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) j)
                (norm_nonneg _)) (sq_nonneg _)
          _ = d*(a^2*(q*z)) := by
            dsimp only [q]
            rw [pow_add]
            calc
              _ = (d*w^2) * (a^2 * (w^j*z)) := by rw [hRecip, one_mul]
              _ = _ := by ring
          _ ≤ d^2 + (a^2*(q*z))^2 := product_le_square_sum _ _
          _ = d^2 + (a^4*z)*(q^2*z) := by ring
          _ ≤ d^2 + ((a^4*z)^2 + (q^2*z)^2) :=
            add_le_add_right (product_le_square_sum _ _) _
          _ ≤ d^2 + ((a^4*z)^2 + (K*d)^2) :=
            add_le_add_right (add_le_add_right (pow_le_pow_left₀ (by positivity) hHigh 2) _) _
          _ = _ := by change _ = (1+K^2)*d^2 + a^8*z^2; ring
      _ = (1+K^2)*J + a^8*(∫ x, ‖g x‖^2) := by
        rw [integral_add (hDecay.const_mul _) (hL2Int.const_mul _), integral_const_mul, integral_const_mul]
      _ ≤ M j := add_le_add_right hL2 _
  have hDeriv (n : ℕ) (x : Space3) :
      a^2 * ‖iteratedFDeriv ℝ n (f : Space3 → ℂ) x‖ ≤ D n := by
    have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (g.smooth ⊤)
      (fun k j _ _ => g.integrable_pow_mul_iteratedFDeriv volume k j)
      (K := ⊤) (k := n) (n := 0) le_top le_top x
    simp only [pow_zero, one_mul, mul_one, zero_add, Finset.range_one, Finset.product_singleton,
      Finset.sum_map, Function.Embedding.sectL_apply] at h
    change ‖iteratedFDeriv ℝ n (𝓕 (g : Space3 → ℂ)) x‖ ≤
      (2*Real.pi)^n * ∑ j ∈ Finset.range (n+1),
        ∫ x, ‖x‖^j * ‖iteratedFDeriv ℝ 0 (g : Space3 → ℂ) x‖ at h
    simp only [hFourier, norm_iteratedFDeriv_zero] at h
    calc
      _ ≤ a^2 * ((2*Real.pi)^n * ∑ j ∈ Finset.range (n+1), ∫ x, ‖x‖^j * ‖g x‖) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = (2*Real.pi)^n * ∑ j ∈ Finset.range (n+1), a^2 * (∫ x, ‖x‖^j * ‖g x‖) := by
        rw [← Finset.mul_sum]
        ring
      _ ≤ D n := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hMoment j) (by positivity)
  rintro ⟨k,n⟩
  apply SchwartzMap.seminorm_le_bound ℝ k n _ (Real.sqrt_nonneg _)
  intro x
  have hPlain :
      ‖x‖^(2*k) * ‖iteratedFDeriv ℝ n (f : Space3 → ℂ) x‖ ≤ B (2*k,n) :=
    (SchwartzMap.le_seminorm ℝ (2*k) n f x).trans (hB (2*k,n) f (Or.inl hf))
  have hSq : (a * (‖x‖^k * ‖iteratedFDeriv ℝ n (f : Space3 → ℂ) x‖))^2 ≤ D n * B (2*k,n) := by
    calc
      _ = (a^2 * ‖iteratedFDeriv ℝ n (f : Space3 → ℂ) x‖) *
          (‖x‖^(2*k) * ‖iteratedFDeriv ℝ n (f : Space3 → ℂ) x‖) := by
        rw [show 2*k = k*2 from Nat.mul_comm _ _, pow_mul]
        ring
      _ ≤ _ := mul_le_mul (hDeriv n x) hPlain (by positivity)
        ((mul_nonneg (sq_nonneg a) (norm_nonneg _)).trans (hDeriv n x))
  change ‖x‖^k * ‖iteratedFDeriv ℝ n (fun y => (a:ℂ) • f y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (f.smooth n).contDiffAt, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg ha₀, mul_left_comm]
  exact Real.le_sqrt_of_sq_le hSq

end QG.Scalar.Measurements.Stations
