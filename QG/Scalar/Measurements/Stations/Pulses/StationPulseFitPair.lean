import QG.Scalar.Measurements.Stations.Pulses.StationPulseOdd
import QG.Scalar.Measurements.Stations.Pulses.StationPulseConjugateFit

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel

set_option autoImplicit false

/-- Apply the fitted conjugation estimate on a column and its exchange. -/
theorem stationPulseFitPair {H : Hilbert} {G : Spectrum H} {U : ℝ → Unitary H H}
    (hU : Stone G U) (F : Unitary H H) (hF : ∀ v, F (F v) = v)
    (B : Op H) (s : ℝ) (a b c d e f p q : H.E)
    {v a' b' c' d' e' f' i j k l m n : H.E}
    (ha : Graph G.operator v a') (hb : Graph G.operator (F v) b')
    (hc : Graph G.operator a' c') (hd : Graph G.operator (F a') d')
    (he : Graph G.operator b' e') (hf : Graph G.operator (F b') f')
    (hi : Graph G.operator c' i) (hj : Graph G.operator (F c') j)
    (hk : Graph G.operator d' k) (hl : Graph G.operator e' l)
    (hm : Graph G.operator (F e') m) (hn : Graph G.operator f' n)
    {r : ℝ} (ht : ‖B v - U (-s) (F (U s v))‖ ≤ r)
    (ht' : ‖B (F v) - U (-s) (F (U s (F v)))‖ ≤ r)
    (h₁ : |s| * (‖a' - (a + (s:ℂ) • p)‖ + ‖b' - (b + (s:ℂ) • q)‖) ≤ r)
    (h₂ : |s|^2 * (‖c'-c‖ + ‖d'-d‖ + ‖e'-e‖ + ‖f'-f‖) ≤ r)
    (h₃ : |s|^3 * (‖i‖ + ‖j‖ + ‖k‖ + ‖l‖ + ‖m‖ + ‖n‖) ≤ r) :
    let x := stationPulseX F a b
    let y := stationPulseY F p q d f
    let z := stationPulseZ F c d e f
    let E := (-Complex.I) • (B - unitaryOp F)
    ‖E v - ((2*(s:ℂ)) • F x + (2*(s:ℂ)^2) • F y +
      (2*Complex.I*(s:ℂ)^2) • F z)‖ ≤ 4*r ∧
    ‖E (F v) - ((-(2*(s:ℂ))) • x - (2*(s:ℂ)^2) • y +
      (2*Complex.I*(s:ℂ)^2) • z)‖ ≤ 4*r := by
  intro x y z E
  have haSwap : Graph G.operator (F (F v)) a' := by
    rw [hF]
    exact ha
  have hV := stationPulseConjugateFit hU F B s a b c d e p q ha hb hc hd he hi hj hk hl
  have hFV := stationPulseConjugateFit hU F B s b a e f c q p hb haSwap he hf hc hl hm hn hi
  obtain ⟨hOdd, hOddSwap, _, _⟩ := stationPulseOdd F hF a b c d e f p q s
  dsimp only at hV hFV hOdd hOddSwap
  rw [hOdd] at hV
  rw [hOddSwap] at hFV
  have hQuadratic : |s|^2/2 * (‖c'-c‖ + 2*‖d'-d‖ + ‖e'-e‖) ≤ r := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left ?_ (sq_nonneg |s|)).trans h₂
    linarith only [norm_nonneg (c'-c), norm_nonneg (e'-e), norm_nonneg (f'-f)]
  have hQuadraticSwap : |s|^2/2 * (‖e'-e‖ + 2*‖f'-f‖ + ‖c'-c‖) ≤ r := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left ?_ (sq_nonneg |s|)).trans h₂
    linarith only [norm_nonneg (c'-c), norm_nonneg (d'-d), norm_nonneg (e'-e)]
  have hCubic : |s|^3 * (‖i‖/6 + ‖j‖/2 + ‖k‖/2 + ‖l‖/6) ≤ r := by
    refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg s) _)).trans h₃
    linarith only [norm_nonneg i, norm_nonneg j, norm_nonneg k, norm_nonneg l, norm_nonneg m,
      norm_nonneg n]
  have hCubicSwap : |s|^3 * (‖l‖/6 + ‖m‖/2 + ‖n‖/2 + ‖i‖/6) ≤ r := by
    refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg s) _)).trans h₃
    linarith only [norm_nonneg i, norm_nonneg j, norm_nonneg k, norm_nonneg l, norm_nonneg m,
      norm_nonneg n]
  have h₁Swap : |s| * (‖b' - (b + (s:ℂ) • q)‖ + ‖a' - (a + (s:ℂ) • p)‖) ≤ r := by
    rw [add_comm ‖b' - (b + (s:ℂ) • q)‖]
    exact h₁
  refine ⟨hV.trans ?_, hFV.trans ?_⟩
  · linarith only [ht, hCubic, h₁, hQuadratic]
  · linarith only [ht', hCubicSwap, h₁Swap, hQuadraticSwap]

end QG.Scalar.Measurements.Stations
