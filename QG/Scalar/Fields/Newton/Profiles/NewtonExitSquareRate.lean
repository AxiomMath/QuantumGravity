import QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter

/-! The terminal square estimate on the displaced and dilated exit column. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral
open private response_center_square_label_bound response_weight_le_of_weight
  from QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter

set_option autoImplicit false

/-- The second centered square moment controls a terminal unitary that
fixes the low square sector, uniformly at the stated label and graph prices. -/
theorem newton_exit_square_rate {H : Hilbert} (c : Constants) (S : Sectors H)
    (U : Unitary H H) {j η : ℝ} (hη : 0 < η)
    (hFix : ∀ v, U ((responseSquareObservable.spectral S).P (Iio j) v) =
      (responseSquareObservable.spectral S).P (Iio j) v) :
    ∀ᶠ L : ℝ in atTop, ∀ _hL : 0 < L, ∀ {f : Amp}, Amplitude f →
      Amplitude (weightAmp (labelWeight 6) f) →
      normAmp (weightAmp (labelWeight 6) f) ≤ L^(1/4 : ℝ) →
      responseCoherentSquareCenter f + η ≤ j →
      ∀ {v : H.E}, (S.fock c.hbar).energy.graphBound 4 v (L^(1/4 : ℝ)) →
        let u := S.scaling L (S.displacement (L • f) v)
        ‖U u - u‖ ≤ L^(-15/16 : ℝ) := by
  obtain ⟨C, hC, hMoment⟩ := response_dilated_centered_square_moment (c := c) S 2
  let G := (c.hbar^2)⁻¹ + C
  let K := 2 * (η^2)⁻¹ * G^2
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : 0 < (5/16 : ℝ))).eventually_ge_atTop K] with L hL₁ hK
  intro hL f hf hw hWeight hGap v hv u
  let B := L^(1/4 : ℝ)
  have hB : 0 ≤ B := Real.rpow_nonneg hL.le _
  obtain ⟨hLinear, hLinearBound⟩ := response_center_square_label_bound hf 4 hw
  have hPowerLabel (m : ℕ) (hm : m ≤ 6) (k : Space3) : (1 + ‖k‖)^m ≤ labelWeight 6 k := by
    change (1 + ‖k‖)^m ≤ (1 + ‖k‖)^6 * (1 + ‖k‖^(-3/4 : ℝ))
    exact (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg k)) hm).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  have hSquare : Amplitude (weightAmp (fun k => ‖k‖^(2 : ℕ)) f) := by
    refine (response_weight_le_of_weight hf (measurable_norm.pow_const 2) hw (fun k => ?_)).1
    rw [abs_of_nonneg (sq_nonneg ‖k‖), abs_of_nonneg (by dsimp [labelWeight]; positivity)]
    exact (pow_le_pow_left₀ (norm_nonneg k) (le_add_of_nonneg_left zero_le_one) 2).trans
      (hPowerLabel 2 (by decide) k)
  have hThree : Amplitude (weightAmp (labelWeight 3) f) := by
    refine (response_weight_le_of_weight hf (LabelBounds.measurable_labelWeight 3) hw (fun k => ?_)).1
    simp only [labelWeight, abs_of_nonneg (by positivity : 0 ≤ (1 + ‖k‖)^3 * (1 + ‖k‖^(-3/4 : ℝ))),
      abs_of_nonneg (by positivity : 0 ≤ (1 + ‖k‖)^6 * (1 + ‖k‖^(-3/4 : ℝ)))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg k))
      (by decide : 3 ≤ (6 : ℕ))) (by positivity)
  obtain ⟨y, hy, hyNorm⟩ := hv
  have hGraphs : ∀ p ∈ Icc (0 : ℝ) (2 * ((2 : ℕ) : ℝ)),
      (S.fock c.hbar).energy.graphBound p v (B * (1 : ℝ)^p) := by
    intro p hp
    have hp4 : p ≤ (4 : ℝ) := hp.2.trans_eq (by norm_num)
    obtain ⟨w, hw, hwNorm⟩ := powerMono (S.energyScale c.quantum).nonnegative hp4 hy
    exact ⟨w, hw, by simpa only [Real.one_rpow, mul_one] using hwNorm.trans hyNorm⟩
  obtain ⟨d, hd, hdNorm⟩ := hMoment (R := 1) hL le_rfl hf hSquare hThree hLinear hB hGraphs
  change Graph _ u d at hd
  simp only [one_pow, Real.one_rpow, mul_one] at hdNorm
  have hInvSq : (L^2)⁻¹ ≤ L^(-3/4 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_neg hL.le]
    exact Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
  have hLinScale : L⁻¹ * B = L^(-3/4 : ℝ) := by
    dsimp only [B]
    rw [← Real.rpow_neg_one, ← Real.rpow_add hL]
    norm_num
  have hBase : (L^2)⁻¹ * (c.hbar^2)⁻¹ +
      L⁻¹ * C * normAmp (weightAmp (labelWeight 4) (responseSquareLinearLabel f)) ≤
        G * L^(-3/4 : ℝ) := by
    calc
      _ ≤ L^(-3/4 : ℝ) * (c.hbar^2)⁻¹ + L⁻¹ * C * B :=
        add_le_add (mul_le_mul_of_nonneg_right hInvSq (by positivity))
          (mul_le_mul_of_nonneg_left (hLinearBound.trans hWeight) (by positivity))
      _ = _ := by rw [mul_right_comm L⁻¹ C B, hLinScale]; dsimp only [G]; ring
  have hNorm : ‖d‖ ≤ G^2 * L^(-5/4 : ℝ) := by
    have hBase₀ : 0 ≤ (L^2)⁻¹ * (c.hbar^2)⁻¹ +
        L⁻¹ * C * normAmp (weightAmp (labelWeight 4) (responseSquareLinearLabel f)) := by
      exact add_nonneg (by positivity) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    calc
      _ ≤ B * (G * L^(-3/4 : ℝ))^2 := hdNorm.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBase₀ hBase 2) hB)
      _ = _ := by
        dsimp only [B]
        rw [mul_pow, ← Real.rpow_mul_natCast hL.le, mul_left_comm, ← Real.rpow_add hL]
        norm_num
  calc
    ‖U u - u‖ ≤ 2 * (η^2)⁻¹ * ‖d‖ := (response_weak_placement_one_end S U hη hGap hFix 2 hd).1
    _ ≤ 2 * (η^2)⁻¹ * (G^2 * L^(-5/4 : ℝ)) := mul_le_mul_of_nonneg_left hNorm (by positivity)
    _ = K * L^(-5/4 : ℝ) := by dsimp only [K]; ring
    _ ≤ L^(5/16 : ℝ) * L^(-5/4 : ℝ) := mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hL.le _)
    _ = _ := by rw [← Real.rpow_add hL]; norm_num

end QG.Scalar.Fields
