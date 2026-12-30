import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSquareWeights
import QG.Scalar.Fields.Probes.Moments.ResponseSquarePlacement
import QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
import QG.Scalar.Integration.Experiments.RegisteredSquareCap

/-! The strict square placement on the original incident column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields
open private softSquare_linear_weight softSquare_cut_weight softSquare_cut_center
  from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSquareWeights
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private returnLabelCut returnLabelCut_measurable returnLabelCut_tendsto
  weightAmp_indicator amp_indicator_norm_le smul_amp_indicator
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private response_square_enclosure from QG.Scalar.Fields.Probes.Moments.ResponseWeakPlacement

variable {H : Hilbert} {c : Constants}

/-- The high-square projection starts at the physical threshold, including its
boundary. The input enters with its total comoving energy cap and all the label
prices use positive moments. -/
theorem softSquare_rapidTail_variable (S : Sectors H)
    (A : ℕ → ℝ → ℝ) (hA : ∀ m, subpower atTop id (A m) 0) (j : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {J : ℝ}, L^(-3/20 : ℝ) ≤ J →
      ∀ {f : Amp}, Amplitude f → responseCoherentSquareCenter f ≤ J/2 →
      (∀ m : ℕ, Amplitude (weightAmp (softConcentrationWeight c m) f) ∧
        normAmp (weightAmp (softConcentrationWeight c m) f) ≤ A m L) →
      ∀ {v : H.E}, (S.fock c.hbar).energy.P (Iic (L^(91/100 : ℝ))) v = v →
        ‖responseSquareCut S J (S.scaling L (S.displacement (L • f) v))‖ ≤
          L^(-(j : ℝ))*‖v‖ := by
  let N := 50*(j+1)
  let m := 2*N+2
  obtain ⟨C, hC, hMoment⟩ := response_dilated_centered_square_moment (c := c) S N
  let D := 2 / Real.sqrt c.hbar
  let K := 4*(c.hbar^2)⁻¹ + 2*C*D
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop ((2*K)^N),
    hA m (1/10) (by norm_num)] with L hL hAbsorb hAprice
  intro J hJ f hf hfCenter hWeights v hv
  let E := (S.fock c.hbar).energy
  let R := 2*L^(91/100 : ℝ)
  let fCut (n : ℕ) := (returnLabelCut n).indicator f
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hJ₀ : 0 < J := (Real.rpow_pos_of_pos hL₀ _).trans_le hJ
  have hGapPrice : ((J/2)^N)⁻¹ ≤ (2*L^(3/20 : ℝ))^N := by
    rw [← inv_pow]
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ ≤ (L^(-3/20 : ℝ)/2)⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).2
          (div_le_div_of_nonneg_right hJ (by norm_num))
      _ = _ := by
        rw [show (-3/20 : ℝ) = -(3/20 : ℝ) by norm_num, Real.rpow_neg hL₀.le,
          inv_div, div_eq_mul_inv, inv_inv]
  have hCap : ∀ᵐ e ∂E.law v, e ≤ L^(91/100 : ℝ) := by
    change E.P (Iic (L^(91/100 : ℝ))) v = v at hv
    conv in E.law v => rw [← hv, projLaw E measurableSet_Iic]
    exact ae_restrict_mem measurableSet_Iic
  have hR₀ : 1 ≤ R := by
    have h := Real.one_le_rpow hL (by norm_num : (0 : ℝ) ≤ 91/100)
    dsimp only [R]
    linarith
  have hGraphs (p : ℝ) (hp : p ∈ Icc (0 : ℝ) (2*(N : ℝ))) :
      E.graphBound p v (‖v‖*R^p) := by
    obtain ⟨z, hz, hn⟩ := positivePower_of_upper_support E
      (S.energyScale c.quantum).nonnegative hp.1 (by positivity) hCap
    refine ⟨z, hz, hn.trans ?_⟩
    rw [mul_comm ‖v‖ _]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (by dsimp only [R]; linarith [Real.one_le_rpow hL (by norm_num : (0 : ℝ) ≤ 91/100)]) hp.1)
      (norm_nonneg _)
  obtain ⟨hFirst, hSecond, hLinear, hLinearNorm⟩ :=
    softSquare_linear_weight c (2*N) hf (hWeights m).1
  have hW : normAmp (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel f)) ≤
      D*L^(1/10 : ℝ) := hLinearNorm.trans (mul_le_mul_of_nonneg_left
        ((hWeights m).2.trans ((le_abs_self _).trans
          (by simpa only [id_eq, zero_add] using hAprice))) hD)
  have hRpow : R^2 = 4*L^(91/50 : ℝ) := by
    dsimp only [R]
    rw [mul_pow, show (2 : ℝ)^2 = 4 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
    norm_num
  have hRhalf : R^(1/2 : ℝ) ≤ 2*L^(1/2 : ℝ) := by
    dsimp only [R]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.sqrt_eq_rpow (L^(91/100 : ℝ)), ← Real.rpow_mul hL₀.le]
    exact mul_le_mul (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
      (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by positivity) (by norm_num)
  have hDiagonal : ((L^2)⁻¹ * (c.hbar^2)⁻¹) * R^2 = 4*(c.hbar^2)⁻¹*L^(-9/50 : ℝ) := by
    rw [hRpow, ← Real.rpow_natCast L, ← Real.rpow_neg hL₀.le]
    calc
      _ = 4*(c.hbar^2)⁻¹*(L^(-(2:ℝ))*L^(91/50 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hL₀]; norm_num
  have hLinearPrice : (L⁻¹*C*(D*L^(1/10 : ℝ))) * R^(1/2 : ℝ) ≤
      (2*C*D)*L^(-9/50 : ℝ) := by
    calc
      _ ≤ (L⁻¹*C*(D*L^(1/10 : ℝ))) * (2*L^(1/2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hRhalf (by positivity)
      _ = (2*C*D)*L^(-2/5 : ℝ) := by
        rw [← Real.rpow_neg_one L]
        calc
          _ = (2*C*D)*((L^(-(1:ℝ))*L^(1/10 : ℝ))*L^(1/2 : ℝ)) := by ring
          _ = _ := by rw [← Real.rpow_add hL₀, ← Real.rpow_add hL₀]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by positivity)
  have hCutAmp (n : ℕ) : Amplitude (fCut n) := amplitude_indicator hf (returnLabelCut_measurable n)
  have hMoving : Tendsto (fun n => S.displacement (L • fCut n) v) atTop
      (𝓝 (S.displacement (L • f) v)) := by
    apply S.displacement_tendsto (fun n => amplitude_smul (L : ℂ) (hCutAmp n))
      (amplitude_smul (L : ℂ) hf)
    have hLinForm (n : ℕ) := ampLp_smul (L : ℂ) (hCutAmp n)
    simpa only [hLinForm, ampLp_smul (L : ℂ) hf] using
      (returnLabelCut_tendsto hf).const_smul (L : ℂ)
  have hLim := ((responseSquareCut S J).continuous.tendsto _).comp
    (((S.scaling L).continuous.tendsto _).comp hMoving) |>.norm
  apply le_of_tendsto hLim
  refine Eventually.of_forall fun n => ?_
  let U := returnLabelCut n
  have hU := returnLabelCut_measurable n
  have hF₂ : Amplitude (weightAmp (fun k => ‖k‖^(2 : ℕ)) (fCut n)) := by
    simpa only [fCut, weightAmp_indicator] using amplitude_indicator hSecond hU
  have hFL : weightAmp (labelWeight (2*N)) (responseSquareLinearLabel (fCut n)) =
      U.indicator (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel f)) := by
    simp only [responseSquareLinearLabel, fCut, weightAmp_indicator, smul_amp_indicator]
    rfl
  have hLinAmp : Amplitude (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel (fCut n))) := by
    rw [hFL]
    exact amplitude_indicator hLinear hU
  have hNormCut : normAmp (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel (fCut n))) ≤
      D*L^(1/10 : ℝ) := by
    rw [hFL]
    exact (amp_indicator_norm_le hLinear hU).trans hW
  obtain ⟨z, hz, hn⟩ := hMoment hL₀ hR₀ (hCutAmp n) hF₂ (softSquare_cut_weight c hf (hWeights 3).1 n)
    hLinAmp (norm_nonneg v) hGraphs
  have hGap : responseCoherentSquareCenter (fCut n) + J/2 ≤ J := by
    linarith [(softSquare_cut_center hFirst n).trans hfCenter]
  have hTail := response_square_gap_bound S (by positivity : 0 < J/2) hGap N hz
  have hN₀ : 0 ≤ (((L^2)⁻¹ * (c.hbar^2)⁻¹) * R^2 +
      (L⁻¹*C*normAmp (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel (fCut n)))) *
        R^(1/2 : ℝ)) := by
    have hNonneg : 0 ≤ normAmp (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel (fCut n))) :=
      Real.sqrt_nonneg _
    positivity
  have hInner : (((L^2)⁻¹ * (c.hbar^2)⁻¹) * R^2 +
      (L⁻¹*C*normAmp (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel (fCut n)))) *
        R^(1/2 : ℝ)) ≤ K*L^(-9/50 : ℝ) := by
    rw [hDiagonal]
    calc
      _ ≤ 4*(c.hbar^2)⁻¹*L^(-9/50 : ℝ) + (L⁻¹*C*(D*L^(1/10 : ℝ))) * R^(1/2 : ℝ) :=
        add_le_add_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hNormCut (by positivity)) (by positivity)) _
      _ ≤ _ := by dsimp only [K]; rw [add_mul]; exact add_le_add_right hLinearPrice _
  have hExponent : (-1/50 : ℝ)*(N : ℝ) = -(j : ℝ)-1 := by dsimp only [N]; push_cast; ring
  have hProduct : L^(3/20 : ℝ)*L^(-9/50 : ℝ) ≤ L^(-1/50 : ℝ) := by
    rw [← Real.rpow_add hL₀]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  change ‖responseSquareCut S J (S.scaling L (S.displacement (L • fCut n) v))‖ ≤ _
  refine hTail.trans ((mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_)
  calc
    _ ≤ (2*L^(3/20 : ℝ))^N * (‖v‖ * (K*L^(-9/50 : ℝ))^N) :=
      mul_le_mul hGapPrice (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hN₀ hInner N) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (pow_nonneg hN₀ N)) (by positivity)
    _ = (2*K)^N * (L^(3/20 : ℝ)*L^(-9/50 : ℝ))^N * ‖v‖ := by
      rw [mul_comm ‖v‖, ← mul_assoc, ← mul_pow, mul_mul_mul_comm, mul_pow]
    _ ≤ (2*K)^N * (L^(-1/50 : ℝ))^N * ‖v‖ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hProduct N)
        (pow_nonneg (mul_nonneg (by norm_num) hK) N)) (norm_nonneg _)
    _ = (2*K)^N * L^(-(j : ℝ)-1) * ‖v‖ := by
      rw [← Real.rpow_natCast (L^(-1/50 : ℝ)) N, ← Real.rpow_mul hL₀.le, hExponent]
    _ ≤ L * L^(-(j : ℝ)-1) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAbsorb (by positivity)) (norm_nonneg _)
    _ = _ := by
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add hL₀, show 1 + (-(j : ℝ)-1) = -(j : ℝ) by ring]

/-- Specialization at any fixed positive square threshold. -/
theorem softSquare_rapidTail (S : Sectors H) {J : ℝ} (hJ : 0 < J)
    (A : ℕ → ℝ → ℝ) (hA : ∀ m, subpower atTop id (A m) 0) (j : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      ∀ {f : Amp}, Amplitude f → responseCoherentSquareCenter f ≤ J/2 →
      (∀ m : ℕ, Amplitude (weightAmp (softConcentrationWeight c m) f) ∧
        normAmp (weightAmp (softConcentrationWeight c m) f) ≤ A m L) →
      ∀ {v : H.E}, (S.fock c.hbar).energy.P (Iic (L^(91/100 : ℝ))) v = v →
        ‖responseSquareCut S J (S.scaling L (S.displacement (L • f) v))‖ ≤
          L^(-(j : ℝ))*‖v‖ := by
  filter_upwards [softSquare_rapidTail_variable (c := c) S A hA j,
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3/20)).eventually_le_const hJ]
    with L hTail hLower
  exact hTail (by simpa only [neg_div] using hLower)

/-- Both orientations of a unitary fixing the strict installed square cap
on the same displaced column, with every inverse dilation order. -/
theorem softSquare_fixedUnitary {x : Realized c} (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {J : ℝ} (hJ : 0 < J) (A : ℕ → ℝ → ℝ) (hA : ∀ m, subpower atTop id (A m) 0) (j : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (U : Unitary x.H x.H),
      (∀ w, QG.Scalar.Integration.SquareCap x (Real.sqrt (J*c.length^2)) w → U w = w) →
      ∀ {f : Amp}, Amplitude f → responseCoherentSquareCenter f ≤ J/2 →
      (∀ m : ℕ, Amplitude (weightAmp (softConcentrationWeight c m) f) ∧
        normAmp (weightAmp (softConcentrationWeight c m) f) ≤ A m L) →
      ∀ {v : x.H.E}, boundedEnergy x (L^(91/100 : ℝ)) v →
        let z := S.scaling L (S.displacement (L • f) v)
        ‖U z - z‖ ≤ L^(-(j : ℝ))*‖v‖ ∧ ‖U.symm z - z‖ ≤ L^(-(j : ℝ))*‖v‖ := by
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    softSquare_rapidTail (c := c) S hJ A hA (j+1)] with L hL hTail
  intro U hFix f hf hCentre hw v hv z
  have hL₀ : 0 < L := by linarith
  have hlen : c.length ≠ 0 := (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)).ne'
  have hzLow : QG.Scalar.Integration.SquareCap x (Real.sqrt (J*c.length^2))
      ((responseSquareObservable.spectral S).P (Iio J) z) := by
    have hc := QG.Scalar.Integration.SquareCap.spectral S hF (J := 2*(J*c.length^2)) (by positivity) z
    rw [show 2*(J*c.length^2)/2 = J*c.length^2 by ring,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hlen)] at hc
    exact hc
  let zLo := (responseSquareObservable.spectral S).P (Iio J) z
  let zHi := responseSquareCut S J z
  have hSplit : zLo + zHi = z := response_square_enclosure S J z
  have hzHi : ‖zHi‖ ≤ L^(-((j+1 : ℕ) : ℝ))*‖v‖ :=
    hTail hf hCentre hw (by simpa only [boundedEnergy, hF] using hv)
  have hOne (V : Unitary x.H x.H) (hV : V zLo = zLo) : ‖V z - z‖ ≤ L^(-(j : ℝ))*‖v‖ := by
    have heq : V z - z = V zHi - zHi := by
      conv_lhs => rw [← hSplit, map_add, hV]
      abel
    rw [heq]
    calc
      _ ≤ ‖V zHi‖ + ‖zHi‖ := norm_sub_le _ _
      _ = 2*‖zHi‖ := by rw [V.norm_map, two_mul]
      _ ≤ 2*(L^(-((j+1 : ℕ) : ℝ))*‖v‖) := mul_le_mul_of_nonneg_left hzHi (by norm_num)
      _ ≤ _ := by
        rw [Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add hL₀, Real.rpow_neg_one]
        have hInv : 2*L⁻¹ ≤ 1 := (mul_inv_le_iff₀ hL₀).mpr (by simpa only [one_mul] using hL)
        calc
          _ = (L^(-(j : ℝ))*‖v‖)*(2*L⁻¹) := by ring
          _ ≤ (L^(-(j : ℝ))*‖v‖)*1 := mul_le_mul_of_nonneg_left hInv (by positivity)
          _ = _ := mul_one _
  have hU : U zLo = zLo := hFix _ hzLow
  exact ⟨hOne U hU, hOne U.symm (U.symm_apply_eq.mpr hU.symm)⟩

end QG.Scalar.Dynamics.Radiation
