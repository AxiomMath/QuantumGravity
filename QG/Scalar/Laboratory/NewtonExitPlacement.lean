import QG.Scalar.Fields.Probes.Moments.ResponseSquareConjugation
import QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy
import QG.Scalar.Laboratory.NewtonExitApproximation
import QG.Scalar.Laboratory.NewtonExitCut

/-! Transfer a fitted column through the terminal square using one free graph. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Spectral Fields
open private response_square_graph from QG.Scalar.Fields.Probes.Moments.ResponseSquareConjugation

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert}

private theorem exit_cut_error (U W : Unitary H H) {v u : H.E} :
    ‖U (W v) - W v‖ ≤ 2 * ‖v - u‖ + ‖U (W u) - W u‖ := by
  calc
    _ ≤ ‖U (W v) - U (W u)‖ + ‖U (W u) - W v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖U (W v) - U (W u)‖ + (‖U (W u) - W u‖ + ‖W u - W v‖) :=
      add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ = _ := by
      rw [← map_sub, ← map_sub, ← map_sub, U.norm_map, W.norm_map, W.norm_map, norm_sub_rev u v]
      ring

/-- On a regular displacement label the first centred square has only a
diagonal and a linear term. Pay the diagonal on the low-energy projection
of the incident column. The power-three weight is used for domain membership
only, so the estimate passes to rough labels by a norm limit. -/
theorem newton_exit_regular_placement (c : Constants) (S : Sectors H)
    (U : Unitary H H) {j η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    (hFix : ∀ v, U ((responseSquareObservable.spectral S).P (Iio j) v) =
      (responseSquareObservable.spectral S).P (Iio j) v) :
    ∃ K > (0 : ℝ), ∀ {δ L : ℝ}, 0 < δ → δ ≤ 1 → 1 ≤ L * δ →
      ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (fun k => ‖k‖^2) f) →
      Amplitude (weightAmp (labelWeight 3) f) → responseCoherentSquareCenter f + η ≤ j →
      Amplitude (weightAmp (labelWeight 0) (responseSquareLinearLabel f)) →
      normAmp (weightAmp (labelWeight 0) (responseSquareLinearLabel f)) ≤ M →
      ∀ {v : H.E}, ‖v‖ ≤ 2 → (S.fock c.hbar).energy.graphBound 1 v (L * δ^2) →
        let w := S.scaling L (S.displacement (L • f) v)
        ‖U w - w‖ ≤ K * δ := by
  obtain ⟨C, hC, hLinear⟩ := response_ordinary_half_energy_lift (c := c) S 0
  let D := 8 * (c.hbar ^ 2)⁻¹ + 4 * C * M
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨2 + 2 * η⁻¹ * D, by positivity, ?_⟩
  intro δ L hδ hδ₁ hLδ f hf h₂ h₃ hGap hw hW v hv hg w
  have hL : 0 < L := pos_of_mul_pos_left (zero_lt_one.trans_le hLδ) hδ.le
  let E := (S.fock c.hbar).energy
  let u := E.P (Iic (L * δ)) v
  let T := (S.displacement (L • f)).trans (S.scaling L)
  have hE := (S.energyScale c.quantum).nonnegative
  obtain ⟨hTail, hCut⟩ := newton_exit_cut E hE hδ hLδ hv hg
  obtain ⟨a, ha, haN⟩ := hCut 2 (by norm_num)
  obtain ⟨b, hb, hbN⟩ := hCut 1 zero_le_one
  obtain ⟨d, hd, hdN⟩ := response_square_graph (c := c) S ha
  obtain ⟨b', hb', hbb⟩ := powerMono hE (show 0 + 1/2 ≤ (1 : ℝ) by norm_num) hb
  have hl : Amplitude (responseSquareLinearLabel f) := amplitude_smul Complex.I h₂
  obtain ⟨X, hX⟩ := stone_exists _ (ordinary_line S hl) (ordinary_continuous S hl)
  obtain ⟨z, hz, z', hz', hzN⟩ :=
    hLinear 0 le_rfl (by norm_num) hl hw hX hb'
  rw [← (powerZero _ _ _).mp hz'] at hzN
  have Hdiag : (L^2)⁻¹ * ‖d‖ ≤ 8 * (c.hbar^2)⁻¹ * δ := by
    rw [Real.rpow_two] at haN
    calc
      _ ≤ (L^2)⁻¹ * ((c.hbar^2)⁻¹ * (2 * (2 * (L * δ))^2)) := by
        exact mul_le_mul_of_nonneg_left (hdN.trans
          (mul_le_mul_of_nonneg_left haN (by positivity))) (by positivity)
      _ = 8 * (c.hbar^2)⁻¹ * δ^2 := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_of_le_one hδ.le hδ₁ (by decide)) (by positivity)
  have Hlin : L⁻¹ * ‖z‖ ≤ 4 * C * M * δ := by
    rw [Real.rpow_one] at hbN
    calc
      _ ≤ L⁻¹ * (C * M * (2 * (2 * (L * δ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hzN.trans (mul_le_mul (mul_le_mul_of_nonneg_left hW hC.le) (hbb.trans hbN)
          (norm_nonneg _) (by positivity))
      _ = _ := by field_simp; ring
  have hMoment := response_dilated_square_conjugation S hL hf h₂ h₃ hX ha hd hz
  have hPlaced := (response_weak_placement_one_end S U hη hGap hFix 1 hMoment).1
  have hCost : ‖T ((L^2)⁻¹ • d + L⁻¹ • z)‖ ≤ D * δ := by
    dsimp only [D]
    rw [T.norm_map, add_mul]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (L^2)⁻¹),
      Real.norm_of_nonneg (by positivity : 0 ≤ L⁻¹)]
    exact add_le_add Hdiag Hlin
  apply (exit_cut_error U T (v := v) (u := u)).trans
  rw [add_mul, mul_assoc (2 * η⁻¹) D]
  rw [pow_one] at hPlaced
  exact add_le_add (mul_le_mul_of_nonneg_left hTail zero_le_two)
    (hPlaced.trans (mul_le_mul_of_nonneg_left hCost (by positivity)))

/-- Two frequency moments of the fitted centre suffice. Approximate the
label after fixing the scale and residual vector. The placement constant
uses only the common moment bound and the fixed gap. -/
theorem newton_exit_placement (c : Constants) (S : Sectors H)
    (U : Unitary H H) {j η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    (hFix : ∀ v, U ((responseSquareObservable.spectral S).P (Iio j) v) =
      (responseSquareObservable.spectral S).P (Iio j) v) :
    ∃ K > (0 : ℝ), ∀ {δ L : ℝ}, 0 < δ → δ ≤ 1 → 1 ≤ L * δ →
      ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (fun k => ‖k‖) f) →
      Amplitude (weightAmp (fun k => ‖k‖^2) f) →
      normAmp (weightAmp (fun k => ‖k‖) f) + normAmp (weightAmp (fun k => ‖k‖^2) f) ≤ M →
      responseCoherentSquareCenter f + η ≤ j →
      ∀ {v : H.E}, ‖v‖ ≤ 2 → (S.fock c.hbar).energy.graphBound 1 v (L * δ^2) →
        let w := S.scaling L (S.displacement (L • f) v)
        ‖U w - w‖ ≤ K * δ := by
  obtain ⟨K, hK, hPlace⟩ := newton_exit_regular_placement c S U hη
    (mul_nonneg zero_le_two hM) hFix
  refine ⟨K, hK, ?_⟩
  intro δ L hδ hδ₁ hLδ f hf h₁ h₂ hBound hGap v hv hg w
  obtain ⟨g, hgLim, hApprox⟩ := newton_exit_approximation hf h₁ h₂
  have hScaled : Tendsto (fun n => ampLp (L • g n)) atTop (𝓝 (ampLp (L • f))) := by
    change Tendsto (fun n => ampLp ((L : ℂ) • g n)) atTop (𝓝 (ampLp ((L : ℂ) • f)))
    simp_rw [ampLp_smul _ (hApprox _).1, ampLp_smul _ hf]
    exact hgLim.const_smul _
  have hDisp := S.displacement_tendsto (fun n => line_valid (hApprox n).1 L)
    (line_valid hf L) hScaled v
  have hw := ((S.scaling L).continuous.tendsto _).comp hDisp
  apply le_of_tendsto ((((U.continuous.tendsto _).comp hw).sub hw).norm)
  refine Eventually.of_forall fun n => ?_
  obtain ⟨hn, hn₂, hn₃, hCent, hLin, hCost⟩ := hApprox n
  exact hPlace hδ hδ₁ hLδ hn hn₂ hn₃ ((add_le_add hCent le_rfl).trans hGap) hLin
    (hCost.trans (mul_le_mul_of_nonneg_left hBound zero_le_two)) hv hg

end QG.Scalar.Laboratory
