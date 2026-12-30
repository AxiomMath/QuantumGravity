import QG.Scalar.Fields.Newton.Angular.HighDirectionalOrdered

/-! `sp:II:dy:bias`. At positive energy the dilation is bounded. Only the value of the raw
mass must lie in the saturation interval, independently of the derivative order. -/

noncomputable section

open Filter Set
open scoped Topology Polynomial

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields Scattering Geometry.Dirichlet Canonical.CellRegion
open private trialOrderedHeight trialOrderedBiasCorrection trialOrderedDamping trialOrderedGuard
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

private abbrev E := ↥freeSpace

/-- The height loss in the higher jets of the gate is absorbed by the
actual stage coefficients and the reserve width. Both the mass and
the size of the jet are measured before the gate is applied. -/
theorem orbit_higher_ordered (c : Constants) (k : ℕ) {a B C₀ b₀ : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hC₀ : 0 < C₀) :
    ∃ C > (0:ℝ), ∀ᶠ j : ℕ in atTop, ∀ (hj : 3 ≤ j)
      {b ℓ : ℝ} (hb : 0 < b) (hbj : b ≤ (j:ℝ)^18) (hℓ : 0 < ℓ), 1 ≤ b →
    ∀ {x : Realized c} {F : Profiles} {loss : ℝ} {ps : List TrialRealTaylorTerm}
      (W : TrialOrderedGramStageData x F ha C₀ b₀ loss hj hb hbj hℓ ps), W.controls →
    ∀ {u : E} {d : ℝ} {f : Fin 5 → E → ℝ} {w : E → ℝ × ℝ × ℝ},
      let T := ContinuousLinearMap.id ℝ E
      (∀ i, HighDirectionalJets k u T d (f i) B) →
      |(w u).1| ≤ b₀*a^3 →
      HighDirectionalJets k u T d (fun y => W.saturation.eval (w y).1) B →
      HighDirectionalJets k u T d (fun y => (w y).2.1) B →
      HighDirectionalJets k u T d (fun y => (w y).2.2) (B/b) →
      let z y := newtonOrderedPoint (fun i => f i y)
      ‖z u‖ ≤ 16*a →
      HighDirectionalJets k u T d
        (fun y => newtonOrderedCopyValue c a j b W.saturation W.slack (z y) (w y)) C := by
  let R := B + |c.mass⁻¹ ^ 3| * B
  have hR : 0 < R := add_pos_of_pos_of_nonneg hB (mul_nonneg (abs_nonneg _) hB.le)
  obtain ⟨G,hG,N,hGate⟩ := high_directional_gate_height k ha hR.le C₀
  obtain ⟨J,hJ,hRead⟩ := high_directional_ordered_fixed k a hB.le
  obtain ⟨D,hD,hHeight⟩ := high_height_price ha zero_lt_one zero_lt_one (2*N)
  let U := B + G + J + D
  have hU : 0 < U := by dsimp only [U]; positivity
  obtain ⟨V,hV,hCopy⟩ := high_directional_copy_error k hU
  have hc := planck_pos c
  refine ⟨|c.mass⁻¹ ^ 2| * (V+B),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (k+2),hHeight] with j hjk hPay
  intro hj b ℓ hb hbj hℓ hb₁ x F loss ps W hW u d f w T hf hRaw h₁ h₂ h₃ z hz
  let h := trialOrderedHeight b
  have hh : 1 ≤ h := (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
  have hj₃ : (3:ℝ) ≤ j := by exact_mod_cast hj
  have hExp : Real.exp (-(j:ℝ)) ≤ 4⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by norm_num) (by linarith only [Real.add_one_le_exp (j:ℝ), hj₃])
  have hCoef : |1 - 3 * Real.exp (-(j:ℝ))| ≤ 1 := by
    rw [abs_of_nonneg (by linarith only [hExp])]
    linarith only [Real.exp_pos (-(j:ℝ))]
  let m (y : E) := (1 - 3 * Real.exp (-(j:ℝ))) * W.saturation.eval (w y).1
  have hm : HighDirectionalJets k u T d m B :=
    (h₁.const_mul _).mono (mul_le_of_le_one_left hB.le hCoef)
  obtain ⟨_,hMargin,_,Q,hQ,hBound,_⟩ := hW
  have hMass : |m u| ≤ 2*(b₀*a^3) := by
    unfold m
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hCoef).trans (hBound _ (abs_le.mp (hRaw.trans hQ)))
  have hArg : |c.mass⁻¹ ^ 3 * m u + trialOrderedLengthSymbol a h (z u)| ≤ C₀ := by
    refine (abs_add_le _ _).trans ((add_le_add ?_ (newton_length_bound ha hh hz).2).trans
      (hMargin hC₀))
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ c.mass⁻¹ ^ 3)]
    exact mul_le_mul_of_nonneg_left hMass (by positivity)
  have hGate' := hGate hh hjk W.slack W.slack_jets
    (fun i => (hf i).mono (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hB.le)))
    ((hm.const_mul (c.mass⁻¹ ^ 3)).mono (le_add_of_nonneg_left hB.le)) hArg
  have hSub := (hRead hf).2.2
  obtain ⟨hBias,hDamp,hGuard,hReserve,_⟩ :=
    hPay b hb₁ hbj (s := 1) (d := 1) le_rfl zero_lt_one (by norm_num)
      (by rw [one_mul]; exact one_le_pow₀ (by linarith))
  have hD' : D*1 ≤ U*1 := by dsimp only [U]; linarith only [hB,hG,hJ]
  have hB' : B ≤ U := by dsimp only [U]; linarith only [hG,hJ,hD]
  have hG' : G*h^N ≤ U*h^N := mul_le_mul_of_nonneg_right
    (by dsimp only [U]; linarith only [hB,hJ,hD]) (pow_nonneg (zero_le_one.trans hh) _)
  have hJ' : J ≤ U := by dsimp only [U]; linarith only [hB,hG,hD]
  have hPayReserve := (hReserve (by rw [one_mul]; exact one_le_pow₀ hh)).trans hD'
  have hResult := hCopy hh hb₁ (t := 1) ⟨zero_le_one,le_rfl⟩ N
    (bias := trialOrderedBiasCorrection j) (gamma := trialOrderedDamping j)
    (beta := trialOrderedGuard a j)
    ((mul_comm _ _).trans_le (hBias.trans hD'))
    ((mul_comm _ _).trans_le (hDamp.trans hD'))
    ((mul_comm _ _).trans_le (hGuard.trans hD'))
    (hm.mono (by simpa only [mul_one] using hB')) (hGate'.mono hG') (hSub.mono hJ') (h₂.mono hB')
    (h₃.mono (div_le_div_of_nonneg_right hB' hb.le)) (Or.inl hPayReserve)
  rw [mul_one] at hResult
  simpa only [sub_add_cancel,newtonOrderedCopyValue,newtonBiasedCopyValue,m,h,z]
    using (hResult.add hm).const_mul (c.mass⁻¹ ^ 2)

end QG.Scalar.Dynamics.Einstein
