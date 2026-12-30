import QG.Scalar.Fields.Newton.Angular.HighDirectionalCopy
import QG.Scalar.Fields.Newton.Angular.HighDirectionalMass
import QG.Scalar.Fields.Newton.Angular.HighHeightPrice
import QG.Scalar.Fields.Newton.Activation.NewtonOrderedCopy

/-! Both ordered edges have a uniform directional price on the
normalized shell. The difference from the saturated mass has
an additional inverse-height factor. -/

noncomputable section

open Filter Set
open scoped Topology Polynomial

namespace QG.Scalar.Fields

open ScalarModel Scattering Geometry.Dirichlet Canonical.CellRegion
open private trialOrderedHeight trialOrderedBiasCorrection trialOrderedDamping trialOrderedGuard
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private abbrev E := ↥freeSpace

/-- At either edge, the directional bound of the copy is linear
in the strong radius. The estimate holds for the actual slack and
saturation from any controlled stage. The weak size on the shell
and the normalization of the test direction can differ. -/
theorem high_directional_ordered (c : Constants) (k : ℕ) {a A K B C₀ b₀ : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hK : 0 < K) (hB : 0 < B) (hC₀ : 0 < C₀) (hb₀ : 0 < b₀) :
    ∃ C > (0:ℝ), ∀ᶠ j : ℕ in atTop, ∀ (hj : 3 ≤ j)
      {b ℓ : ℝ} (hb : 0 < b) (hbj : b ≤ (j:ℝ)^18) (hℓ : 0 < ℓ), 1 ≤ b →
    ∀ {x : Realized c} {F : Profiles} {loss : ℝ} {ps : List TrialRealTaylorTerm}
      (W : TrialOrderedGramStageData x F ha C₀ b₀ loss hj hb hbj hℓ ps), W.controls →
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      {u : P} {T : P →L[ℝ] E} {d d' s t : ℝ} {f : Fin 5 → E → ℝ} {w : E → ℝ × ℝ × ℝ},
      1 ≤ s → 0 < d → d ≤ t → t ≤ 1 → B*t ≤ b₀*a^3 → A ≤ s*d^2 → s ≤ K*(j:ℝ)^2 →
      (∀ i, HighDirectionalJets k u T d' (f i) B) →
      HighDirectionalJets k u T d' (fun y => (w y).1) (B*t) →
      HighDirectionalJets k u T d' (fun y => (w y).2.1) B →
      HighDirectionalJets k u T d' (fun y => (w y).2.2) (B/b) →
      let z y := newtonOrderedPoint (fun i => f i y)
      ‖z (T u)‖ ≤ 16*a →
      (K * trialOrderedHeight b ^ 2 < s →
        (fun y => trialOrderedSubtractionSymbol a (z y)) =ᶠ[𝓝 (T u)] 0) →
      HighDirectionalJets k u T d'
        (fun y => newtonOrderedCopyValue c a j b W.saturation W.slack (z y) (w y)) (C*t) ∧
      HighDirectionalJets k u T d'
        (fun y => newtonOrderedCopyValue c a j b W.saturation W.slack (z y) (w y) -
          c.mass⁻¹ ^ 2 * ((1 - 3 * Real.exp (-(j:ℝ))) * W.saturation.eval (w y).1))
        (C*(t/trialOrderedHeight b)) := by
  have hc := planck_pos c
  obtain ⟨M,hM,hMass⟩ := high_directional_mass k hB
  let R := B + |c.mass⁻¹ ^ 3| * M
  have hR : 0 < R := add_pos_of_pos_of_nonneg hB (mul_nonneg (abs_nonneg _) hM.le)
  obtain ⟨G,hG,N,hGate⟩ := high_directional_gate_height k ha hR.le C₀
  obtain ⟨J,hJ,hRead⟩ := high_directional_ordered_fixed k a hB.le
  obtain ⟨D,hD,hHeight⟩ := high_height_price ha hA hK (2*N+1)
  let U := M + G + J + D + B
  have hU : 0 < U := by dsimp only [U]; positivity
  obtain ⟨V,hV,hCopy⟩ := high_directional_copy_error k hU
  let C := |c.mass⁻¹ ^ 2| * (V+M)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (k+2),hHeight] with j hjk hPay
  intro hj b ℓ hb hbj hℓ hb₁ x F loss ps W hW P _ _ u T d d' s t f w
    hs hd hdt ht hSmall hLow hHigh hf h₁ h₂ h₃ z hz hOff
  let h := trialOrderedHeight b
  have hh : 1 ≤ h := (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
  have ht₀ : 0 ≤ t := (hd.trans_le hdt).le
  let m (y : E) := (1 - 3 * Real.exp (-(j:ℝ))) * W.saturation.eval (w y).1
  have hBound := hMass hC₀ hb₀ hjk W hW h₁ hSmall (z (T u)) hz
  have hm : HighDirectionalJets k u T d' m (M*t) := hBound.1
  have hGate' := hGate hh hjk W.slack W.slack_jets
    (fun i => (hf i).mono (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hM.le)))
    ((hm.const_mul (c.mass⁻¹ ^ 3)).mono
      ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hM.le ht) (abs_nonneg _)).trans
        (le_add_of_nonneg_left hB.le))) hBound.2
  have hSub := (hRead hf).2.2
  obtain ⟨hBias,hDamp,hGuard,hReserve,_⟩ := hPay b hb₁ hbj hs hd hLow hHigh
  have hDt : D*d ≤ U*t :=
    mul_le_mul (by dsimp only [U]; linarith only [hM,hG,hJ,hB]) hdt hd.le hU.le
  have hB' : B ≤ U := by dsimp only [U]; linarith only [hM,hG,hJ,hD]
  have hMt : M*t ≤ U := (mul_le_of_le_one_right hM.le ht).trans
    (by dsimp only [U]; linarith only [hG,hJ,hD,hB])
  have hh₀ := zero_lt_one.trans_le hh
  have ht' : t/h ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ht₀ hh₀.le, (div_le_self ht₀ hh).trans ht⟩
  have hPrice {v : ℝ} (hv : h^(2*N+1)*v ≤ D*d) : h^(2*N)*v ≤ U*(t/h) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hh₀).2
    calc
      _ = h^(2*N+1)*v := by rw [pow_succ]; ring
      _ ≤ _ := hv.trans hDt
  have hGt : G*h^N ≤ U*h^N :=
    mul_le_mul_of_nonneg_right (by dsimp only [U]; linarith only [hM,hJ,hD,hB])
      (pow_nonneg (zero_le_one.trans hh) _)
  have hJ' : J ≤ U := by dsimp only [U]; linarith only [hM,hG,hD,hB]
  have hReserve' : h^(2*N)*b⁻¹ ≤ U*(t/h) ∨
      (fun y => trialOrderedSubtractionSymbol a (z y)) =ᶠ[𝓝 (T u)] fun _ => 0 := by
    rcases le_or_gt s (K*h^2) with hle | hgt
    · exact .inl (hPrice (hReserve hle))
    · exact .inr (hOff hgt)
  have hResult := hCopy hh hb₁ ht' N
    (bias := trialOrderedBiasCorrection j) (gamma := trialOrderedDamping j)
    (beta := trialOrderedGuard a j)
    ((mul_comm _ _).trans_le (hPrice hBias))
    ((mul_comm _ _).trans_le (hPrice hDamp))
    ((mul_comm _ _).trans_le (hPrice hGuard))
    (hm.mono hMt) (hGate'.mono hGt) (hSub.mono hJ') (h₂.mono hB')
    (h₃.mono (div_le_div_of_nonneg_right hB' hb.le)) hReserve'
  have hFull := (hResult.add hm).mono (show V*(t/h) + M*t ≤ (V+M)*t by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (div_le_self ht₀ hh) hV.le) le_rfl)
  constructor
  · simpa only [C,mul_assoc,sub_add_cancel,newtonOrderedCopyValue,newtonBiasedCopyValue,m,h,z]
      using hFull.const_mul (c.mass⁻¹ ^ 2)
  · have hError := (hResult.const_mul (c.mass⁻¹ ^ 2)).mono
      (show |c.mass⁻¹ ^ 2| * (V*(t/h)) ≤ C*(t/h) by
        dsimp only [C]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM.le) ht'.1) (abs_nonneg _))
    simpa only [mul_sub,newtonOrderedCopyValue,newtonBiasedCopyValue,m,h,z] using hError

end QG.Scalar.Fields
