import QG.Scalar.Fields.Newton.Angular.HighAngularEstimate
import QG.Scalar.Fields.Newton.Angular.HighOrdinaryEstimate
import QG.Scalar.Fields.Newton.Angular.HighPhysicalSplit
import QG.Scalar.Geometry.Flow.Composition

/-! The full signed row has the same tame quadratic price on and off
its moving shell. The two copies, guard and mass multiplier are the
ones used for the measured Hamiltonian. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open QG.Scalar.Geometry (coordinates_norm_le_xNorm lower_X xNorm_eq_of_ae xNorm_zero
  norm_eq_zero_ae xNorm_nonneg)
open QG.Scalar.Integration.RegisteredContinuation (coneJetPrice coneJetPrice_pos)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakNorm weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

private abbrev E := ↥freeSpace

/-- The interpolation scale can be chosen before summing the rows,
including for a representative vanishing almost everywhere. -/
theorem high_row_scale {m : ℕ} (hm : 2 ≤ m) {y : Amp} (hy : SmoothEnergy y) :
    ∃ R : ℝ, 1 ≤ R ∧ xNorm 0 y * R ^ m = xNorm m y ∧ xNorm 2 y ≤ 2 * xNorm 0 y * R ^ 2 := by
  rcases (xNorm_nonneg 0 y).eq_or_lt with h | h
  · have hZero := norm_eq_zero_ae (amplitude_norm_of_X (hy 2)).1
      ((xNorm_zero_eq_normAmp y).symm.trans h.symm)
    have hX (n : ℕ) : xNorm n y = 0 := (xNorm_eq_of_ae n hZero).trans (xNorm_zero _)
    exact ⟨1,le_rfl,by simp [hX],by simp [hX]⟩
  obtain ⟨R,hR,hEq,hLow,_⟩ := high_word_scale hy (by omega : 1 ≤ m) h
  exact ⟨R,hR,hEq,hLow 2 hm⟩

/-- The constants are chosen before any laboratory scale. Only a lower
bound on the stage depends on the requested Sobolev order. -/
theorem high_physical_estimate (c : Constants) {m : ℕ} (hm : 6 ≤ m) {a C₀ b₀ : ℝ}
    (ha : 0 < a) (hC₀ : 0 < C₀) (hb₀ : 0 < b₀) :
    let K := 4*c.length^2/c.mass/(a/8)
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∀ᶠ j : ℕ in atTop,
    ∀ {M : UpperMesh} (d : Design c M) (F : Profiles) (i : ℕ),
      d.windows.stage (scale i) = j →
      F.step = trialProfiles.step → F.turn = trialProfiles.turn → F.lambda = trialProfiles.lambda →
    ∀ {L : ℝ} (hL : 0 < L) (hj : 3 ≤ d.windows.stage (scale i)) {b ℓ : ℝ}
      (hb : 0 < b) (hbj : b ≤ (d.windows.stage (scale i):ℝ)^18) (hℓ : 0 < ℓ),
      1 ≤ b → 1 ≤ L/scale i → K*(j:ℝ)^2 ≤ ℓ →
    ∀ {x : Realized c} {loss : ℝ} {ps : List TrialRealTaylorTerm}
      (W : TrialOrderedGramStageData x F ha C₀ b₀ loss hj hb hbj hℓ ps), W.controls →
      0 < F.epsilon (d.windows.stage (scale i)) →
      HighAngularPrice c a hj hb hbj hℓ W.saturation (F.epsilon (d.windows.stage (scale i))) →
    ∀ {r : ℝ}, r ≤ 1 →
      let V := highPhysicalRow d F a i hL hj hb hbj hℓ W.saturation W.slack
      let V₀ := highOrdinaryRow d F a i hL hj hb hbj hℓ W.saturation W.slack
      let g := highAngularRow d F a i hL hj hb hbj hℓ W.saturation
      HighPhasePrice {z : E | ‖z‖ ≤ r} V₀ → (∀ v z, V₀ (newtonTranslate v z) = V₀ z) →
      HighPhasePrice {z : E | ‖z‖ ≤ r ∧ L / scale i * strongFree z ≤ 2*(c.mass*a)} g →
      ∀ {y : Amp}, SmoothEnergy y → xNorm m y ≤ δ →
      ∀ {R : ℝ}, 1 ≤ R → xNorm 0 y * R ^ m = xNorm m y → xNorm 2 y ≤ 2 * xNorm 0 y * R ^ 2 →
      HighRowEstimate m y R D (newtonGradient V) := by
  intro K
  obtain ⟨ρ,C,hρ,hC,hChart⟩ := high_ordinary_chart c m ha hC₀ hb₀
  obtain ⟨D₀,hD₀,hOrdinary⟩ := high_ordinary_estimate hm hC
  obtain ⟨B,hB,hScale,hFactor⟩ := high_physical_split_scale_bound c ha
  obtain ⟨D₁,hD₁,hAngular⟩ := high_angular_estimate c ha hB hm
  let p := (high_phase_plateau c ha).choose
  have hp : 0 < p := (high_phase_plateau c ha).choose_spec.1
  have hc := planck_pos c
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hA : 0 < c.mass*a/2 := by positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨min (1/48) (min ρ (p/2)),D₀+D₁,by positivity,by positivity,?_⟩
  filter_upwards [hChart, high_angular_word_absorption hA hK,
    eventually_ge_atTop (m+1)] with j hCj hPay hjm
  intro M d F i hi hStep hTurn hLambda L hL hj b ℓ hb hbj hℓ hb₁ hs hWidth
    x loss ps W hW hε price r hr V V₀ g hV₀ hI hg y hy hTop R hR hEq hTwo
  subst j
  let j := d.windows.stage (scale i)
  let z := newtonPoint y
  have hw : weakNorm z = xNorm 0 y := by
    rw [show z = newtonPoint y from rfl,newton_point_eq (hy 2),weakNorm_physical,xNorm_zero_eq_normAmp]
  have hz : ‖z‖ ≤ xNorm m y := by
    rw [show z = newtonPoint y from rfl,newton_point_eq (hy 2)]
    exact (coordinates_norm_le_xNorm (hy 2)).trans (lower_X (by omega) (hy m)).2
  obtain ⟨hSmall,hFit,hPlateau⟩ := (show xNorm m y ≤ 1/48 ∧ xNorm m y ≤ ρ ∧
    xNorm m y ≤ p/2 by simpa only [le_min_iff] using hTop)
  have hz' : ‖z‖ < p := (hz.trans hPlateau).trans_lt (half_lt_self hp)
  obtain ⟨hSplit,hOff⟩ := high_physical_split d F ha i hL hj hb hbj hℓ W.saturation W.slack
    hε price z hz'
  by_cases h : L / scale i * weakNorm z ^ 2 ∉ Icc (c.mass*a/2) (2*(c.mass*a)) ∨
      K * (j:ℝ)^2 < L / scale i
  · have hZero : V =ᶠ[𝓝 z] 0 := hOff h
    have hG := high_gradient_germ hZero.symm
    have hgz : newtonGradient (0 : E → ℝ) = fun _ => 0 := by
      funext w
      change newtonGradient (fun _ : E => 0) w = 0
      simp only [newtonGradient,fderiv_const_apply,map_zero]
    rw [hgz] at hG
    exact ((HighRowEstimate.zero m y R).mono (add_pos hD₀ hD₁).le).congr hG
  have hIn := not_not.mp (not_or.mp h).1
  have hSoft := le_of_not_gt (not_or.mp h).2
  rw [hw] at hIn
  have hd : 0 < xNorm 0 y := by
    by_contra! hd
    have he := le_antisymm hd (xNorm_nonneg 0 y)
    exact (not_le.mpr hA) (by simpa only [he, zero_pow (by decide : 2 ≠ 0), mul_zero] using hIn.1)
  have hScaled : xNorm 0 y * R ^ 2 ≤ ρ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega : 2 ≤ m)) hd.le).trans
      (hEq.le.trans hFit)
  have hChart' := hCj d F i rfl hL hj hb hbj hℓ hb₁ hs hWidth W hW hV₀.smooth z
    (hz.trans hFit) (by rw [hw]; exact hd) hR (by rw [hw]; exact hScaled)
  rw [hw] at hChart'
  have hBase := hOrdinary hV₀.1 hV₀.2.1 hI hy hd hR hEq hTwo hChart'
  obtain ⟨N,_,hN⟩ := price.2.2
  obtain ⟨hCut,hTest⟩ := hN d F hStep hTurn hLambda i rfl hL hSoft
  have hUnit : weakNorm z ≤ 1 := by
    rw [hw]
    exact (lower_X (Nat.zero_le m) (hy m)).2.trans (hSmall.trans (by norm_num))
  have hCost := hPay (zero_lt_one.trans_le hs) hd hIn.1 hSoft N (m+1) (by omega)
  have hq : 0 ≤ coneJetPrice j * ((1+(N:ℝ))^(2*j))⁻¹ := by positivity [coneJetPrice_pos j]
  obtain ⟨hCorr,hEstimate⟩ := hAngular hs (hFactor j i hL) hr hg hy hd hSmall
    (hIn.2.trans hScale) N hCut hq hCost (hTest z hUnit) hR
  have hSum := HighRowEstimate.add hV₀.2.1 hCorr.2.1 hBase hEstimate
  have hG := high_gradient_germ hSplit.symm
  rw [high_gradient_add hV₀.1 hCorr.1] at hG
  exact hSum.congr hG

end QG.Scalar.Fields
