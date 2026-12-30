import QG.Scalar.Fields.Newton.Angular.HighDirectionalPair
import QG.Scalar.Fields.Newton.Angular.HighDirectionalProfile
import QG.Scalar.Fields.Newton.Angular.HighWordTerms

/-! The ordinary part of the actual signed row has the scaled chart bound of
`sp:II:dy:fit`, including both weak tests. The off-shell case uses local vanishing of the
actual masks. -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private directional_const from QG.Scalar.Fields.Newton.Angular.HighDirectionalHeight

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

private abbrev E := ↥freeSpace

/-- The scale factor r/L restores the square of the weak radius.
The strong radius of the chart has size d R² at the interpolation
scale R, so the scalar price is C d³ R². -/
theorem high_ordinary_chart (c : Constants) (m : ℕ) {a C₀ b₀ : ℝ}
    (ha : 0 < a) (hC₀ : 0 < C₀) (hb₀ : 0 < b₀) :
    let K := 4*c.length^2/c.mass/(a/8)
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ᶠ j : ℕ in atTop,
    ∀ {M : UpperMesh} (dsg : Design c M) (F : Profiles) (i : ℕ),
    dsg.windows.stage (scale i) = j → ∀ {L : ℝ} (hL : 0 < L),
    ∀ (hj : 3 ≤ dsg.windows.stage (scale i)) {b ℓ : ℝ}
      (hb : 0 < b) (hbj : b ≤ (dsg.windows.stage (scale i):ℝ)^18) (hℓ : 0 < ℓ),
      1 ≤ b → 1 ≤ L/scale i → K*(j:ℝ)^2 ≤ ℓ →
    ∀ {x : Realized c} {loss : ℝ} {ps : List TrialRealTaylorTerm}
      (W : TrialOrderedGramStageData x F ha C₀ b₀ loss hj hb hbj hℓ ps), W.controls →
      let V := highOrdinaryRow dsg F a i hL hj hb hbj hℓ W.saturation W.slack
      ContDiff ℝ ∞ V → ∀ y : E, ‖y‖ ≤ ρ → 0 < weakNorm y →
      ∀ {R : ℝ}, 1 ≤ R → weakNorm y * R^2 ≤ ρ → HighWordChartJets m y V (weakNorm y) R C := by
  intro K
  let P := ℝ × (Fin m → ℝ)
  let M := 12 * ((m:ℝ) + 1)
  let A := c.mass * a / 2
  let B := (2*M)^2 * (2*(c.mass*a))
  have hc := planck_pos c
  have hM : 1 ≤ M := by dsimp only [M]; linarith only [Nat.cast_nonneg (α := ℝ) m]
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B,M]; positivity
  obtain ⟨ρ,C,hρ,hC,hPair⟩ := high_directional_pair P c m ha hA hB hC₀ hb₀
  obtain ⟨J,hJ,hProfile⟩ := high_directional_profile P c m ha hB
  obtain ⟨G,hG,hMask⟩ := high_directional_mask P c ha hB m
  let U := 4 * (2:ℝ)^m
  let D₀ := U*J*(U*(A⁻¹*G)*(C*(2*M)))
  let r := min (high_phase_plateau c ha).choose (ρ/(2*M))
  have hr : 0 < r := lt_min (high_phase_plateau c ha).choose_spec.1
    (div_pos hρ (by positivity))
  have hD₀ : 0 < D₀ := by dsimp only [D₀,U]; positivity
  refine ⟨r,D₀,hr,hD₀,?_⟩
  filter_upwards [hPair] with j hPair
  intro mesh dsg F i hi L hL hj b ℓ hb hbj hℓ hb₁ hs hWidth x loss ps W hW V hSmooth y hy hd
    R hR hSmall T hAt hWeak hStrong
  let d := weakNorm y
  let u : P := (1,0)
  let D := M * (2*d)
  let t := M * (2*d*R^2)
  let s := L/scale i
  have hu : ‖u‖ ≤ 1 := by
    change ‖((1 : ℝ), (0 : Fin m → ℝ))‖ ≤ 1
    rw [Prod.norm_def]
    simp
  have hT : T u = y := hAt
  have hD : 0 < D := by dsimp only [D,d]; positivity
  have hDt : D ≤ t := mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR)) (zero_le_one.trans hM)
  have ht : t ≤ ρ := by
    rw [show t = 2*M*(d*R^2) by unfold t; ring]
    exact (le_div_iff₀' (by positivity : 0 < 2*M)).mp (hSmall.trans (min_le_right _ _))
  have hOff (hz : V =ᶠ[𝓝 y] 0) : HighDirectionalJets m u T D V (D₀*d^3*R^2) := by
    have he : (fun _ => (0:ℝ)) =ᶠ[𝓝 (T u)] V := by rw [hT]; exact hz.symm
    exact ((directional_const (k := m) (u := u) (T := T) (d := D) 0).congr_of_eventuallyEq
      he hSmooth).mono (by rw [abs_zero]; dsimp only [d]; positivity)
  by_cases hShell : s * strongFree y ∈ Icc A (2*(c.mass*a))
  swap
  · apply hOff
    filter_upwards [high_directional_profile_zero c ha s y hShell] with z hz
    change movingOrderedWaitTaylorMassProfile c a (s * strongFree z)^2 = 0 at hz
    simp only [V,highOrdinaryRow,← show s = L/scale i from rfl,hz,zero_mul,Pi.zero_apply]
  by_cases hDil : s ≤ K*(j:ℝ)^2
  swap
  · apply hOff
    have hLarge : K*(dsg.windows.stage (scale i):ℝ)^2 < s := by rw [hi]; exact lt_of_not_ge hDil
    filter_upwards [high_soft_mask_zero dsg F i hj hL ha y (hy.trans (min_le_left _ _)) hLarge]
      with z hz
    change highSoftMask a (fun p => highPhaseActivation dsg F i hL p.succ z) = 0 at hz
    simp only [V,highOrdinaryRow,hz,mul_zero,zero_mul,Pi.zero_apply]
  have hShell' : s*d^2 ∈ Icc A (2*(c.mass*a)) := by
    simpa only [strongFree_weakNorm,d] using hShell
  have hClock : s * D^2 ∈ Icc A B := by
    rw [show s*D^2 = (2*M)^2*(s*d^2) by unfold D; ring]
    exact ⟨hShell'.1.trans (le_mul_of_one_le_left (hA.le.trans hShell'.1)
      (one_le_pow₀ (by linarith only [hM] : 1 ≤ 2*M))),
      mul_le_mul_of_nonneg_left hShell'.2 (sq_nonneg _)⟩
  have hRow := (hPair dsg F i hi hL hj hb hbj hℓ hb₁ W hW T u hu hD hDt ht hWeak hStrong hs
    (hDil.trans hWidth) hDil hClock (hT.symm ▸ hShell.2)).1
  have hF := hProfile hs T hWeak hClock.2 u hu
  have hG' := hMask dsg F i hL T hWeak hClock.2 u hu
  have hInv : |scale i/L| ≤ A⁻¹*d^2 := by
    have hScale : 0 < scale i := by unfold scale; positivity
    rw [abs_of_pos (div_pos hScale hL),← inv_div,← div_eq_inv_mul]
    rw [inv_le_comm₀ (zero_lt_one.trans_le hs) (div_pos (pow_pos hd _) hA)]
    rw [inv_div]
    exact (div_le_iff₀ (pow_pos hd _)).mpr hShell'.1
  refine (hF.mul (((hG'.const_mul (scale i/L)).mono
    (mul_le_mul_of_nonneg_right hInv hG.le)).mul hRow)).mono ?_
  dsimp only [D₀,U,t,d]
  ring_nf
  exact le_rfl

end QG.Scalar.Fields
