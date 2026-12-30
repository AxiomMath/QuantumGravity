import QG.Scalar.Fields.Newton.Angular.NewtonEdgeLimit
import QG.Scalar.Fields.Newton.Spin.NewtonDilationLimit
import QG.Scalar.Fields.Newton.Spin.NewtonWickMargin
import QG.Scalar.Fields.Newton.Spin.NewtonScaleBall
import QG.Scalar.Fields.Newton.Spin.NewtonCommutingShear

/-! The two raw Taylor values at the same moving physical center. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.BH.RegularFlow Canonical.CellRegion
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private dilatedEnergy_eq_weighted from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private pathExport_label_energy pathExport_norm_scaled from QG.Scalar.Laboratory.Paths.PathExportInverse

set_option autoImplicit false
set_option maxRecDepth 8192

/-- A single cost determined before the stage, saturation coefficient and region.
It puts the active shell inside both analytic radii and both saturation margins. -/
def newtonOpeningBudget (c : Constants) : ℝ :=
  max (newtonTaylorBudget c) (6 * Real.sqrt c.mass /
    min (newton_edge_limit c).choose (einsteinStationary c).radius)

theorem newtonOpeningBudget_pos (c : Constants) : 0 < newtonOpeningBudget c :=
  (newtonTaylorBudget_pos c).trans_le (le_max_left _ _)

private theorem opening_radii {c : Constants} {a b₀ : ℝ}
    (h : newtonOpeningBudget c * Real.sqrt a ≤ min 1 b₀) :
    newtonTaylorBudget c * Real.sqrt a ≤ min 1 b₀ ∧
      3 * Real.sqrt (c.mass*a) < min (newton_edge_limit c).choose (einsteinStationary c).radius := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hr := lt_min (newton_edge_limit c).choose_spec.1 (einsteinStationary c).positive
  refine ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans h, ?_⟩
  have h' := (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)).trans
    (h.trans (min_le_left _ _))
  rw [div_mul_eq_mul_div, div_le_iff₀ hr, one_mul] at h'
  rw [Real.sqrt_mul hm.le]
  linarith only [h',hr]

private theorem free_scaled {y : Amp} (hy : X 2 y) {s : ℝ} (hs : 0 < s) :
    strongFree (trialStrongPoint (dilatedEnergy_X_of_pos hs hy).1) = s * normAmp y ^ 2 := by
  have hz := (dilatedEnergy_X_of_pos hs hy).1
  have hyA := (amplitude_norm_of_X hz).1
  change trialFreeColumnEnergy (trialDeweightCoordinates (coordinates 2 (dilatedEnergy s y))) = _
  rw [trialDeweightCoordinates_physical hz, trialFreeColumnEnergy_physical hyA, pair_norm_sq hyA,
    ← Complex.ofReal_pow, Complex.ofReal_re, dilatedEnergy_eq_weighted hs,
    pathExport_norm_scaled (amplitude_norm_of_X hy).1 hs (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt hs.le]

private theorem shell_energy (c : Constants) (f : Amp) {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    toEnergy c (newtonShellLabel f L r) = dilatedEnergy (L/r) (toEnergy c f) := by
  rw [dilatedEnergy_eq_weighted (div_pos hL hr)]
  simpa only [newtonShellLabel, one_mul] using pathExport_label_energy c f (div_pos hL hr) 1

set_option maxHeartbeats 1300000 in
/-- Both lower edges have this same limit, including the varying ratio L/r.
The physical inverse shear and stationary remainder are evaluated at the limit. -/
theorem newton_wick_limit {c : Constants} (a : ℝ) (b ℓ : ℕ → ℝ)
    {j : ℕ → ℕ} (hj : ∀ n, 3 ≤ j n) (hb : ∀ n, 0 < b (j n))
    (hbj : ∀ n, b (j n) ≤ (j n:ℝ)^18) (hℓ : ∀ n, 1 ≤ ℓ (j n))
    (hjt : Tendsto j atTop atTop) (hℓt : Tendsto ℓ atTop atTop)
    {q : ℝ} (hq : 1 ≤ q) {L r : ℕ → ℝ} {s : ℝ}
    (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n) (hs : 0 < s)
    (ht : Tendsto (fun n => L n / r n) atTop (𝓝 s))
    {f : ℕ → Amp} (hf : ∀ n, Amplitude (f n)) (hX : ∀ n, X 2 (toEnergy c (f n)))
    {y : Amp} (hy : X 2 y) (hY : Tendsto (fun n => xNorm 2 (toEnergy c (f n) - y)) atTop (𝓝 0))
    (hSmall : xNorm 2 (dilatedEnergy s y) < (newton_edge_limit c).choose) :
    Tendsto (fun n => (newtonWickValues c a b ℓ (j n)
      (newtonShellLabel (f n) (L n) (r n)) q).1) atTop
      (𝓝 ((s * normAmp y ^ 2)^2 * trialEinsteinPhysicalRemainder c
        (trialStrongPoint (dilatedEnergy_X_of_pos hs hy).1))) := by
  have hr₀ (n : ℕ) := div_pos (hL n) (hr n)
  have hDil := newton_dilation_limit hr₀ hs ht hX hy hY
  have hsize : ‖trialStrongPoint (dilatedEnergy_X_of_pos hs hy).1‖ <
      (newton_edge_limit c).choose :=
    (coordinates_norm_le_xNorm (dilatedEnergy_X_of_pos hs hy).1).trans_lt hSmall
  have hMass := (newton_edge_limit c).choose_spec.2 trialProfiles a hq j hj
    (fun n => ℓ (j n)) hℓ hjt (hℓt.comp hjt) hsize hDil
  rw [free_scaled hy hs] at hMass
  refine hMass.congr fun n => ?_
  have hF : Amplitude (newtonShellLabel (f n) (L n) (r n)) :=
    line_valid (dilate_valid (hr₀ n) (hf n)) (L n / r n)
  have hZ : X 2 (toEnergy c (newtonShellLabel (f n) (L n) (r n))) := by
    rw [shell_energy c _ (hL n) (hr n)]
    exact (dilatedEnergy_X_of_pos (hr₀ n) (hX n)).1
  rw [newton_wick_mass c a b ℓ (hj n) (hb n) (hbj n) (hℓ n) hq hF hZ]
  exact congrArg (trialEinsteinCenterMass _ _ _ _)
    (Subtype.ext (congrArg (coordinates 2) (shell_energy c _ (hL n) (hr n)).symm))

/-- On a commuting label the physical shear fixes the limiting point at
every active scale. The stationary energy on the whole scale interval
is on the branch of the Einstein chart. -/
theorem newton_commuting_remainder {c : Constants} {a b₀ : ℝ} (ha : 0 < a)
    (hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 b₀)
    {z : Label} (hz : commutingShift z = 0) (hc : smallData (QG.Geometry.einsteinChart c).radius z)
    (hY : xNorm 2 (energyData c z) ≤ Real.sqrt (c.mass*a)/4)
    {s : ℝ} (hs : 1 ≤ s) (hu : s * normAmp (energyData c z)^2 ≤ 2 * (c.mass*a)) :
    let hy := Canonical.CarrierLabels.smoothLabels c z
    let hX := (dilatedEnergy_X_of_pos (zero_lt_one.trans_le hs) (hy 2)).1
    xNorm 2 (dilatedEnergy s (energyData c z)) < (newton_edge_limit c).choose ∧
    trialEinsteinPhysicalRemainder c (trialStrongPoint hX) =
      s * ((QG.Geometry.einsteinChart c).energy z - normAmp (energyData c z)^2) := by
  intro hy hX
  have hRad := lt_min_iff.mp (opening_radii hSmall).2
  have hSize := newton_scale_ball ha (hy 2) hY hs hu s ⟨hs,le_rfl⟩
  have hB : inBall (einsteinStationary c).radius (energyData c z) :=
    ⟨hy 2, hY.trans_lt (by linarith only [hRad.2, Real.sqrt_nonneg (c.mass*a)])⟩
  have hScale := newton_stationary_scale_of_bounds (einsteinStationary c) ha hy hY hs hu hRad.2
  have hs₀ := zero_lt_one.trans_le hs
  refine ⟨hSize.trans_lt hRad.1, ?_⟩
  let p := coordinates 2 (dilatedEnergy s (energyData c z))
  change (einsteinStationary c).e (p - trialEinsteinStrongShear c p p) -
    strongFree (trialStrongPoint hX) = _
  rw [newton_commuting_shear c hz hs₀, sub_zero, free_scaled (hy 2) hs₀,
    hScale, (einsteinStationary c).agrees z hc hB, mul_sub]

end QG.Scalar.Fields
