import QG.Scalar.Fields.Newton.Activation.NewtonActivationPlateau
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Laboratory.Newton.Flow.NewtonOrderedPlateau
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets

/-! Physical activation and bounded ordered readings at moving strong points. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Recognition Scattering Canonical.CellRegion Canonical.RadialDelay
open Canonical.BH.RegularFlow (Phase coordinates)
open QG.Scalar.Geometry (xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet
  (amplitude_norm_of_X freeSpace freeSpace_realize x_sub xNorm_sub_tendsto_of_coordinates)
open QG.Scalar.Laboratory (newtonPoint newton_point_eq newton_ordered_center_limit)
open private X_ae toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli

set_option autoImplicit false

private abbrev E := ↥freeSpace

private theorem orbit_consistency_flux_bound {y : Amp} (hy : Amplitude y) :
    ‖flux y‖ ≤ normAmp y ^ 2 := by
  have hρ : Integrable (ScalarModel.sq y) volume :=
    integrable_finsetSum _ fun i _ => (hy.1 i).integrable_norm_pow (by decide)
  have hNonneg (k : Space3) : 0 ≤ ScalarModel.sq y k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hFlux : flux y = ∫ k : Space3, ScalarModel.sq y k • unitDirection k := by
    simp only [flux, unitDirection, smul_smul, div_eq_mul_inv]
  rw [hFlux, ← energy_annuli_density_norm y hy]
  refine norm_integral_le_of_norm_le hρ (.of_forall fun k => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hNonneg k)]
  exact mul_le_of_le_one_right (hNonneg k) (norm_unitDirection_le_one k)

/-- Strongly converging points have physical representatives with unit activation and
bounded centres at both ordered lower edges on the active mass support. -/
theorem orbit_consistency_activation {c : Constants} {M : UpperMesh}
    (d : Design c M) (F : Profiles) {a : ℝ} (ha : 0 < a) {b i : ℕ → ℕ}
    (hb : Tendsto b atTop atTop) (hi : Tendsto i atTop atTop)
    {L : ℕ → ℝ} (hL : ∀ n, 0 < L n) {s : ℝ} (hs : 0 < s)
    (hRatio : Tendsto (fun n => L n / scale (i n)) atTop (𝓝 s))
    {u : ℕ → E} {y : Amp} (hy : X 2 y) (hPos : 0 < normAmp y)
    (hSmall : xNorm 2 y < Real.sqrt (c.mass * a) / (4 * (1 + c.length ^ 2)))
    (hu : Tendsto u atTop (𝓝 (newtonPoint y)))
    (hMass : ∀ n, movingOrderedWaitTaylorMassProfile c a
      (L n / scale (i n) * strongFree (u n)) ≠ 0)
    (hUpper : s * normAmp y ^ 2 ≤ 7/4 * (c.mass * a)) :
    ∃ f : ℕ → Amp, ∃ hf : ∀ n, X 2 (toEnergy c (f n)),
      (∀ n, trialStrongPoint (hf n) = u n) ∧
      ∀ᶠ n in atTop,
        newtonActivationValue d F a (i n) (trialOrderedExteriorTaper d.windows (i n))
          (f n) (L n) = 1 ∧
        ∀ q : ℝ, q = 1 ∨ q = 2 →
          let j := d.windows.stage (scale (i n))
          ‖newtonOrderedCenter c F j q (scale (i n)) (trialOrderedHeight (b j)) (f n) (L n)‖ ≤ 16 * a := by
  choose z hz hCoord using fun n => freeSpace_realize (u n).property
  let f (n : ℕ) := toAmp c (z n)
  have hAE (n : ℕ) := toEnergy_toAmp c (z n)
  have hf (n : ℕ) : X 2 (toEnergy c (f n)) := X_ae (hz n) (hAE n).symm
  have hCoords (n : ℕ) : coordinates 2 (toEnergy c (f n)) = (u n : Phase) :=
    (Canonical.SmallBranch.coordinates_congr (hf n) (hz n) (hAE n)).trans (hCoord n)
  have hPoint (n : ℕ) : trialStrongPoint (hf n) = u n := Subtype.ext (hCoords n)
  have hLimitCoord : Tendsto (fun n => (u n : Phase)) atTop (𝓝 (coordinates 2 y)) := by
    rw [newton_point_eq hy] at hu
    exact tendsto_subtype_rng.mp hu
  have hStrong : Tendsto (fun n => xNorm 2 (toEnergy c (f n) - y)) atTop (𝓝 0) :=
    xNorm_sub_tendsto_of_coordinates hy (.of_forall hf)
      (hLimitCoord.congr fun n => (hCoords n).symm)
  have hWeak : Tendsto (fun n => normAmp (toEnergy c (f n) - y)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Real.sqrt_nonneg _)
      (fun n => (amplitude_norm_of_X (x_sub (hf n) hy)).2) hStrong
  have hMassAmp (n : ℕ) : movingOrderedWaitTaylorMassProfile c a
      (L n / scale (i n) * normAmp (toEnergy c (f n)) ^ 2) ≠ 0 := by
    rw [← weakNorm_physical (hf n), ← strongFree_weakNorm, hPoint]
    exact hMass n
  let R := Real.sqrt (c.mass * a) / (4 * (1 + c.length ^ 2))
  have hSmallEventually : ∀ᶠ n in atTop, xNorm 2 (toEnergy c (f n)) ≤ R := by
    filter_upwards [hStrong.eventually_lt_const (sub_pos.mpr hSmall)] with n hn
    have hTriangle := xNorm_add_le (x_sub (hf n) hy) hy
    rw [sub_add_cancel] at hTriangle
    exact hTriangle.trans (le_of_lt ((lt_sub_iff_add_lt).mp hn))
  have hyAmp := (amplitude_norm_of_X hy).1
  have hActivation : ∀ᶠ n in atTop,
      newtonActivationValue d F a (i n) (trialOrderedExteriorTaper d.windows (i n))
        (f n) (L n) = 1 := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hSmallEventually
    have hShift : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
    have hTail := newton_activation_plateau d F ha
      (i := fun n => i (n + N)) (L := fun n => L (n + N)) (f := fun n => f (n + N))
      (hi.comp hShift) (fun n => hL (n + N)) hs (hRatio.comp hShift)
      (fun n => hf (n + N)) (fun n => hN (n + N) (by omega))
      (fun n => hMassAmp (n + N)) hyAmp hPos (hWeak.comp hShift)
    obtain ⟨K, hK⟩ := eventually_atTop.mp hTail
    refine eventually_atTop.mpr ⟨K + N, fun n hn => ?_⟩
    simpa only [Nat.sub_add_cancel (show N ≤ n by omega)] using hK (n - N) (by omega)
  let r (n : ℕ) := scale (i n)
  let j (n : ℕ) := d.windows.stage (r n)
  let h (n : ℕ) := trialOrderedHeight (b (j n))
  have hr (n : ℕ) : 0 < r n := by dsimp only [r, scale]; positivity
  have hj : Tendsto j atTop atTop :=
    d.windows.unbounded.comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hi)
  have hBits : Tendsto (fun n => (b (j n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hb.comp hj)
  have hHeight : Tendsto h atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right _ _)
      (Real.tendsto_log_atTop.comp (tendsto_atTop_mono
        (fun _ => le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)) hBits))
  let m := s / c.mass * normAmp y ^ 2
  let p := s / c.mass * ‖flux y‖
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hCoeff : 0 ≤ s / c.mass := div_nonneg hs.le hm.le
  have hMassBound : m ≤ (7/4) * a := by
    dsimp only [m]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hm).mpr (hUpper.trans_eq (by ring))
  have hFluxBound : p ≤ m := mul_le_mul_of_nonneg_left (orbit_consistency_flux_bound hyAmp) hCoeff
  have hCentreBound : ‖(m, p, m)‖ ≤ (7/4) * a := by
    have hm₀ : 0 ≤ m := mul_nonneg hCoeff (sq_nonneg _)
    have hp₀ : 0 ≤ p := mul_nonneg hCoeff (norm_nonneg _)
    simpa only [Prod.norm_def, Real.norm_of_nonneg hm₀, Real.norm_of_nonneg hp₀] using
      max_le hMassBound (max_le (hFluxBound.trans hMassBound) hMassBound)
  have hCentreSmall : ‖(m, p, m)‖ < 16 * a :=
    hCentreBound.trans_lt (by linarith only [ha])
  have hOrdered {q : ℝ} (hq : 0 < q) :
      ∀ᶠ n in atTop, ‖newtonOrderedCenter c F (j n) q (r n) (h n) (f n) (L n)‖ ≤ 16 * a :=
    ((newton_ordered_center_limit c F hj hHeight hL hr hs hq hRatio
      (fun n => (amplitude_norm_of_X (hf n)).1) hyAmp hWeak).norm.eventually_lt_const
        hCentreSmall).mono fun _ hn => hn.le
  refine ⟨f, hf, hPoint, ?_⟩
  filter_upwards [hActivation, hOrdered zero_lt_one, hOrdered (by norm_num : (0 : ℝ) < 2)]
    with n hActive hOne hTwo
  refine ⟨hActive, fun q hq => ?_⟩
  rcases hq with rfl | rfl
  · exact hOne
  · exact hTwo

end QG.Scalar.Dynamics.Einstein
