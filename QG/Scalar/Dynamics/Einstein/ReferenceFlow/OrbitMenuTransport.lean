import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitMenuRate
import QG.Scalar.Geometry.Dirichlet.SolvedCurve
import QG.Scalar.Laboratory.Newton.Flow.NewtonOrbit

/-! Uniform bounds for a rescaled signed orbit on the finite-menu interval. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering QG.Scalar.Laboratory QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry (dilatedEnergy)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private weakNorm weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- Transport the signed arc, amplitude floor, and speed to one finite
Hamiltonian on the entire rescaled interval. -/
theorem orbit_menu_transport {r d K a T : ℝ} (hr : 0 < r) (hd : 0 < d) (hK : 0 ≤ K)
    (haLo : 1/2 ≤ a) (haHi : a ≤ 1)
    {x : Amp} {grad : Amp → Amp} {y : ℝ → Amp} (hSol : solves 2 grad x y T)
    (hy : ∀ t, SmoothEnergy (y t)) {f F : ↥freeSpace → ℝ} (hF : NewtonKernelPair F)
    (hArc : ∀ t, |t| ≤ T → xNorm 6 (y t) ≤ r/128 ∧ d ≤ normAmp (y t) ∧
      SmoothEnergy (grad (y t)) ∧ xNorm 3 (grad (y t)) ≤ K ∧
      newtonPoint (grad (y t)) = newtonPoint (y t) + newtonGradient f (newtonPoint (y t)) ∧
      f =ᶠ[𝓝 (newtonPoint (y t))] (fun p => a⁻¹ * F
        (newtonPhaseDilation (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) haLo) p))) :
    let Y := fun s => dilatedEnergy a (y (s / a))
    (∀ s, |s| ≤ a*T → SmoothEnergy (Y s) ∧ xNorm 6 (Y s) ≤ r/2 ∧
      ∃ G : Amp, SmoothEnergy G ∧
        newtonPoint G = newtonPoint (Y s) + newtonGradient F (newtonPoint (Y s)) ∧
        HasDerivAt (newtonPoint ∘ Y) (newtonPoint (vectorField G)) s) ∧
    (∀ s, |s| ≤ a*T → d/2 ≤ normAmp (Y s)) ∧
    (∀ s, |s| ≤ a*T → ‖deriv (newtonPoint ∘ Y) s‖ ≤ 24*K) := by
  intro Y
  have ha : 0 < a := (by norm_num : (0 : ℝ) < 1/2).trans_le haLo
  have haInv : a⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ ha]
    linarith only [haLo]
  have haSqrt : Real.sqrt a ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt haHi
  have haFloor : 1/2 ≤ Real.sqrt a := Real.le_sqrt_of_sq_le ((by norm_num : (1/2 : ℝ)^2 ≤ 1/2).trans haLo)
  have hWeighted (m : ℕ) {v : Amp} (hv : X m v) {B : ℝ} (hB : 0 ≤ B)
      (hBound : xNorm m v ≤ B) : xNorm m (dilatedEnergy a v) ≤ (2 : ℝ)^m * B := by
    have hMax : max 1 a⁻¹ ≤ 2 := max_le (by norm_num) haInv
    calc
      _ ≤ Real.sqrt a * (max 1 a⁻¹)^m * xNorm m v := (dilatedEnergy_X_of_pos ha hv).2
      _ ≤ Real.sqrt a * (max 1 a⁻¹)^m * B := mul_le_mul_of_nonneg_left hBound (by positivity)
      _ ≤ (1 * (2 : ℝ)^m) * B := mul_le_mul_of_nonneg_right
        (mul_le_mul haSqrt (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hMax m)
          (by positivity) zero_le_one) hB
      _ = _ := by rw [one_mul]
  have transported (s : ℝ) (hs : |s| ≤ a*T) :
      (SmoothEnergy (Y s) ∧ xNorm 6 (Y s) ≤ r/2 ∧
        ∃ G : Amp, SmoothEnergy G ∧
          newtonPoint G = newtonPoint (Y s) + newtonGradient F (newtonPoint (Y s)) ∧
          HasDerivAt (newtonPoint ∘ Y) (newtonPoint (vectorField G)) s) ∧
      d/2 ≤ normAmp (Y s) ∧ ‖deriv (newtonPoint ∘ Y) s‖ ≤ 24*K := by
    let t := s / a
    have ht : |t| ≤ T := by
      dsimp only [t]
      rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, mul_comm T a]
      exact hs
    obtain ⟨hSize, hFloor, hg, hGradBound, hGrad, hGerm⟩ := hArc t ht
    let G := dilatedEnergy a (grad (y t))
    have hY : SmoothEnergy (Y s) := fun m => (dilatedEnergy_X_of_pos ha (hy t m)).1
    have hG : SmoothEnergy G := fun m => (dilatedEnergy_X_of_pos ha (hg m)).1
    have hYSize : xNorm 6 (Y s) ≤ r/2 :=
      (hWeighted 6 (hy t 6) (div_nonneg hr.le (by norm_num)) hSize).trans_eq (by ring)
    have hYFloor : d/2 ≤ normAmp (Y s) := calc
      _ = (1/2) * d := by ring
      _ ≤ Real.sqrt a * normAmp (y t) := mul_le_mul haFloor hFloor hd.le (Real.sqrt_nonneg a)
      _ = _ := by
        rw [← weakNorm_physical (hy t 2), ← weakNorm_physical (hY 2)]
        change _ = weakNorm (trialStrongPoint (dilatedEnergy_X_of_pos ha (hy t 2)).1)
        rw [← newtonPhaseDilation_apply ha (hy t 2), newtonPhaseDilation_weakNorm]
    have hYGrad : newtonPoint G = newtonPoint (Y s) + newtonGradient F (newtonPoint (Y s)) :=
      orbit_menu_gradient ha (hy t) hg hF hGerm hGrad
    have hOriginalRate : HasDerivAt (newtonPoint ∘ y) (newtonPoint (vectorField (grad (y t)))) t :=
      newton_point_derivative (solves_coordinates_hasDerivAt hSol 2 t (abs_le.mp ht))
    have hRate : HasDerivAt (newtonPoint ∘ Y) (newtonPoint (vectorField G)) s := by
      have h := orbit_menu_rate ha hy hg hOriginalRate
      have hDate : a*t = s := by dsimp only [t]; field_simp
      rw [hDate] at h
      exact h
    have hGBound : xNorm 3 G ≤ 8*K := by
      simpa only [show (2 : ℝ)^3 = 8 by norm_num] using hWeighted 3 (hg 3) hK hGradBound
    have hAxes (j : Axis) := spatialAxis_bound 2 j (hG 3)
    obtain ⟨hVector, hVectorBound⟩ := vectorField_bound_of_spatial 2 (fun j => (hAxes j).1)
    refine ⟨⟨hY, hYSize, G, hG, hYGrad, hRate⟩, hYFloor, ?_⟩
    rw [hRate.deriv]
    calc
      _ ≤ xNorm 2 (vectorField G) := newton_point_norm_le hVector
      _ ≤ ∑ j : Axis, xNorm 2 (spatialAxis j G) := hVectorBound
      _ ≤ ∑ _ : Axis, 8*K := Finset.sum_le_sum fun j _ => (hAxes j).2.trans hGBound
      _ = 24*K := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, show Fintype.card Axis = 3 by rfl]
        push_cast
        ring
  exact ⟨fun s hs => (transported s hs).1, fun s hs => (transported s hs).2.1,
    fun s hs => (transported s hs).2.2⟩

end QG.Scalar.Dynamics.Einstein
