import QG.Scalar.Laboratory.Newton.Flow.NewtonBandClock
import QG.Scalar.Laboratory.Newton.Flow.NewtonBandCurve
import QG.Scalar.Laboratory.Newton.Flow.NewtonBandDerivative

/-! A canonical solved trajectory from the spectral-band factorization. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_add coordinates_smul coordinates_norm_le_xNorm
  x_add x_smul xNorm_sq xNorm_nonneg)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weightedL2Limit_of_coordinates from QG.Scalar.Geometry.Flow.CutFlow

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- For a finite band energy, one smooth trajectory and physical gradient
solve every signed subinterval on which the strong norm stays in range. -/
theorem newton_band_solution {f : E → ℝ} {r D τ : ℝ} (hf : NewtonInteraction f r D 1)
    (hr : 0 < r) (hτ : 0 ≤ τ) (N : ℕ) {Φ : ℝ → E → ℝ}
    (split : ∀ z, strongFree z + f z = Φ (strongFree z) (newtonCut N z))
    (hΦ : ∀ x, Differentiable ℝ (fun e => Φ e x))
    (hc : Continuous (fun z : E => deriv (fun e => Φ e (newtonCut N z)) (strongFree z)))
    {z : Amp} (hz : SmoothEnergy z) :
    ∃ (y : ℝ → Amp) (grad : Amp → Amp), y 0 =ᵐ[volume] z ∧
      (∀ t, SmoothEnergy (y t)) ∧
      (∀ m, ContinuousOn (fun s => xNorm m (y s)) (Icc (-τ) τ)) ∧
      (∀ t, X 2 (grad (y t)) ∧
        newtonPoint (grad (y t)) = newtonPoint (y t) + newtonGradient f (newtonPoint (y t))) ∧
      ∀ T, 0 ≤ T → T ≤ τ → (∀ s, |s| ≤ T → xNorm 2 (y s) ≤ r) → solves (r + 1) grad z y T := by
  classical
  let v := z - energyCutoff N z
  have hv : SmoothEnergy v := newton_complement_smooth N hz
  have hvc : energyCutoff N v = 0 := by
    change energyCutoff N (z - energyCutoff N z) = 0
    funext k
    by_cases hk : k ∈ Metric.ball (0 : Space3) (N : ℝ) <;> simp [energyCutoff, hk]
  have hτ' : 0 < τ + 1 := by linarith
  have hSub : Icc (-τ) τ ⊆ Ioo (-(τ + 1)) (τ + 1) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨u, hu₀, hu, huC⟩ := newton_band_curve hf hr N (hz 2) (hv 2) hτ'
  obtain ⟨θ, hθ₀, hθ⟩ := newton_band_clock N hc hτ' (fun s => (hu s).1 2) (hv 2)
    (fun t ht => (huC t ht).1 2)
  let y (t : ℝ) := u t + freeFlight (θ t) v
  have hy (t : ℝ) : SmoothEnergy (y t) := fun m => x_add ((hu t).1 m) (freeFlight_X (θ t) (hv m))
  have hy₀ : y 0 =ᵐ[volume] z := by
    filter_upwards [hu₀] with k hk
    change (u 0 + freeFlight (θ 0) v) k = z k
    simp [hθ₀, freeFlight_zero, v, hk]
  have hRot (t : ℝ) (m : ℕ) : xNorm m (y t) = xNorm m (u t + v) :=
    (newton_band_rotation N (hu t).1 hv (hu t).2 hvc (θ t)).1 m
  have hyNorm (m : ℕ) : ContinuousOn (fun s => xNorm m (y s)) (Icc (-τ) τ) := by
    have hU : ContinuousOn (fun s => coordinates m (u s)) (Ioo (-(τ + 1)) (τ + 1)) :=
      continuousOn_of_forall_continuousAt fun t ht => (huC t ht).1 m
    have hCoord : ContinuousOn (fun s => coordinates m (u s + v))
        (Ioo (-(τ + 1)) (τ + 1)) :=
      (hU.add continuousOn_const).congr fun s _ => coordinates_add ((hu s).1 m) (hv m)
    apply ((phaseXTwo_continuous.comp_continuousOn hCoord).mono hSub).congr
    intro s _
    change xNorm m (y s) = phaseXTwo (coordinates m (u s + v))
    rw [hRot, phaseXTwo, ← xNorm_sq (x_add ((hu s).1 m) (hv m)),
      Real.sqrt_sq (xNorm_nonneg _ _)]
  have hRep (x : Amp) (hx : SmoothEnergy x) : ∃ g, SmoothEnergy g ∧
      newtonPoint g = newtonPoint x + newtonGradient f (newtonPoint x) := by
    obtain ⟨g, hg, hg'⟩ := hf.smooth_rep hr.le hx
    refine ⟨x + g, fun m => x_add (hx m) (hg m), ?_⟩
    rw [newton_point_add (hx 2) (hg 2), hg']
  let grad (x : Amp) := if hx : SmoothEnergy x then (hRep x hx).choose else 0
  have hGrad (x : Amp) (hx : SmoothEnergy x) : SmoothEnergy (grad x) ∧
      newtonPoint (grad x) = newtonPoint x + newtonGradient f (newtonPoint x) := by
    dsimp only [grad]
    rw [dite_eq_left hx]
    exact (hRep x hx).choose_spec
  have hPair : NewtonKernelPair (fun x => strongFree x + f x) :=
    NewtonKernelPair.of_exists fun x => ⟨_, hf.gradient x⟩
  refine ⟨y, grad, hy₀, hy, hyNorm, fun t => ⟨(hGrad (y t) (hy t)).1 2, (hGrad (y t) (hy t)).2⟩, ?_⟩
  intro T _ hTτ hBound
  refine ⟨hy₀, fun t ht => ⟨⟨hy t 2, (hBound t (abs_le.mpr ht)).trans_lt (by linarith)⟩, hy t, ?_⟩⟩
  intro m
  have ht' := hSub (abs_le.mp ((abs_le.mpr ht).trans hTτ))
  have hFit : ‖newtonPoint (u t + v)‖ ≤ r := by
    have hSum := x_add ((hu t).1 2) (hv 2)
    rw [newton_point_eq hSum]
    change ‖coordinates 2 (u t + v)‖ ≤ r
    refine (coordinates_norm_le_xNorm hSum).trans ?_
    rw [← hRot t 2]
    exact hBound t (abs_le.mpr ht)
  have hg := (hGrad (y t) (hy t)).1
  have hTotal : newtonPoint (grad (y t)) =
      newtonGradient (fun x => strongFree x + f x) (newtonPoint (y t)) :=
    (hGrad (y t) (hy t)).2.trans (newton_gradient_eq (hf.gradient (newtonPoint (y t)))).symm
  have hd : HasDerivAt (fun s => coordinates m (y s))
      (coordinates m (vectorField (grad (y t)))) t :=
    newton_band_derivative N hPair split hΦ hv hvc hu hg hTotal
      ((huC t ht').2 hFit) (hθ t ht') m
  apply weightedL2Limit_of_coordinates (newton_vector_smooth hg m)
    (Eventually.of_forall fun h => x_smul h⁻¹ (x_sub (hy (t + h) m) (hy t m)))
  refine hd.tendsto_slope_zero.congr' (Eventually.of_forall fun h => ?_)
  change h⁻¹ • (coordinates m (y (t + h)) - coordinates m (y t)) =
    coordinates m (h⁻¹ • (y (t + h) - y t))
  rw [coordinates_smul _ (x_sub (hy (t + h) m) (hy t m)), coordinates_sub (hy (t + h) m) (hy t m)]

end QG.Scalar.Laboratory
