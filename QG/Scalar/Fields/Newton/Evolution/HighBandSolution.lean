import QG.Scalar.Laboratory.Newton.Flow.NewtonBandSolution
import QG.Scalar.Laboratory.Newton.Flow.NewtonSpatialChain

/-! Finite-band Hamiltonian solutions from strong bounds on the physical gradient. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_add coordinates_smul coordinates_norm_le_xNorm
  x_add x_smul xNorm_sq xNorm_nonneg)
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private radialProject radialProject_eq radialProject_bound radialProject_lipschitz
  bounded_lipschitz_ode from QG.Scalar.Geometry.Flow.CutExtension
open private const_of_zero_deriv weightedL2Limit_of_coordinates from QG.Scalar.Geometry.Flow.CutFlow
open private bandGenerator bandGenerator_cut from QG.Scalar.Laboratory.Newton.Flow.NewtonClippedEquation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

private theorem high_band_total_derivative {f : E → ℝ} (hf : NewtonKernelPair f) (z : E) :
    HasFDerivAt (fun x => strongFree x + f x)
      (trialWeakPhasePair (z + newtonGradient f z)) z := by
  rw [map_add]
  exact (strongFree_hasFDerivAt z).fun_add (hf z)

/-- The clipped equation has a supported strong phase solution on every
prescribed finite signed interval. It agrees with the physical cutoff
equation whenever the low state plus the fixed input belongs to the ball. -/
theorem high_clipped_equation {f : E → ℝ} {r D : ℝ}
    (hf : NewtonKernelPair f) (hSmooth : ContDiff ℝ ∞ (newtonGradient f))
    (hGradBound : ∀ x, ‖x‖ ≤ r → ‖newtonGradient f x‖ ≤ D ∧
      ‖fderiv ℝ (newtonGradient f) x‖ ≤ D)
    (hr : 0 < r) (N : ℕ) (z v : E) {T : ℝ}
    (hT : 0 < T) :
    ∃ q : ℝ → E, q 0 = newtonCut N z ∧ ∀ t ∈ Ioo (-T) T,
      newtonCut N (q t) = q t ∧ ContinuousAt q t ∧
        (‖q t + v‖ ≤ r → HasDerivAt (fun s => (q s : Phase))
          (cutJ N (newtonGradient (fun x => strongFree x + f x) (q t + v) : Phase)) t) := by
  let : CompleteSpace E := freeSpace_closed.completeSpace_coe
  let g := newtonGradient f
  let P (x : E) := radialProject r (x + v)
  let J := bandGenerator N
  let F (x : E) := J (P x + g (P x))
  have hD : 0 ≤ D := (norm_nonneg _).trans (hGradBound 0 (by simpa using hr.le)).1
  let C : ℝ≥0 := ⟨D, hD⟩
  have hG : LipschitzOnWith C g (Metric.closedBall (0 : E) r) := by
    apply (convex_closedBall (0 : E) r).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · exact fun x _ => hSmooth.differentiable (by simp) x
    · intro x hx
      have hx' : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp hx
      change ‖fderiv ℝ g x‖ ≤ D
      exact (hGradBound x hx').2
  have hP (x : E) : ‖P x‖ ≤ r := radialProject_bound hr (x + v)
  have hPLip : LipschitzWith 2 P := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [P, dist_add_right] using (radialProject_lipschitz hr).dist_le_mul (x + v) (y + v)
  have hGLip : LipschitzWith (C * 2) (g ∘ P) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc
      _ ≤ (C : ℝ) * dist (P x) (P y) :=
        hG.dist_le_mul _ (mem_closedBall_zero_iff.mpr (hP x)) _ (mem_closedBall_zero_iff.mpr (hP y))
      _ ≤ (C : ℝ) * (2 * dist x y) := mul_le_mul_of_nonneg_left (hPLip.dist_le_mul x y) C.coe_nonneg
      _ = _ := by simp only [NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc]
  have hJLip : LipschitzWith ‖J‖₊ J := J.lipschitzWith_of_opNorm_le le_rfl
  have hF : LipschitzWith (‖J‖₊ * (2 + C * 2)) F := hJLip.comp (hPLip.add hGLip)
  let M : ℝ≥0 := ‖J‖₊ * ⟨r + D, add_nonneg hr.le C.coe_nonneg⟩
  have hM (x : E) : ‖F x‖ ≤ M := by
    change ‖J (P x + g (P x))‖ ≤ ‖J‖ * (r + D)
    exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add (hP x) (hGradBound _ (hP x)).1)) (norm_nonneg _))
  obtain ⟨q, hq₀, hq⟩ := bounded_lipschitz_ode hF hM (newtonCut N z) hT
  have hZero (t : ℝ) (ht : t ∈ Ioo (-T) T) :
      HasDerivAt (fun s => newtonCut N (q s) - q s) 0 t := by
    have hq' := hq t ht
    have hc := (newtonCut N).hasFDerivAt.comp_hasDerivAt t hq'
    exact (hc.sub hq').congr_deriv (sub_eq_zero.mpr (bandGenerator_cut N (P (q t) + g (P (q t)))))
  refine ⟨q, hq₀, fun t ht => ⟨?_, (hq t ht).continuousAt, ?_⟩⟩
  · have hc := const_of_zero_deriv (convex_Ioo (-T) T) hZero ⟨neg_lt_zero.mpr hT, hT⟩ ht
    change newtonCut N (q t) - q t = newtonCut N (q 0) - q 0 at hc
    rw [hq₀, newtonCut_idem, sub_self] at hc
    exact sub_eq_zero.mp hc
  · intro htBall
    have hd := freeSpace.subtypeL.hasFDerivAt.comp_hasDerivAt t (hq t ht)
    have hp : P (q t) = q t + v := radialProject_eq hr htBall
    change HasDerivAt (fun s => (q s : Phase)) (cutJ N ((P (q t) + g (P (q t)) : E) : Phase)) t at hd
    rw [hp, ← newton_gradient_eq (high_band_total_derivative hf (q t + v))] at hd
    exact hd

/-- The low-band path has smooth energy at every date and solves the
physical coordinate equation on the signed interval wherever the full
amplitude is in the strong phase ball. -/
theorem high_band_curve {f : E → ℝ} {r D : ℝ}
    (hf : NewtonKernelPair f) (hSmooth : ContDiff ℝ ∞ (newtonGradient f))
    (hGradBound : ∀ x, ‖x‖ ≤ r → ‖newtonGradient f x‖ ≤ D ∧
      ‖fderiv ℝ (newtonGradient f) x‖ ≤ D) (hr : 0 < r) (N : ℕ)
    {z v : Amp} (hz : X 2 z) (hv : X 2 v) {T : ℝ} (hT : 0 < T) :
    ∃ u : ℝ → Amp, u 0 = energyCutoff N z ∧
      (∀ s, SmoothEnergy (u s) ∧ energyCutoff N (u s) = u s) ∧
      ∀ t ∈ Ioo (-T) T, (∀ m, ContinuousAt (fun s => coordinates m (u s)) t) ∧
        (‖newtonPoint (u t + v)‖ ≤ r → HasDerivAt (fun s => coordinates 2 (u s))
          (cutJ N (newtonGradient (fun x => strongFree x + f x) (newtonPoint (u t + v)) : Phase)) t) := by
  obtain ⟨q, hq₀, hq⟩ :=
    high_clipped_equation hf hSmooth hGradBound hr N (newtonPoint z) (newtonPoint v) hT
  have hRealize (s : ℝ) := freeSpace_realize (q s).property
  choose a ha hqa using hRealize
  let u (s : ℝ) := energyCutoff N (if s = 0 then z else a s)
  have hu (s : ℝ) : SmoothEnergy (u s) := by
    refine energyCutoff_smooth ?_ N
    split
    · exact hz
    · exact ha s
  have hCut (s : ℝ) : energyCutoff N (u s) = u s := energyCutoff_idem N _
  have hInitial : u 0 = energyCutoff N z := by simp only [u,ite_true]
  have hPoint (s : ℝ) (hs : s ∈ Ioo (-T) T) : newtonPoint (u s) = q s := by
    by_cases h : s = 0
    · subst s
      rw [hInitial,hq₀,newton_point_eq hz,newtonCut_apply,newton_point_eq (energyCutoff_smooth hz N 2)]
    have hA : trialStrongPoint (ha s) = q s := Subtype.ext (hqa s)
    have hEq : u s = energyCutoff N (a s) := by simp only [u,ite_eq_right h]
    rw [hEq,newton_point_eq (energyCutoff_smooth (ha s) N 2), ← newtonCut_apply N (ha s), hA]
    exact (hq s hs).1
  have hCoord (s : ℝ) (hs : s ∈ Ioo (-T) T) : coordinates 2 (u s) = (q s : Phase) :=
    (congrArg Subtype.val ((newton_point_eq (hu s 2)).symm.trans (hPoint s hs)))
  refine ⟨u, hInitial, fun s => ⟨hu s, hCut s⟩, ?_⟩
  intro t ht
  have hNear : (fun s => coordinates 2 (u s)) =ᶠ[𝓝 t] (fun s => (q s : Phase)) :=
    Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs => hCoord s hs
  have hStrong : ContinuousAt (fun s => coordinates 2 (u s)) t :=
    (continuous_subtype_val.continuousAt.comp (hq t ht).2.1).congr_of_eventuallyEq hNear
  refine ⟨fun m => ?_, ?_⟩
  · have hc := (cutWeightCoordinates N m).continuous.continuousAt.comp hStrong
    exact hc.congr_of_eventuallyEq (Eventually.of_forall fun s =>
      (cutWeightCoordinates_supported N m (hu s 2) (EventuallyEq.of_eq (hCut s))).symm)
  · have hFull : newtonPoint (u t + v) = q t + newtonPoint v := by
      rw [← hPoint t ht, newton_point_eq (x_add (hu t 2) hv),
        newton_point_eq (hu t 2), newton_point_eq hv]
      exact Subtype.ext (coordinates_add (hu t 2) hv)
    intro hBall
    rw [hFull] at hBall ⊢
    exact ((hq t ht).2.2 hBall).congr_of_eventuallyEq hNear

/-- For a finite band energy, one smooth trajectory and physical gradient
solve every signed subinterval on which the strong norm stays in range. -/
theorem high_band_solution {f : E → ℝ} {r D τ : ℝ}
    (hf : NewtonKernelPair f) (hSmooth : ContDiff ℝ ∞ (newtonGradient f))
    (hInvariant : ∀ b x, f (newtonTranslate b x) = f x)
    (hGradBound : ∀ x, ‖x‖ ≤ r → ‖newtonGradient f x‖ ≤ D ∧
      ‖fderiv ℝ (newtonGradient f) x‖ ≤ D)
    (hr : 0 < r) (hτ : 0 ≤ τ) (N : ℕ) {Φ : ℝ → E → ℝ}
    (split : ∀ z, strongFree z + f z = Φ (strongFree z) (newtonCut N z))
    (hΦ : ∀ x, Differentiable ℝ (fun e => Φ e x))
    (hc : Continuous (fun z : E => deriv (fun e => Φ e (newtonCut N z)) (strongFree z)))
    {z : Amp} (hz : SmoothEnergy z) :
    ∃ (y : ℝ → Amp) (grad : Amp → Amp), y 0 = z ∧
      (∀ t, SmoothEnergy (y t)) ∧
      (∀ m, ContinuousOn (fun s => xNorm m (y s)) (Icc (-τ) τ)) ∧
      (∀ t, SmoothEnergy (grad (y t)) ∧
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
  obtain ⟨u, hu₀, hu, huC⟩ := high_band_curve hf hSmooth hGradBound hr N (hz 2) (hv 2) hτ'
  obtain ⟨θ, hθ₀, hθ⟩ := newton_band_clock N hc hτ' (fun s => (hu s).1 2) (hv 2)
    (fun t ht => (huC t ht).1 2)
  let y (t : ℝ) := u t + freeFlight (θ t) v
  have hy (t : ℝ) : SmoothEnergy (y t) := fun m => x_add ((hu t).1 m) (freeFlight_X (θ t) (hv m))
  have hy₀ : y 0 = z := by
    dsimp only [y,v]
    rw [hu₀,hθ₀,freeFlight_zero,add_sub_cancel]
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
    obtain ⟨g, hg, hg'⟩ := newton_gradient_smooth_rep hf hSmooth hInvariant hx
    refine ⟨x + g, fun m => x_add (hx m) (hg m), ?_⟩
    rw [newton_point_add (hx 2) (hg 2), newton_point_eq (hg 2), hg', newton_point_eq (hx 2)]
  let grad (x : Amp) := if hx : SmoothEnergy x then (hRep x hx).choose else 0
  have hGrad (x : Amp) (hx : SmoothEnergy x) : SmoothEnergy (grad x) ∧
      newtonPoint (grad x) = newtonPoint x + newtonGradient f (newtonPoint x) := by
    dsimp only [grad]
    rw [dite_eq_left hx]
    exact (hRep x hx).choose_spec
  have hPair : NewtonKernelPair (fun x => strongFree x + f x) :=
    NewtonKernelPair.of_exists fun x => ⟨_, high_band_total_derivative hf x⟩
  refine ⟨y, grad, hy₀, hy, hyNorm, fun t => hGrad (y t) (hy t), ?_⟩
  intro T _ hTτ hBound
  refine ⟨EventuallyEq.of_eq hy₀, fun t ht => ⟨⟨hy t 2, (hBound t (abs_le.mpr ht)).trans_lt (by linarith)⟩, hy t, ?_⟩⟩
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
    (hGrad (y t) (hy t)).2.trans (newton_gradient_eq (high_band_total_derivative hf (newtonPoint (y t)))).symm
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

end QG.Scalar.Fields
