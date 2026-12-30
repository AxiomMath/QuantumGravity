import QG.Scalar.Geometry.Flow.ReadingSecond
import QG.Scalar.Geometry.Flow.HessianRate

/-! The order-zero size of a mixed variational forcing and its signed
propagation to a fixed annular reading. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology ContDiff

namespace QG.Scalar.Geometry.Dirichlet.PhaseGradient
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 850000

variable {c : Constants} {B : StationaryEnergy c}

/-- The derivative of the weighted gradient Hessian, followed by the
Hamiltonian multiplier and the two changes of weight for order zero. -/
def orderZeroForcing (G : PhaseGradient B) (p : Phase) :
    Phase →L[ℝ] Phase →L[ℝ] Phase :=
  (ContinuousLinearMap.compL ℝ Phase Phase Phase (scaleHamiltonian ∘L scaleBase ∘L scaleBase)) ∘L
    fderiv ℝ (fderiv ℝ (G.gradScale 1)) p

private theorem velocity_coordinates_zero (G : PhaseGradient B) {x w : Amp}
    (hx : inBall G.radius x) (hxs : SmoothEnergy x) (hws : SmoothEnergy w) :
    coordinates 0 (vectorField (G.linearization x w)) =
      (scaleHamiltonian ∘L scaleBase ∘L scaleBase)
        (fderiv ℝ (G.gradScale 1) (coordinates 3 x) (coordinates 3 w)) := by
  have H := G.linearization_smoothEnergy hx hxs hws
  rw [coordinates_vectorField (H 1)]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← G.linearization_coordinates_succ 1 hx hxs hws, ← coordinates_lower (H 3),
    ← coordinates_lower (H 2)]

/-- A genuine zero-order derivative of the linearized velocity is the
bounded bilinear forcing at the order-three coordinates. -/
theorem forcing_coordinates_zero (G : PhaseGradient B) {z : ℝ → Amp} {a w b : Amp}
    (hw : SmoothEnergy w)
    (hz : ∀ᶠ h in 𝓝 (0 : ℝ), inBall G.radius (z h) ∧ SmoothEnergy (z h))
    (ha : HasDerivAt (coordinates 3 ∘ z) (coordinates 3 a) 0)
    (hb : HasDerivAt (fun h => coordinates 0 (vectorField (G.linearization (z h) w)))
      (coordinates 0 b) 0) :
    coordinates 0 b =
      G.orderZeroForcing (coordinates 3 (z 0)) (coordinates 3 a) (coordinates 3 w) := by
  let D : Phase → Phase →L[ℝ] Phase := fderiv ℝ (G.gradScale 1)
  let L : Phase →L[ℝ] Phase := scaleHamiltonian ∘L scaleBase ∘L scaleBase
  let M : (Phase →L[ℝ] Phase) →L[ℝ] Phase :=
    L ∘L ContinuousLinearMap.apply ℝ Phase (coordinates 3 w)
  have hz₀ := hz.self_of_nhds
  have hmap : scaleDrop 1 (coordinates 3 (z 0)) ∈ Metric.ball (0 : Phase) G.radius := by
    rw [scaleDrop_coordinates 1 hz₀.2]
    exact G.coordinates_mem hz₀.1
  have hD : HasFDerivAt D (fderiv ℝ D (coordinates 3 (z 0))) (coordinates 3 (z 0)) :=
    (G.gradScale_analyticAt 1 hmap).fderiv.differentiableAt.hasFDerivAt
  have hDz := hD.comp_hasDerivAt 0 ha
  have hM := M.hasFDerivAt.comp_hasDerivAt 0 hDz
  apply hb.unique (hM.congr_of_eventuallyEq ?_)
  filter_upwards [hz] with h hh
  exact G.velocity_coordinates_zero hh.1 hh.2 hw

/-- Compact base trajectories in the order-three analytic domain have
one operator-norm bound for the bilinear forcing. -/
theorem orderZeroForcing_bounded (G : PhaseGradient B) {P : Type} [TopologicalSpace P]
    {S : Set P} {y : P → Amp} (hS : IsCompact S)
    (hy : ∀ s ∈ S, inBall G.radius (y s) ∧ SmoothEnergy (y s))
    (hc : ContinuousOn (coordinates 3 ∘ y) S) :
    ∃ C ≥ 0, ∀ s ∈ S, ‖G.orderZeroForcing (coordinates 3 (y s))‖ ≤ C := by
  let U : Set Phase := scaleDrop 1 ⁻¹' Metric.ball 0 G.radius
  let Y : P → Phase := coordinates 3 ∘ y
  let A : (Phase →L[ℝ] Phase) →L[ℝ] (Phase →L[ℝ] Phase) :=
    ContinuousLinearMap.compL ℝ Phase Phase Phase (scaleHamiltonian ∘L scaleBase ∘L scaleBase)
  let B : (Phase →L[ℝ] Phase →L[ℝ] Phase) →L[ℝ] (Phase →L[ℝ] Phase →L[ℝ] Phase) :=
    ContinuousLinearMap.compL ℝ Phase _ _ A
  have ha : AnalyticOnNhd ℝ (fderiv ℝ (fderiv ℝ (G.gradScale 1))) U :=
    fun _ hp => (G.gradScale_analyticAt 1 hp).fderiv.fderiv
  have hD : ContinuousOn (fderiv ℝ (fderiv ℝ (G.gradScale 1))) U := ha.continuousOn
  have hF : ContinuousOn G.orderZeroForcing U := B.continuous.comp_continuousOn hD
  have hm : MapsTo Y S U := by
    intro s hs
    have hd : scaleDrop 1 (Y s) = coordinates 2 (y s) := scaleDrop_coordinates 1 (hy s hs).2
    have hball : scaleDrop 1 (Y s) ∈ Metric.ball (0 : Phase) G.radius := by
      rw [hd]
      exact G.coordinates_mem (hy s hs).1
    exact hball
  have HH : ContinuousOn (G.orderZeroForcing ∘ Y) S := hF.comp hc hm
  have hN : Continuous (fun l : Phase →L[ℝ] Phase →L[ℝ] Phase => ‖l‖) := @continuous_norm (Phase →L[ℝ] Phase →L[ℝ] Phase) inferInstance
  obtain ⟨C, hC⟩ := hS.bddAbove_image (hN.comp_continuousOn HH)
  exact ⟨max C 0, le_max_right .., fun s hs => (hC ⟨s, hs, rfl⟩).trans (le_max_left ..)⟩

theorem orderZeroForcing_apply_bound (G : PhaseGradient B) {p : Phase} {a w : Amp}
    (ha : X 3 a) (hw : X 3 w) :
    ‖G.orderZeroForcing p (coordinates 3 a) (coordinates 3 w)‖ ≤
      ‖G.orderZeroForcing p‖ * xNorm 3 a * xNorm 3 w := by
  let h := G.orderZeroForcing p
  calc
    ‖h (coordinates 3 a) (coordinates 3 w)‖ ≤ ‖h (coordinates 3 a)‖ * ‖coordinates 3 w‖ :=
      (h (coordinates 3 a)).le_opNorm _
    _ ≤ (‖h‖ * ‖coordinates 3 a‖) * ‖coordinates 3 w‖ :=
      mul_le_mul_of_nonneg_right (h.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖h‖ * xNorm 3 a * xNorm 3 w :=
      mul_le_mul (mul_le_mul_of_nonneg_left (coordinates_norm_le_xNorm ha) h.opNorm_nonneg)
        (coordinates_norm_le_xNorm hw) (norm_nonneg _)
        (mul_nonneg h.opNorm_nonneg (xNorm_nonneg _ _))

end QG.Scalar.Geometry.Dirichlet.PhaseGradient

namespace QG.Scalar.Geometry.EinsteinFlow
open ScalarModel ScalarModel.BH Boson Canonical Canonical.BH.RegularFlow Dirichlet

variable {c : Constants} {F : EinsteinFlow c}

/-- A pointwise bound on the source propagates to the signed Duhamel output
and hence to the annular reading. The growth bound is needed only at order
zero on the restarted homogeneous tangent. -/
theorem annular_duhamel_bound {K R t : ℝ} {x u q : Amp} {b : ℝ → Amp}
    (hK : 0 ≤ K) (hq : Annular q) (hu : SmoothEnergy u)
    (hB : ∀ s ∈ uIcc 0 t, SmoothEnergy (b s) ∧ ‖coordinates 0 (b s)‖ ≤ R)
    (hprop : ∀ s ∈ uIcc 0 t, SmoothEnergy (F.tangent (F.flow x s) (b s) (t-s)) ∧
      normAmp (F.tangent (F.flow x s) (b s) (t-s)) ≤ K * normAmp (b s))
    (he : coordinates 0 u =
      ∫ s in (0:ℝ)..t, coordinates 0 (F.tangent (F.flow x s) (b s) (t-s))) :
    |ell c q u| ≤ ‖annularPhase c q‖ * (K * Real.sqrt (Fintype.card Component) * R) * |t| := by
  rw [← annularPhase_coordinates c hq (hu 0), ← Real.norm_eq_abs]
  refine ((annularPhase c q).le_opNorm _).trans ?_
  rw [he, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := t) (C := K * Real.sqrt (Fintype.card Component) * R)
      (f := fun s => coordinates 0 (F.tangent (F.flow x s) (b s) (t-s)))
  rw [sub_zero] at hb
  apply hb
  intro s hs
  have hs' : s ∈ uIcc 0 t := uIoc_subset_uIcc hs
  have hb' := (hB s hs').2
  have hsB := hprop s hs'
  calc
    _ ≤ xNorm 0 (F.tangent (F.flow x s) (b s) (t-s)) :=
      coordinates_norm_le_xNorm (hsB.1 0)
    _ ≤ K * normAmp (b s) := by
      rw [xNorm_zero_eq_normAmp]
      exact hsB.2
    _ ≤ K * (Real.sqrt (Fintype.card Component) * R) := by
      apply mul_le_mul_of_nonneg_left _ hK
      rw [← xNorm_zero_eq_normAmp]
      exact (xNorm_le_coordinates ((hB s hs').1 0)).trans
        (mul_le_mul_of_nonneg_left hb' (Real.sqrt_nonneg _))
    _ = _ := (mul_assoc ..).symm

end QG.Scalar.Geometry.EinsteinFlow
