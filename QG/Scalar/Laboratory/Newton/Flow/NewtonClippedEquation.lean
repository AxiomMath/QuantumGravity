import QG.Scalar.Laboratory.Newton.Flow.NewtonCutPair
import QG.Scalar.Laboratory.Newton.Flow.NewtonInteraction
import QG.Scalar.Geometry.Flow.CutExtension

/-! A bounded equation on the free phase extending Newton's low-band vector field. -/

noncomputable section

open Set
open scoped NNReal Topology

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private radialProject radialProject_eq radialProject_bound radialProject_lipschitz
  bounded_lipschitz_ode from QG.Scalar.Geometry.Flow.CutExtension
open private const_of_zero_deriv from QG.Scalar.Geometry.Flow.CutFlow

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

private theorem cutJ_mem_freeSpace (N : ℕ) (p : E) : cutJ N (p : Phase) ∈ freeSpace := by
  obtain ⟨y, hy, hp⟩ := freeSpace_realize p.property
  rw [← hp, cutJ_apply N hy]
  exact (trialStrongPoint (cutJ_X N hy)).property

private def bandGenerator (N : ℕ) : E →L[ℝ] E :=
  ((cutJ N).comp freeSpace.subtypeL).codRestrict freeSpace (cutJ_mem_freeSpace N)

private theorem bandGenerator_cut (N : ℕ) (p : E) :
    newtonCut N (bandGenerator N p) = bandGenerator N p := by
  obtain ⟨y, hy, hp⟩ := freeSpace_realize p.property
  have hJ : bandGenerator N p = trialStrongPoint (cutJ_X N hy) := by
    apply Subtype.ext
    change cutJ N (p : Phase) = _
    rw [← hp, cutJ_apply N hy]
    rfl
  rw [hJ, newtonCut_apply]
  apply Subtype.ext
  exact congrArg (coordinates 2) (by rw [energyCutoff_vectorField, energyCutoff_idem])

/-- The clipped equation has a supported strong phase solution on every
prescribed finite signed interval. It agrees with the physical cutoff
equation whenever the low state plus the fixed input belongs to the ball. -/
theorem newton_clipped_equation {f : E → ℝ} {r D : ℝ}
    (h : NewtonInteraction f r D 1) (hr : 0 < r) (N : ℕ) (z v : E) {T : ℝ}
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
  let C : ℝ≥0 := ⟨D, (h.jets 0 (by simpa using hr.le)).2.gradient.nonneg⟩
  have hG : LipschitzOnWith C g (Metric.closedBall (0 : E) r) := by
    apply (convex_closedBall (0 : E) r).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · intro x hx
      have hx' : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp hx
      exact ((h.jets x hx').2.gradient.smooth.differentiable (by simp) x)
    · intro x hx
      have hx' : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp hx
      change ‖fderiv ℝ g x‖ ≤ D
      simpa only [norm_iteratedFDeriv_one] using (h.jets x hx').2.gradient.bound 1 le_rfl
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
      ((norm_add_le _ _).trans (add_le_add (hP x) (h.jets _ (hP x)).2.gradient.value)) (norm_nonneg _))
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
    rw [hp, ← newton_gradient_eq (h.gradient (q t + v))] at hd
    exact hd

end QG.Scalar.Laboratory
