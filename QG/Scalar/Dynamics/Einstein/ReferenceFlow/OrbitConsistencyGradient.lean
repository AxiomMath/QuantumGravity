import QG.Scalar.Laboratory.Newton.Flow.NewtonRowJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonVelocityAccuracy
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitConsistencyJet
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitConsistencyWeak
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitConsistencyWords

/-! Weak gradient convergence from scalar consistency on bounded tests. -/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_norm_le_xNorm lower_X)
open private weakNorm weakNorm_nonneg weakPair_self
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- Pointwise weak Hessian control and an order-six representative of the
gradient on the smooth phase ball. -/
structure OrbitRowRegular (r D : ℝ) (f : E → ℝ) : Prop where
  pair : NewtonKernelPair f
  smooth : ContDiff ℝ ∞ (newtonGradient f)
  gradient : ∀ {y : Amp}, SmoothEnergy y → xNorm 6 y ≤ r →
    ∃ g : Amp, SmoothEnergy g ∧ newtonPoint g = newtonGradient f (newtonPoint y) ∧
      xNorm 6 g ≤ D
  hessian : ∀ {y : Amp}, SmoothEnergy y → xNorm 6 y ≤ r → ∀ w,
    weakNorm (fderiv ℝ (newtonGradient f) (newtonPoint y) w) ≤ D * weakNorm w

/-- Scalar consistency on bounded moving directions implies weak convergence
of the gradient difference by testing against a smooth representative of it. -/
theorem orbit_consistency_gradient {f g : ℕ → E → ℝ} {u : ℕ → Amp} {t : ℕ → ℝ}
    {r D R C B : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hf : ∀ n, OrbitRowRegular r D (f n))
    (hg : ∀ n, NewtonKernelPair (g n) ∧ (∀ v z, g n (newtonTranslate v z) = g n z) ∧
      ∀ z, ‖z‖ ≤ R → NewtonKernelJets 6 z (g n) C C C)
    (hu : ∀ n, SmoothEnergy (u n) ∧ xNorm 6 (u n) ≤ r/2 ∧ xNorm 8 (u n) ≤ B)
    (ht : ∀ n, 0 < t n) (ht₀ : Tendsto t atTop (𝓝 0)) :
    let x n := newtonPoint (u n)
    (∀ {v : ℕ → E} {K : ℝ}, (∀ n, ‖v n‖ ≤ K) →
      Tendsto (fun n => (f n (x n + t n • v n) - g n (x n + t n • v n)) / t n) atTop (𝓝 0)) →
    Tendsto (fun n => weakNorm (newtonGradient (f n) (x n) - newtonGradient (g n) (x n)))
      atTop (𝓝 0) := by
  intro x hValue
  have hPointNorm {y : Amp} (hy : SmoothEnergy y) : ‖newtonPoint y‖ ≤ xNorm 6 y := by
    rw [newton_point_eq (hy 2)]
    exact (coordinates_norm_le_xNorm (hy 2)).trans (lower_X (by decide : 2 ≤ 6) (hy 6)).2
  have hHalf : r/2 ≤ r := by linarith only [hr]
  have hx (n : ℕ) : ‖x n‖ ≤ r/2 := (hPointNorm (hu n).1).trans (hu n).2.1
  obtain ⟨M, _, hWords⟩ := orbit_consistency_words hB hC
  have hDir (n : ℕ) : ∃ v : Amp, (SmoothEnergy v ∧ xNorm 6 v ≤ D + M) ∧
      newtonPoint v = newtonGradient (f n) (x n) - newtonGradient (g n) (x n) := by
    obtain ⟨a, ha, haRep, haBound⟩ := (hf n).gradient (hu n).1 ((hu n).2.1.trans hHalf)
    have hJet := (hg n).2.2 (x n) ((hx n).trans (hHalf.trans hrR))
    obtain ⟨b, hb, hbRep, hbBound⟩ := hWords (hg n).1 (hg n).2.1 (hu n).1 (hu n).2.2 hJet
    refine ⟨a - b, ⟨fun m => x_sub (ha m) (hb m), ?_⟩, ?_⟩
    · exact (xNorm_sub_le_add (ha 6) (hb 6)).trans (add_le_add haBound hbBound)
    · rw [newton_point_sub (ha 2) (hb 2), haRep, hbRep]
  choose v hv hRep using hDir
  let w (n : ℕ) := newtonPoint (v n)
  have hw (n : ℕ) : ‖w n‖ ≤ D + M := (hPointNorm (hv n).1).trans (hv n).2
  have hAtBase : Tendsto (fun n => (f n (x n) - g n (x n)) / t n) atTop (𝓝 0) := by
    simpa only [smul_zero, add_zero] using
      hValue (v := fun _ => (0 : E)) (K := 0) (fun _ => by simp only [norm_zero, le_rfl])
  have hFirst := orbit_consistency_weak hr hD (fun n => (hf n).pair) (fun n => (hf n).smooth)
    (fun n => (hf n).hessian) (u := u) (v := v) (fun n => ⟨(hu n).1, (hu n).2.1⟩) hv ht ht₀
  have hSecond := orbit_consistency_jet (f := g) hr
    (fun n z hz => ((hg n).2.2 z (hz.trans hrR)).lower (by decide : 1 ≤ 6)) hx hw ht ht₀
  have hResidual := ((hValue hw).sub hAtBase).sub (hFirst.sub hSecond)
  simp only [sub_zero] at hResidual
  have hPair : Tendsto (fun n => trialWeakPhasePair (w n) (w n)) atTop (𝓝 0) := by
    refine hResidual.congr (fun n => ?_)
    have hLinear := DFunLike.congr_fun
      (map_sub trialWeakPhasePair (newtonGradient (f n) (x n)) (newtonGradient (g n) (x n))) (w n)
    change trialWeakPhasePair (newtonGradient (f n) (x n) - newtonGradient (g n) (x n)) (w n) =
      trialWeakPhasePair (newtonGradient (f n) (x n)) (w n) -
        trialWeakPhasePair (newtonGradient (g n) (x n)) (w n) at hLinear
    change (f n (x n + t n • w n) - g n (x n + t n • w n)) / t n -
      (f n (x n) - g n (x n)) / t n -
      (((f n (x n + t n • w n) - f n (x n)) / t n -
        trialWeakPhasePair (newtonGradient (f n) (x n)) (w n)) -
      ((g n (x n + t n • w n) - g n (x n)) / t n -
        trialWeakPhasePair (newtonGradient (g n) (x n)) (w n))) = trialWeakPhasePair (w n) (w n)
    calc
      _ = trialWeakPhasePair (newtonGradient (f n) (x n)) (w n) -
          trialWeakPhasePair (newtonGradient (g n) (x n)) (w n) := by
        simp only [div_eq_mul_inv]
        ring
      _ = _ := hLinear.symm.trans
        (congrArg (fun z => trialWeakPhasePair z (w n)) (hRep n).symm)
  have hSq : Tendsto (fun n => weakNorm (w n) ^ 2) atTop (𝓝 0) := by
    simpa only [weakPair_self, zero_div, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      using hPair.div_const 2
  have hNorm : Tendsto (fun n => weakNorm (w n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Real.sqrt_sq (weakNorm_nonneg _)] using hSq.sqrt
  exact hNorm.congr (fun n => congrArg weakNorm (hRep n))

end QG.Scalar.Dynamics.Einstein
