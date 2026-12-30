import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitConsistencyActivation
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitConsistencyReading
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseLimit

/-! On moving strong inputs the exterior is eventually one whenever
the mass gate is active. A common edge tolerance then controls the
difference of the true and plateau readings on both ends of a chord. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm weakNorm_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- A shrinking tolerance for the two copies, together with the
first-order gap estimate, suffices even at a mass gate boundary. -/
theorem orbit_consistency_scalar (hb : Tendsto b atTop atTop)
    {i : ℕ → ℕ} (hi : ∀ n, m ≤ i n) (hit : Tendsto i atTop atTop)
    {L : ℕ → ℝ} (hl : ∀ n, 0 < L n) (hlo : ∀ n, 1 ≤ L n / scale (i n))
    {s : ℝ} (hs : 0 < s) (hRatio : Tendsto (fun n => L n / scale (i n)) atTop (𝓝 s))
    {u : ℕ → E} {y : Amp} (hy : X 2 y) (hp : 0 < normAmp y)
    (hSmall : xNorm 2 y < Real.sqrt (c.mass*a)/(4*(1+c.length^2)))
    (hu : Tendsto u atTop (𝓝 (newtonPoint y)))
    (hUpper : s * normAmp y ^ 2 ≤ 7/4 * (c.mass*a))
    {t : ℝ} (hBall : ‖newtonPhaseDilation hs (newtonPoint y)‖ < t)
    {f : ℕ → E → ℝ} (hf : ∀ n, OrbitRowReading d P (hl n) (hi n) (f n))
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (ht : Tendsto h atTop (𝓝 0)) :
    let j (n : ℕ) := (⟨d.windows.stage (scale (i n)),(P.onset _ (hi n)).choose⟩ :
      {j : ℕ // P.first ≤ j})
    let D n := newtonPhaseDilation (zero_lt_one.trans_le (hlo n))
    (∀ n, OrbitCopyBound d P (j n) t (h n ^ 2)) →
    Tendsto (fun n => orbitPlateauGap d P (j n) (D n (u n)) / h n) atTop (𝓝 0) →
    Tendsto (fun n => (f n (u n) - newtonPhysicalRow d P (hl n) (i n) (u n)) / h n)
      atTop (𝓝 0) := by
  intro j D hCopy hGap
  let gap n := orbitPlateauGap d P (j n) (D n (u n))
  let δ n := f n (u n) - newtonPhysicalRow d P (hl n) (i n) (u n)
  have hBound : ∀ᶠ n in atTop, |δ n| ≤ (2/a)^2 * (2*h n^2 + |gap n|) := by
    by_contra bad
    obtain ⟨φ,hφ,hBad⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
    have hMass (n : ℕ) : movingOrderedWaitTaylorMassProfile c a
        (L (φ n) / scale (i (φ n)) * strongFree (u (φ n))) ≠ 0 := by
      intro h
      obtain ⟨h₁,h₂⟩ := OrbitRowReading.zero (hi := hi (φ n)) (hL := hl (φ n)) (hf (φ n)) h
      apply hBad n
      dsimp only [δ]
      rw [h₁,h₂,sub_zero,abs_zero]
      positivity
    have hTop := hφ.tendsto_atTop
    obtain ⟨z,hz,hPoint,hAct⟩ := orbit_consistency_activation d A.profiles A.a_pos hb
      (hit.comp hTop) (L := L ∘ φ) (fun n => hl (φ n)) hs (hRatio.comp hTop)
      hy hp hSmall (hu.comp hTop) hMass hUpper
    have hD := newton_phase_limit (fun n => zero_lt_one.trans_le (hlo n)) hs hRatio hu
    obtain ⟨n,⟨hAct,hCentres⟩,hn⟩ :=
      (hAct.and (hTop.eventually (hD.norm.eventually_le_const hBall))).exists
    apply hBad n
    have hAt := OrbitRowReading.error (hi := hi (φ n)) (hL := hl (φ n)) (hf (φ n))
      (hlo (φ n)) (hz n) hAct hCentres (hCopy (φ n))
    rw [hPoint n] at hAt
    exact hAt hn
  have hCost : Tendsto (fun n => (2/a)^2 * (2*h n + |gap n / h n|)) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero,abs_zero,add_zero] using
      (((ht.const_mul 2).add hGap.abs).const_mul ((2/a)^2))
  refine squeeze_zero_norm' ?_ hCost
  filter_upwards [hBound] with n hn
  change ‖δ n / h n‖ ≤ _
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (hh n)]
  refine (div_le_div_of_nonneg_right hn (hh n).le).trans_eq ?_
  rw [abs_div,abs_of_pos (hh n)]
  field_simp [(hh n).ne']

end QG.Scalar.Dynamics.Einstein
