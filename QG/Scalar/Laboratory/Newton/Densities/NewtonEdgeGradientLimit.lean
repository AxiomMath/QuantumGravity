import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeAdjoint
import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeGradient
import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeWaveGradient
import QG.Scalar.Laboratory.Newton.Flow.NewtonGradient

/-! The complete lower-edge first variation on moving strong inputs. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Fields Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open Geometry.Dirichlet
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private localizeGradient from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterGradient
open private edge_parameters from QG.Scalar.Fields.Newton.Angular.NewtonEdgeLimit

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Physical gradient of the unlocalized mass, including the variation
of both free factors. -/
def newtonMassLimitGradient (c : Constants) (x : ↥freeSpace) : ↥freeSpace :=
  (2 * strongFree x * trialEinsteinPhysicalRemainder c x) • x +
    strongFree x ^ 2 • (trialEinsteinPhysicalGradient c).gradient x

/-- The first variation of the actual mass converges in physical L².
The degree, bias, frequencies, window and input all move together. -/
theorem newton_edge_gradient_limit (c : Constants) :
    ∃ r > (0 : ℝ), ∀ (F : Profiles) (a : ℝ) {q : ℝ} (hq : 1 ≤ q)
      (j : ℕ → ℕ) (hj : ∀ n, 3 ≤ j n) (A : ℕ → ℝ) (hA : ∀ n, 1 ≤ A n),
      Tendsto j atTop atTop → Tendsto A atTop atTop →
      ∀ {u : ℕ → ↥freeSpace} {x : ↥freeSpace}, ‖x‖ < r → Tendsto u atTop (𝓝 x) →
      let L n := newtonEdgeOperators c F (j n) (hj n) hq (A n) (zero_lt_one.trans_le (hA n))
      let M n := trialEinsteinCenterMass (L n) c (j n ^ 4 - 2) (trialOrderedStageBeta a (j n))
      Tendsto (fun n => weakHilbert (newtonGradient (M n) (u n))) atTop
        (𝓝 (weakHilbert (newtonMassLimitGradient c x))) := by
  obtain ⟨r₁,h₁,wave⟩ := newton_edge_wave_gradient c
  obtain ⟨r₂,h₂,adjoint⟩ := newton_edge_local_gradient_installed c
  obtain ⟨r,C,hr,_,price⟩ := newton_edge_gradient c
  refine ⟨min (min r₁ r₂) r,lt_min (lt_min h₁ h₂) hr,?_⟩
  intro F a q hq j hj A hA hjt hAt u x hx hu L M
  let N (n : ℕ) := j n ^ 4 - 2
  let β (n : ℕ) := trialOrderedStageBeta a (j n)
  obtain ⟨hx',hxr⟩ := lt_min_iff.mp hx
  obtain ⟨hx₁,hx₂⟩ := lt_min_iff.mp hx'
  have existsPull (n : ℕ) :
      ∃ P : TrialEinsteinCenterPullback (L n), ‖u n‖ ≤ r → β n ≤ r →
        newtonGradient (M n) (u n) = trialEinsteinCenterGradient P c (N n) (β n) (u n) := by
    by_cases h : ‖u n‖ ≤ r ∧ β n ≤ r
    · obtain ⟨P,hP,_⟩ := price F _ (hj n) hq _ (zero_lt_one.trans_le (hA n)) (hA n)
        (N n) (u n) (by unfold β trialOrderedStageBeta; positivity) h.2 le_rfl h.1
      exact ⟨P,fun _ _ => newton_gradient_of_pair hP⟩
    obtain ⟨P⟩ := newton_edge_pullback c F _ (hj n) hq _ (zero_lt_one.trans_le (hA n)) (hA n)
    exact ⟨P,fun h₀ hβ => (h ⟨h₀,hβ⟩).elim⟩
  choose P hP using existsPull
  have hW := wave F a hq j hj A hA hjt hAt hx₁ hu P
  have hD := adjoint F a hq j hj A hA hjt hAt hx₂ hu P
  let U n := (P n).wavePullback
    (fun b => trialEinsteinDensity c (N n) (β n) ((L n).localize b (u n))) (u n)
  let V n := ∫ b, localizeGradient (P n) c (N n) (β n) (u n) b
  let z := (strongFree x * trialEinsteinPhysicalRemainder c x) • x
  let w := strongFree x • (trialEinsteinPhysicalRemainder c x • x +
    strongFree x • (trialEinsteinPhysicalGradient c).gradient x)
  have hU : Tendsto (fun n => weakHilbert (U n)) atTop (𝓝 (weakHilbert z)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [weakNorm,map_sub] using hW)
  have hV : Tendsto (fun n => weakHilbert (V n)) atTop (𝓝 (weakHilbert w)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [weakNorm,map_sub] using hD)
  have eq : newtonMassLimitGradient c x = z + w := by
    simp only [newtonMassLimitGradient,z,w,smul_add,smul_smul,← add_assoc,← add_smul]
    ring_nf
  rw [eq,map_add]
  refine (hU.add hV).congr' ?_
  filter_upwards [hu.norm.eventually_lt_const hxr,(edge_parameters a hjt).2.eventually_lt_const hr]
    with n hn hb
  rw [hP n hn.le hb.le, trialEinsteinCenterGradient,map_add]

end QG.Scalar.Laboratory
