import QG.Scalar.Dynamics.Einstein.Transport.OrbitDriftCompact
import QG.Scalar.Dynamics.Einstein.Transport.OrbitDriftNet
import QG.Scalar.Dynamics.Einstein.Transport.OrbitEnergyNet
import QG.Scalar.Dynamics.Einstein.Transport.OrbitKickNet
import QG.Scalar.Dynamics.Einstein.Transport.OrbitUnwind
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitStepSelect

/-! Compactness of the incoming particle energy and of the
sheared suffixes along a convergent signed restart. The order-two
limit is in energy coordinates. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open QG.Scalar.Geometry (xNorm_eq_of_ae)
open QG.Scalar.Geometry.Dirichlet (x_sub amplitude_norm_of_order)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private amplitude_dist from QG.Scalar.Dynamics.Einstein.Rotations.RotationDirections

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} (A : Shear c) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hl : ∀ n, 0 < L n) {y q : ℕ → Amp} {u : Amp} (hy : FittedCentre c L y)
    (hb : BroadEntry c L (fun _ => 1) (fun n => toAmp c (y n)))
    (hu : SmoothEnergy u) (h : Tendsto (fun n => xNorm 2 (y n - u)) atTop (𝓝 0))

include hL hy hb hu h

theorem orbit_kick_moving {v : ℕ → Amp} (hv : ∀ n, Amplitude (v n))
    (hV : TotallyBounded (range fun n => ampLp (v n))) :
    TotallyBounded (range fun n => ampLp
      ((kickTangent A (hl n) (toAmp c (y n))).direct (v n))) := by
  have hY := orbit_norm_limit (fun n => hy.smooth n 2) (hu 2) h
  exact orbit_kick_net A hl hy hv ⟨xNorm 2 u+1,hY.eventually_le_const (lt_add_one _)⟩
    (orbit_centre_net hy.smooth hb hu h) hV (orbit_kick_fixed A hL hl)

include hl in
theorem orbit_particle_net (hq : OrbitFit c L (fun n => toEnergy c (q n))
    (fun n => toEnergy c (scaleKickCentre A (L n) (toAmp c (y n))))) :
    TotallyBounded (range fun n => ampLp (toEnergy c (q n))) := by
  let b (n : ℕ) := toAmp c (y n)
  let k (n : ℕ) := toEnergy c (scaleKickCentre A (L n) (b n))
  let d (n : ℕ) := scaleKickCentre A (L n) (b n) - b n
  have hd : BroadEntry c L (fun _ => 1) d := (orbit_bounded_shear A hL hl hb).sub hb
  have hD := orbit_energy_net hd (orbit_drift_net A hl hy.smooth hb hu h
    (fun _ hf => (orbit_drift_cauchy A hL hl hf).totallyBounded_range))
  let z (n : ℕ) := ampLp (toEnergy c (d n)) + ampLp u
  have hZ : TotallyBounded (range z) := by
    apply (hD.image (f := fun a => a + ampLp u) (uniformContinuous_id.add uniformContinuous_const)).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨_,mem_range_self n,rfl⟩
  have hShear := orbit_bounded_shear A hL hl hb
  have hX (n : ℕ) : X 2 (k n) := (QG.Scalar.Laboratory.newton_energy_label c 2
    (hShear.input.valid n) (hShear.input.weighted n 3)).1
  have hK (n : ℕ) := (amplitude_norm_of_order (hX n)).1
  have hY (n : ℕ) := (amplitude_norm_of_order (hy.smooth n 2)).1
  have hQ (n : ℕ) := (amplitude_norm_of_order (hq.fitted.smooth n 2)).1
  have hU := (amplitude_norm_of_order (hu 2)).1
  have hDiff (n : ℕ) : toEnergy c (d n) =ᵐ[MeasureTheory.volume] k n - y n := by
    have he : toEnergy c (d n) = k n - toEnergy c (b n) := funext fun _ => smul_sub _ _ _
    rw [he]
    exact EventuallyEq.rfl.sub (toEnergy_toAmp c (y n))
  have hPrice (n : ℕ) : dist (ampLp (toEnergy c (q n))) (z n) ≤
      xNorm 2 (toEnergy c (q n) - k n) + xNorm 2 (y n - u) := by
    have hdE := (amplitude_norm_of_order
      (QG.Scalar.Laboratory.newton_energy_label c 2 (hd.input.valid n) (hd.input.weighted n 3)).1).1
    refine (dist_triangle _ (ampLp (k n)) _).trans (add_le_add ?_ ?_)
    · rw [amplitude_dist (hQ n) (hK n)]
      exact (amplitude_norm_of_order (x_sub (hq.fitted.smooth n 2) (hX n))).2
    · unfold z
      rw [ampLp_congr hdE (amplitude_sub (hK n) (hY n)) (hDiff n),
        ampLp_sub (hK n) (hY n),dist_eq_norm,← sub_sub,sub_sub_cancel,
        ← ampLp_sub (hY n) hU,ampLp_norm (amplitude_sub (hY n) hU)]
      exact (amplitude_norm_of_order (x_sub (hy.smooth n 2) (hu 2))).2
  apply totallyBounded_range_of_eventual_approx
  intro ε hε
  have hZero := (hq.close 2).add h
  rw [add_zero] at hZero
  exact ⟨z,hZ,(hZero.eventually_le_const hε).mono fun n hn => (hPrice n).trans hn⟩

end QG.Scalar.Dynamics.Einstein
