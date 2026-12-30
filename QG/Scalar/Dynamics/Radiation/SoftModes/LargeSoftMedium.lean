import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftGuardJoin
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftGuardFlight
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftScaledPower
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftScale

/-! Signed radial flight on a low incident column relative to the
moving energy centre. All cuts are taken on a single column. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Witness Boson Recognition Canonical Scattering Fields QG.Spectral
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

private theorem soft_compare_isometries {H : Hilbert} (U V : Unitary H H) (z u : H.E) :
    ‖U z - V z‖ ≤ ‖U u - V u‖ + 2*‖z-u‖ := by
  have ht := dist_triangle4 (U z) (U u) (V u) (V z)
  rw [U.isometry.dist_eq, V.isometry.dist_eq, dist_comm u z] at ht
  simp only [dist_eq_norm] at ht
  exact ht.trans_eq (by ring)

/-- The large-displacement case of the medium-scale clock comparison.
The radius d is measured before physical dilation. The signed times are
arbitrary, with the displayed linear price, and the threshold δ is fixed
before the order, loss, label and incident column. -/
theorem soft_radial_medium (R : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hLower : ∀ m : ℕ, AppliedLowerGain R S (1/2) 0 m)
    (hUpper : RareReturnUpperInsertionGain R S) :
    ∃ δ > (0 : ℝ), ∀ {η : ℝ}, 0 < η → ∀ (A : ℕ → ℝ → ℝ),
      (∀ m, subpower atTop id (A m) 0) → ∀ j : ℕ, ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {a : Amp}, Amplitude a →
      let g := L • a
      let d := 1 + (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re
      L^η < d → d ≤ L^(3:ℝ) →
      responseCoherentSquareCenter a ≤
        (δ/(1+(R.d.windows.stage (L^5) : ℝ)))/c.length^2/2 →
      (∀ m : ℕ, Amplitude (weightAmp (softConcentrationWeight c m) a) ∧
        normAmp (weightAmp (softConcentrationWeight c m) a) ≤ A m L) →
      (∀ m : ℕ, Amplitude (weightAmp (softConcentrationWeight c m) g) ∧
        normAmp (weightAmp (softConcentrationWeight c m) g) ≤ Real.sqrt d * A m L) →
      ∀ {v : x.H.E}, boundedEnergy x (min (d*L^(-η)) (L^(91/100 : ℝ))) v →
      let z := S.scaling L (S.displacement g v)
      ∀ T : ℝ, ‖x.F.free (L*T) (f.radial z) - f.radial (x.F.free (L*T) z)‖ ≤
        K * (1 + |T|/c.hbar) * L^(-(j : ℝ)) * ‖v‖ := by
  obtain ⟨δ,hδ,hMain⟩ := softGuard_radial_flight R S hF hLower hUpper
  refine ⟨δ,hδ,?_⟩
  intro η hη A hA j
  obtain ⟨K,hK,hFlight⟩ := hMain (show 0 < η/4 by positivity) j
  refine ⟨K+6,by positivity,?_⟩
  filter_upwards [hFlight, softLeg_scaledExclusion S hF hη A hA j,
    softGuard_stageProjection S hF R.d.windows hδ A hA j, soft_scaled_high_tail S hF A hA j,
    eventually_ge_atTop (1 : ℝ)] with L hFlight hLeg hSquare hTail hL
  intro a ha g d hd hTop hCenter hw hw' v hv z T
  have hg : Amplitude g := line_valid ha _
  have hv' : boundedEnergy x (L^(91/100:ℝ)) v := boundedEnergy_mono (min_le_right ..) hv
  obtain ⟨h,hh,_,w,hwDist,hwNorm,_,hwFloor,hwSoft⟩ := hLeg hg hd hTop hw' hv
  have hScale : x.F.scaling L = S.scaling L := by rw [hF]; rfl
  rw [hScale] at hwDist
  have hErr := hTail hg hTop hw' hv'
  rw [hScale] at hErr
  let B := δ/(1+(R.d.windows.stage (L^5):ℝ))
  let Q := (responseSquareObservable.spectral S).P (Iio (B/c.length^2))
  let u := x.F.energy.P (Iic (c.mass*L^3)) (Q w)
  obtain ⟨_,hCap,hFloor,_,hSq,hSoft,hU,hDist⟩ :=
    hSquare ha hCenter hw hv' hwDist hwNorm hwFloor hwSoft
  have hTime : 0 ≤ |T|/c.hbar := div_nonneg (abs_nonneg _) c.quantum.le
  have hLp : 0 ≤ L^(-(j:ℝ)) := Real.rpow_nonneg (zero_le_one.trans hL) _
  have hNear : ‖z-u‖ ≤ 3*(L^(-(j:ℝ))*‖v‖) :=
    hDist.trans ((add_le_add le_rfl hErr).trans_eq (by ring))
  let U := lowerClock_freeUnitary x (L*T)
  refine (soft_compare_isometries (f.radial.trans U) (U.trans f.radial) z u).trans ?_
  calc
    _ ≤ K * (|T|/c.hbar) * L^(-(j:ℝ)) * ‖v‖ + 2*(3*(L^(-(j:ℝ))*‖v‖)) := by
      have hu := hFlight hh hSoft hFloor hCap hSq T
      exact add_le_add (hu.trans (mul_le_mul_of_nonneg_left hU (by positivity)))
        (mul_le_mul_of_nonneg_left hNear (by norm_num))
    _ = (K * (|T|/c.hbar) + 6) * L^(-(j:ℝ))*‖v‖ := by ring
    _ ≤ _ := by
      have hPrice : K * (|T|/c.hbar) + 6 ≤ (K+6)*(1+|T|/c.hbar) := by nlinarith
      gcongr

end QG.Scalar.Dynamics.Radiation
