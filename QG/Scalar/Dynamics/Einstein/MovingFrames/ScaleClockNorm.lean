import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftReachedEnergy

noncomputable section
open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical Scattering QG.Spectral
open QG.Scalar.Dynamics.Radiation
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds
open private softFlight_low from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight
open private softEnergy_weight_flight from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftEnergyJoin

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

/-- The input norm and graph price persist along the signed free orbit,
so the reached radial insertion gives the cubic clock estimate. -/
theorem response_reached_clock_norm (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    (hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ 1 1) :
    ∃ ε > (0 : ℝ), ∀ (M : ℕ → ℝ), (∀ m, 0 ≤ M m) →
      ∀ {ξ : ℝ}, 0 < ξ → ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {y : Amp}, SmoothEnergy y → (∀ m, xNorm m y ≤ M m) → Amplitude (toAmp c y) →
      xNorm 1 y ^ 2 * (1+(R₀.d.windows.stage (L^5) : ℝ)) ≤ ε →
      ∀ {R : ℝ}, 1 ≤ R → R ≤ L^(9/10 : ℝ) →
      ∀ {v : x.H.E} {H : ℝ}, ‖v‖ ≤ H → x.F.energy.graphBound k v (H*R^k) →
      ∀ T : ℝ, ‖softMovingClock f S L T (L • toAmp c y) v - x.F.free T v‖ ≤
        (|T|/c.hbar) * L^(-2+ξ) * R^3 * H := by
  obtain ⟨ε, hε, hEnergy⟩ :=
    softEnergy_reached_radial_band R₀ S hF hControl hLower hUpper hOrder
  refine ⟨ε, hε, ?_⟩
  intro M hM ξ hξ
  obtain ⟨k, hk, hEnergy⟩ := hEnergy M hM hξ
  refine ⟨k, hk, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hEnergy] with L hL hEnergy
  intro y hy hY ha hStage R hR hRTop v H hv hTop T
  let g := L • toAmp c y
  let z := S.scaling L (S.displacement g v)
  have hL₀ := zero_lt_one.trans_le hL
  have hg : Amplitude g := line_valid ha L
  have hX (t : ℝ) (m : ℕ) : xNorm m (freeFlight t y) = xNorm m y := by
    simp only [xNorm, xWeight, softEnergy_weight_flight, normAmp_flight]
  obtain ⟨u, _, hu, _, _⟩ := hEnergy hy hY ha hStage hR hRTop hv hTop
  rw [softMovingClock_sub_free_norm f S hF hL₀ T hg]
  change ‖x.F.free (L*T) (f.radial z) - f.radial (x.F.free (L*T) z)‖ ≤ _
  have hCommutator := softFlight_low f.radial hu (L*T) (M := L^(-3+ξ)*R^3*H) (by
    intro s _
    let t := T*s
    let v' := x.F.free t v
    let y' := freeFlight t y
    have hy' : SmoothEnergy y' := fun m => freeFlight_X t (hy m)
    have hY' (m : ℕ) : xNorm m y' ≤ M m := (hX t m).trans_le (hY m)
    have hStage' : xNorm 1 y' ^ 2 * (1+(R₀.d.windows.stage (L^5) : ℝ)) ≤ ε := by
      simpa only [y', hX] using hStage
    have hAmp : toAmp c y' = freeFlight t (toAmp c y) := softEnergy_weight_flight t y _
    have ha' : Amplitude (toAmp c y') := hAmp.symm ▸ freeFlight_valid t ha
    have hLabel : L • toAmp c y' = freeFlight t g := by
      rw [hAmp]
      funext k i
      simp only [g, Pi.smul_apply, freeFlight, Complex.real_smul]
      ring
    have hOrbit : x.F.free ((L*T)*s) z = S.scaling L (S.displacement (L • toAmp c y') v') := by
      rw [show (L*T)*s = L*t by dsimp only [t]; ring]
      dsimp only [z, v']
      rw [hF, S.free_scaling c.quantum hL₀, S.free_displacement c.quantum t hg, hLabel]
    have hv' : ‖v'‖ ≤ H := ((lowerClock_freeUnitary x t).norm_map v).le.trans hv
    have hTop' : x.F.energy.graphBound k v' (H*R^k) := by
      obtain ⟨w, hw, hwN⟩ := hTop
      obtain ⟨hw', hwN'⟩ := response_free_energyGraph k t hw
      exact ⟨x.F.free t w, hw', hwN'.le.trans hwN⟩
    obtain ⟨w, e, hw, he, heN⟩ := hEnergy hy' hY' ha' hStage' hR hRTop hv' hTop'
    rw [← hOrbit] at hw he
    have hTransport := boundedPreserves freqMeas (forwardBB c.hbar ((L*T)*s)) hu
    rw [graphUnique hw hTransport] at he
    exact ⟨e, he, heN⟩)
  refine hCommutator.trans_eq ?_
  rw [abs_mul, abs_of_pos hL₀]
  have hScale : L * L^(-3+ξ) = L^(-2+ξ) := by
    nth_rw 1 [← Real.rpow_one L]
    rw [← Real.rpow_add hL₀, show 1+(-3+ξ) = -2+ξ by ring]
  calc
    _ = (|T|/c.hbar)*(L*L^(-3+ξ))*R^3*H := by ring
    _ = _ := by rw [hScale]

end QG.Scalar.Fields
