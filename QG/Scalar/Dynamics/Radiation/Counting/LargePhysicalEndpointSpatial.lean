import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointCentre
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalSpatial

/-! The spatial graph price at the same fitted centre used by the exit law. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Laboratory

variable {c : Constants} {x : Realized c}

/-- At the actual fitted endpoint the installed spatial insertion has an
error price of exactly the inverse count, for either sign of b. -/
theorem fittedEndpoint_spatial_installed_price
    (F : Factors x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (m : ℕ) :
    ∃ B > (0 : ℝ), ∀ j : Fin 3, ∀ {L b : ℝ}, 0 < L → b ≠ 0 → ∀ (y : Amp) (fitted : ℝ),
      let u := (b ^ 2)⁻¹ • y
      let g := toAmp c u
      let p := fun k => at4 (quantum c k) j.succ
      SmoothEnergy u → Amplitude g → Amplitude (weightAmp (fun k => c.hbar * ‖k‖) g) →
      Amplitude (weightAmp p g) → Amplitude (weightAmp p (weightAmp (labelWeight 1) g)) →
      Amplitude (weightAmp (labelWeight (m+1)) (weightAmp p g)) →
      ∀ (A : OneDateLadder S (weightAmp p g)) {v z : x.H.E},
        let E := (S.fock c.hbar).energy
        Graph (E.power ((m+1 : ℕ) : ℝ)) v z →
        let s := L * b ^ 2
        let K := B * normAmp (weightAmp (labelWeight (m+1)) (weightAmp p g))
        let J := S.displacement (s • g) |>.trans (S.scaling L) |>.trans F.radial |>.trans x.energyMap.symm
        let T (p : Four) := (b ^ 2)⁻¹ • (p - L • (fitted, flux y))
        ∃ a f za zf zd : x.H.E,
          Graph (chargeCoordinateSpectrum x.C.charge (T := T) (by dsimp [T]; fun_prop) j.succ).operator
            (J v) (J a) ∧ Graph A.Y.operator v f ∧
          Graph (E.power m) a za ∧ ‖za‖ ≤ (K + s⁻¹) * ‖z‖ ∧
          Graph (E.power m) f zf ∧ ‖zf‖ ≤ K * ‖z‖ ∧
          Graph (E.power m) (a-f) zd ∧ ‖zd‖ ≤ s⁻¹ * ‖z‖ := by
  obtain ⟨B,hB,hPrice⟩ := fitted_spatial_coordinate_installed_price F S hF m
  refine ⟨B,hB,?_⟩
  intro j L b hL hb y fitted u g p hu hg hgω hgq hgq₁ hgW A v z E hz s K J T
  have hδ : (L * b ^ 2) *
      (pairAmp g (weightAmp (fun k => at4 (quantum c k) j.succ) g)).re -
      (b ^ 2)⁻¹ * (L • (fitted, flux y)).2 j = 0 :=
    fittedEndpoint_spatial_defect_eq_zero c j (L := L) hb y fitted hu hg
  simpa only [hδ, abs_zero, add_zero] using
    hPrice j hL hb (L • (fitted, flux y)) hg hgω hgq hgq₁ hgW A hz

end QG.Scalar.Dynamics.Radiation
