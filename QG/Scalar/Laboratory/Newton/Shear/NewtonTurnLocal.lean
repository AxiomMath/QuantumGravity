import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayOpening

/-! The local part of the signed Newton wait, on the fitted centre
of either end. The energy lower bound comes from the adjacent
global colour. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- The bound is uniform in all incident labels with the given
joint and free means. The same forward estimate applies at the reverse end. -/
theorem newton_turn_local_rows {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : Bool → ℕ → ℕ → Op completedHilbert}
    {H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B b R : ℝ}
    {V : Unitary completedHilbert completedHilbert}
    {N q j₀ : ℕ} {ε : ℝ} {W : Canonical.RadialDelay.Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube q ε j₀ W}
    {D : Bool → NewtonLocalGroup c}
    (rotation : NewtonLocalRotation Z D)
    (spectators : ∀ i, NewtonRaySpectators c visible (K i))
    (installed : FromRows c s visible first stage K H near T C B V)
    (pos : Position c first near) (hC : 0 ≤ C) (hB : 0 < B)
    (hidden : ∀ i, Hidden c visible (K i) C)
    (raw : ∀ i, Raw c visible first stage (K i) (H i) C)
    (rows : NewtonRaySum Z H)
    (form : ∀ i, ∀ᶠ d : ℝ in atTop,
      NewtonColourRawForm c s visible first stage (K i) (H i) near d)
    (growth : Tendsto stage atTop atTop) (hb : 0 < b) (hR : 0 < R) {J : ℝ} (hJ : 1 ≤ J) :
    ∀ᶠ L : ℝ in atTop, ∀ {y : Amp}, Amplitude y →
      (∀ j, Amplitude (weightAmp (labelWeight j) y)) →
      Amplitude (toEnergy c y) → b ≤ normAmp (toEnergy c y)^2 →
      normAmp (toEnergy c y)^2 ≤ R →
      (pairAmp y (weightAmp (fun k => c.hbar * ‖k‖ + 1) y)).re + 1 ≤ R →
      normAmp (weightAmp (labelWeight 17) y) ≤ L^(1/4:ℝ) →
      normAmp (weightAmp (labelWeight 65) y) ≤ J * L^(1/4:ℝ) →
      let E := completedSectors.jointEnergy c.hbar 1
      let U := (completedSectors.displacement (L • y)).trans (completedSectors.scaling L)
      let G := Z.inner.map.trans V.symm
      ∀ v, E.P (Iic (L^(1/8:ℝ))) v = v → ‖v‖ ≤ 1 →
        E.graphBound 16 v (L^(1/4:ℝ)) →
        NewtonRayPosition c s visible first stage K near D L y v →
        ‖G (U v) - U v‖ ≤ L^(-15/16:ℝ) := by
  filter_upwards [newton_ray_tests_rows (s := s) hJ rotation spectators pos hC hidden raw rows growth hR hb hR,
    newton_local_ordered rotation installed pos hC hB hidden raw form hb]
    with L tests compare
  intro y hy hyW he hLow hu ha hy₁₇ hy₆₅ E U G v hv hvN hvG position
  have localTests := tests hy hyW hy₆₅ ha hLow hu hv hvN hvG position
  let W₀ : Unitary completedHilbert completedHilbert := Z.inner.map
  change ‖V.symm (W₀ (U v)) - U v‖ ≤ _
  rw [← V.norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply]
  exact compare hy hyW he hLow hy₁₇ hvN hvG localTests

/-- Specialization to the band lifts of the common rows. -/
theorem newton_turn_local {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : Bool → ℕ → ∀ i : ℕ, Op (bandSpace c {p | frequency c p < (r i ^ 4)⁻¹})}
    {H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B b R : ℝ}
    {V : Unitary completedHilbert completedHilbert}
    {N q j₀ : ℕ} {ε : ℝ} {W : Canonical.RadialDelay.Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube q ε j₀ W}
    {D : Bool → NewtonLocalGroup c}
    (rotation : NewtonLocalRotation Z D)
    (installed : FromRows c s visible first stage (fun i => hiddenLift c (K i)) H near T C B V)
    (pos : Position c first near) (hC : 0 ≤ C) (hB : 0 < B)
    (hidden : ∀ i, Hidden c visible (hiddenLift c (K i)) C)
    (raw : ∀ i, Raw c visible first stage (hiddenLift c (K i)) (H i) C)
    (rows : NewtonRaySum Z H)
    (form : ∀ i, ∀ᶠ d : ℝ in atTop,
      NewtonColourRawForm c s visible first stage (hiddenLift c (K i)) (H i) near d)
    (growth : Tendsto stage atTop atTop) (hb : 0 < b) (hR : 0 < R) {J : ℝ} (hJ : 1 ≤ J) :
    ∀ᶠ L : ℝ in atTop, ∀ {y : Amp}, Amplitude y →
      (∀ j, Amplitude (weightAmp (labelWeight j) y)) →
      Amplitude (toEnergy c y) → b ≤ normAmp (toEnergy c y)^2 →
      normAmp (toEnergy c y)^2 ≤ R →
      (pairAmp y (weightAmp (fun k => c.hbar * ‖k‖ + 1) y)).re + 1 ≤ R →
      normAmp (weightAmp (labelWeight 17) y) ≤ L^(1/4:ℝ) →
      normAmp (weightAmp (labelWeight 65) y) ≤ J * L^(1/4:ℝ) →
      let E := completedSectors.jointEnergy c.hbar 1
      let U := (completedSectors.displacement (L • y)).trans (completedSectors.scaling L)
      let G := Z.inner.map.trans V.symm
      ∀ v, E.P (Iic (L^(1/8:ℝ))) v = v → ‖v‖ ≤ 1 →
        E.graphBound 16 v (L^(1/4:ℝ)) →
        NewtonRayPosition c s visible first stage (fun i => hiddenLift c (K i)) near D L y v →
        ‖G (U v) - U v‖ ≤ L^(-15/16:ℝ) :=
  newton_turn_local_rows rotation (fun i => newton_ray_spectators_lift c visible (K i))
    installed pos hC hB hidden raw rows form growth hb hR hJ

end QG.Scalar.Laboratory
