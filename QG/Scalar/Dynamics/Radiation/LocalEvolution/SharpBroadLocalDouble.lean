import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadLocalSquare
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadLocalBand
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadSquareTransfer
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellImpulseProjection

/-! Simultaneous energy-band and lower square-energy cuts along the local orbit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Laboratory (NewtonLocalGroup NewtonLocalRotation newtonColourBand newtonLocalVacuum)
open Scattering.RadialRegistration (base)
open private broad_square_floor from QG.Scalar.Dynamics.Radiation.Shares.LargeBroadSquareTransfer
open private stone_add stone_zero from QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- A local orbit admits a contractive cutoff to the doubled energy band
and the strict half-square floor, with the sum of their two tail errors. -/
theorem BroadLocalLimits.double {c : Constants} {N j₀ visible : ℕ}
    {η Ec δ a₀ : ℝ} {W : Windows} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ W} {F : Bool → NewtonLocalGroup c}
    (lim : BroadLocalLimits Z F) (Y : NewtonRows Z visible Ec δ a₀)
    (rot : NewtonLocalRotation Z F) :
    ∀ᶠ K : ℕ in atTop, ∀ (b : Bool), K % 2 = b.toNat →
      ∀ {θ a τ d u : ℝ}, 0 ≤ θ → θ ≤ (2 : ℝ)^(K*K) →
        ((2 : ℝ)^(K*K))⁻¹ ≤ c.mass^2*a → |τ| ≤ c.hbar⁻¹ →
        0 < d → u ∈ Icc (1/8 : ℝ) (1/4) →
      ∀ {v : completedHilbert.E}, newtonLocalVacuum K v = v →
        (∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
          (freeTotal c.hbar k).1 ∈ newtonColourBand d u ∧ a < ∑ i, frequency c (k i)^2) →
      let y := (F b).flow τ v
      ∃ z, ‖y-z‖ ≤ (4*Real.exp (-d/30000)+Real.exp (-(θ*(c.mass^2*a))/4))*‖v‖ ∧
        ‖z‖ ≤ ‖y‖ ∧ ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
          completedSectors.wave m y k ≠ 0 ∧ (freeTotal c.hbar k).1 ∈ newtonColourBand d (2*u) ∧
          a/2 < ∑ i, frequency c (k i)^2 := by
  filter_upwards [lim.square Y, lim.band rot] with K hSquare hBand
  intro b hParity θ a τ d u hθ hθK hRK hτ hd hu v hv hInput y
  let E : Spectrum completedHilbert := (base c).F.energy
  let O := relativeEntry_countSquareEnergy c.hbar
  let Sq := O.spectral completedSectors
  let U := (F b).flow τ
  let Pvac := newtonLocalVacuum K
  let R := c.mass^2*a
  let B := newtonColourBand d (2*u)
  let P := E.P B
  let Q := Sq.P (Ioi (c.mass^2*(a/2)))
  have hInputBand : E.P (newtonColourBand d u) v = v := by
    apply completedSectors.ext
    intro m
    filter_upwards [(broad_wave_energy c
      (show MeasurableSet (newtonColourBand d u) from measurableSet_Icc)).2 v m, hInput m]
      with k hk hSupport
    by_cases hIn : (freeTotal c.hbar k).1 ∈ newtonColourBand d u
    · exact hk.1 hIn
    · exact (hk.2 hIn).trans (by
        by_contra hNonzero
        exact hIn (hSupport (fun hZero => hNonzero hZero.symm)).1)
  have hInputSquare : Sq.P (Ioi R) v = v :=
    (broad_square_floor c a v).mpr fun m => (hInput m).mono fun _ h hk => (h hk).2
  have hHalf : c.mass^2*(a/2) = R/2 := by dsimp only [R]; ring
  have hComm : ∀ w, Pvac (U w) = U (Pvac w) :=
    rot.2.1 b K (by simpa only [show (if b then 1 else 0) = b.toNat by cases b <;> rfl]
      using hParity) τ
  have hInverse : U.symm = (F b).flow (-τ) := by
    ext w
    apply U.symm_apply_eq.mpr
    change w = (F b).flow τ ((F b).flow (-τ) w)
    rw [stone_add (F b).stone, add_neg_cancel, stone_zero (F b).stone]
  obtain ⟨hVac, hVacSq⟩ := broad_local_vacuum_ops c K
  have hLower : ‖Sq.P (Iic (R/2)) y‖ ≤ Real.exp (-(θ*R)/4)*‖v‖ := by
    refine broad_lower_gap Sq Pvac U hVac hComm (Real.exp_nonneg _)
      (hVacSq O (R/2)) ?_ hv hInputSquare
    intro w hw hLow
    rw [hInverse]
    exact hSquare b hParity hθ hθK hRK (by rwa [abs_neg]) hw hLow
  have hSqError : ‖y-Q y‖ ≤ Real.exp (-(θ*R)/4)*‖v‖ := by
    change ‖y-Sq.P (Ioi (c.mass^2*(a/2))) y‖ ≤ _
    rwa [shell_impulse_projection_error Sq measurableSet_Ioi, compl_Ioi, hHalf]
  have hEnergyError : ‖y-P y‖ ≤ 4*Real.exp (-d/30000)*‖v‖ :=
    hBand b hParity hd hu hτ hv hInputBand
  have hMask := broad_wave_energy c (show MeasurableSet B from measurableSet_Icc)
  refine ⟨P (Q y), ?_, ?_, ?_⟩
  · calc
      ‖y-P (Q y)‖ ≤ ‖y-P y‖ + ‖P y-P (Q y)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 4*Real.exp (-d/30000)*‖v‖ + Real.exp (-(θ*R)/4)*‖v‖ := by
        rw [← map_sub]
        exact add_le_add hEnergyError ((hMask.1 _).trans hSqError)
      _ = _ := by rw [add_mul]
  · exact (hMask.1 _).trans ((fromSpectral Sq).toEvents.contract measurableSet_Ioi y)
  · have hFixed : Q (Q y) = Q y := by
      change (Sq.P (Ioi (c.mass^2*(a/2))) * Sq.P (Ioi (c.mass^2*(a/2)))) y = _
      rw [← Sq.inter _ _ measurableSet_Ioi measurableSet_Ioi, inter_self]
    have hFloor := (broad_square_floor c (a/2) (Q y)).mp hFixed
    intro m
    have hEvent := O.spectral_event completedSectors (Ioi (c.mass^2*(a/2))) measurableSet_Ioi m y
    filter_upwards [hMask.2 (Q y) m, hEvent, hFloor m] with k hk hq hStrict hn
    have hkB : (freeTotal c.hbar k).1 ∈ B := by
      by_contra hNot
      exact hn (hk.2 hNot)
    have hkQ : completedSectors.wave m (Q y) k ≠ 0 :=
      fun hZero => hn ((hk.1 hkB).trans hZero)
    refine ⟨?_, hkB, hStrict hkQ⟩
    intro hZero
    exact hkQ (by simpa only [hZero, ite_self] using hq)

end QG.Scalar.Dynamics.Radiation
