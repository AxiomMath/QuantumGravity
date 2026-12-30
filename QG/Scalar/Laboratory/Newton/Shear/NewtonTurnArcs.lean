import QG.Scalar.Geometry.Normalization.Vacuum
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourFloor
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitFloor
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnFlight

/-! The global Newton arcs with energy floors supplied by their fitted endpoints. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

/-- The two signed global colours and the middle motion on a fixed
reference family. The arc data use zero as the initial energy floor. -/
def NewtonTurnArcs {c : Constants} (s : Schedule) (visible : ℕ) (stage : ℕ → ℕ)
    (K H : Bool → ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert)
    (A : Shear c) (a : ℝ) (O : ℕ → Op completedHilbert)
    (z : Label) (target : Amp) (t : ℝ) (P : Set Amp) : Prop :=
  ∀ ρ > (0:ℝ), ∀ η > (0:ℝ), ∃ p ≥ (17:ℝ), ∃ Q ≥ (0:ℝ),
  ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∃ (f : ℝ → Amp) (Y : Amp) (M : ℝ),
    X 67 Y ∧ Amplitude (toAmp c Y) ∧ xNorm 6 (Y - target) ≤ η ∧
    xNorm 67 Y ≤ Q ∧ normAmp (toAmp c Y) ≤ Q ∧
    0 ≤ M ∧ Real.exp (|t| * M + 1) ≤ L^(1/64:ℝ) ∧
    let θ := 1/(64*p)
    let R := L^(1/(16*p))
    let J := (1+R)^p * Real.exp (|t| * M + 1)
    let x := responseLargeKickCenterLabel A hL (amplitude c.hbar z)
    let y := responseLargeKickCenterLabel A hL (toAmp c Y)
    NewtonColourPair c s visible stage K H near false 0 L p ((1+L^θ)^p)
      ((1+L^θ)^p*L^(1/64:ℝ)) x (f 0) ∧
    NewtonDyadMotion c completedSectors a O P ρ L t p M J f .joint ∧
    NewtonColourPair c s visible stage K H near true 0 L p J (J*L^(1/64:ℝ)) (f t) y

/-- The entry and exit floors give one positive floor for both global
colour pairs on the paths supplied by the arc data. -/
theorem NewtonTurnArcs.flight {c : Constants} {s : Schedule} {visible : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {A : Shear c} {a : ℝ} {O : ℕ → Op completedHilbert} {z : Label} {target : Amp}
    {t : ℝ} {P : Set Amp} (arcs : NewtonTurnArcs s visible stage K H near A a O z target t P)
    (hP : ∀ h ∈ P, Amplitude h ∧ 0 < normAmp h) (hc : IsCompact (ampLp '' P))
    (hz : 0 < normAmp (energyData c z)) (ht : SmoothEnergy target) (hp : 0 < normAmp target) :
    NewtonTurnFlight s visible stage K H near A a O z target t := by
  obtain ⟨bEntry, hbEntry, entry⟩ := newton_hit_entry_floor A hz
  obtain ⟨bExit, hbExit, ηExit, hηExit, exit⟩ := newton_hit_exit_floor A ht hp
  let b := min bEntry bExit
  have hb : 0 < b := lt_min hbEntry hbExit
  refine ⟨P, hP, hc, ?_⟩
  intro ρ hρ η hη
  obtain ⟨p, hpOrder, Q, hQ, motion⟩ := arcs ρ hρ (min η ηExit) (lt_min hη hηExit)
  refine ⟨p, hpOrder, b / 4, div_pos hb (by norm_num), Q, hQ, ?_⟩
  filter_upwards [motion] with L move
  intro hL
  obtain ⟨f, Y, M, hY, hAmp, hClose, hSize, hNorm, hM, hExp, forward, middle, reverse⟩ := move hL
  have hY₆ := (Geometry.lower_X (by decide : 6 ≤ 67) hY).1
  obtain ⟨hx, _⟩ := forward.endpoints
  obtain ⟨_, hy⟩ := reverse.endpoints
  have hEntry := (min_le_left bEntry bExit).trans (entry hL hx)
  have hExit := (min_le_right bEntry bExit).trans
    (exit hL hY₆ hAmp (hClose.trans (min_le_right η ηExit)) hy)
  exact ⟨f, Y, M, hY, hAmp, hClose.trans (min_le_left η ηExit), hSize, hNorm, hM, hExp,
    NewtonColourPair.floor hL forward hb (Or.inl hEntry), middle,
    NewtonColourPair.floor hL reverse hb (Or.inr hExit)⟩

end QG.Scalar.Laboratory
