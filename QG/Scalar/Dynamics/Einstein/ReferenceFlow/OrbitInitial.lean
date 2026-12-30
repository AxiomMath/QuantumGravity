import QG.Scalar.Dynamics.Einstein.Rotations.RotationZero

/-! The first regular cut of the orbit starts at the zero centre. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition Witness Radiation
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord)
open QG.Scalar.Integration.RegisteredSplitting (Choice outerWord)
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newton_energy_label)
open private toAmp_zero from QG.Scalar.Fields.Operators.Restart

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {A : CollisionData} {S : RadialRegistration.Selection c A}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert} {L : ℕ → ℝ}

/-- At strength L⁻¹ the sheared zero centre cannot have a divergent
clock floor. The regular cut thus starts with a fitted centre that vanishes
at every fixed energy order. -/
theorem orbit_initial_cut (Q : PhysicalWord S Y motion s first D D' shell)
    (f : Factors (base c)) (B : Shear c)
    (hReg : f.regular = (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ) (hW : TrialOnsets S.design.windows)
    (hSpace : (opening_square_space Y hW S.design.g).choose ≤ D)
    (hFirst : 1 ≤ S.design.windows.stage (r first))
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (p : ℕ → Amp) (R : ℕ → Tangent),
      FittedCentre c (L ∘ φ) p ∧ (∀ m, Tendsto (fun n => xNorm m (p n)) atTop (𝓝 0)) ∧
      RotationLimit R ∧ RegularCut f B completedSectors (fun n => hl (φ n)) (fun _ => 0) p R := by
  let b (n : ℕ) := (L n)⁻¹
  let x (n : ℕ) := scaleKickCentre B (L n) (toAmp c 0)
  have hb : Tendsto b atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hL
  have hs : SmallSignal L b :=
    ⟨hL, tendsto_nhdsWithin_iff.mpr ⟨hb, Eventually.of_forall fun n => inv_ne_zero (hl n).ne'⟩⟩
  have hy : BroadEntry c L b (fun _ => toAmp c (0 : Amp)) := by
    have hZero : (fun _ : ℕ => toAmp c (0 : Amp)) = 0 := by
      funext n
      rw [Pi.zero_apply, toAmp_zero]
    rw [hZero]
    exact BroadEntry.zero c L b
  have hx : BroadEntry c L b x := response_shear_entry B hL hb hy
  have hForward : RotationForward Q L x true := by
    intro hLarge
    exfalso
    let E (n : ℕ) := xNorm 0 (toEnergy c (x n))
    have hClock : Tendsto (fun n => L n * (E n)^2) atTop atTop :=
      broad_turn_floored hL (hLarge.floor hs hW hx)
    have hSmall : Tendsto E atTop (𝓝 0) := (hx.fitted hL hb).2.1 0
    obtain ⟨K, _, hSize⟩ := hx.input.size 1
    let M := Real.sqrt c.hbar * K
    have hScaled : ∀ᶠ n in atTop, L n * E n ≤ M := by
      filter_upwards [hSize] with n hn
      have hEnergy := (newton_energy_label c 0 (hx.input.valid n) (hx.input.weighted n 1)).2
      have hPrice : E n ≤ M * (L n)⁻¹ := by
        simpa only [M, b, abs_of_pos (inv_pos.mpr (hl n)), mul_assoc] using
          hEnergy.trans (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _))
      calc
        L n * E n ≤ L n * (M * (L n)⁻¹) := mul_le_mul_of_nonneg_left hPrice (hl n).le
        _ = M := by rw [mul_left_comm, mul_inv_cancel₀ (hl n).ne', mul_one]
    have hEvent : ∀ᶠ _ in (atTop : Filter ℕ), False := by
      filter_upwards [hScaled, hSmall.eventually_le_const zero_lt_one,
        hClock.eventually_gt_atTop M] with n hn hOne hLarge
      have hNonneg : 0 ≤ L n * E n := mul_nonneg (hl n).le (Real.sqrt_nonneg _)
      apply hLarge.not_ge
      rw [pow_two, ← mul_assoc]
      exact (mul_le_of_le_one_right hNonneg hOne).trans hn
    exact hEvent.exists.choose_spec
  obtain ⟨φ, hφ, p, _, R, _, hp, hR, hCut⟩ :=
    rotation_zero_forward Q f B hReg hF hPay hδ hW hSpace hFirst hs hl hy hForward
  obtain ⟨hpFitted, hpZero, _⟩ := hp.fitted (hL.comp hφ.tendsto_atTop) (hb.comp hφ.tendsto_atTop)
  exact ⟨φ, hφ, fun n => toEnergy c (p n), R, hpFitted, hpZero, hR, hCut⟩

end QG.Scalar.Dynamics.Einstein
