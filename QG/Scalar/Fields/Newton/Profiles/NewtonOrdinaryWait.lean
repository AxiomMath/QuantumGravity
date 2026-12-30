import QG.Scalar.Fields.Newton.Profiles.NewtonFreeExact
import QG.Scalar.Fields.Newton.Profiles.NewtonNearRows
import QG.Scalar.Fields.Newton.Profiles.NewtonShellWait
import QG.Scalar.Fields.Newton.Profiles.NewtonVelocityGraph
import QG.Scalar.Fields.Newton.Profiles.NewtonVelocityPrice
import QG.Scalar.Fields.Newton.Profiles.NewtonVelocitySum

/-! The signed clock comparison from the three coefficients of the ordinary dyads. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay QG.Spectral
open Canonical.CellRegion (scale)

set_option autoImplicit false
open private center_budget ordinary_linearLabel_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private free_center_energy from QG.Scalar.Fields.Newton.Profiles.NewtonNearShell

variable {c : Constants} {x : Realized c} {pack : Packets x}
    {collision : CollisionData} {F : Factors x} (R : RadialProduct.Data pack collision F)
    {a ζ : ℝ} {C : ℕ → Op x.H}
    {A : CellRegion.Data x R.d.windows R.V.blocks.a R.V.blocks.trialPower}
    {D : TrialShellBounds x.F.energy C a ζ}
    (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := R.d) (V := R.V) A D)
    (S : Sectors x.H)

open private near_rows from QG.Scalar.Fields.Newton.Profiles.NewtonNearRows

set_option maxHeartbeats 1900000 in
private theorem newton_rows_wait (hFree : x.F = S.fock c.hbar) (hFlat : R.upper.fit.flat = T.joint)
    (hC : ∀ j, C j * A.active = C j)
    (hSpatial : ∀ j B, MeasurableSet B → Commute (C j) (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hζ : ζ ≤ 1/200)
    (hTransfer : ∀ j, TrialTransferUp x.F.energy (C j) (Real.sqrt (scale j)))
    (O : ℕ → Op x.H)
    (hNearRows : ∀ {P : Set Amp}, (∀ p ∈ P, Amplitude p ∧ 0 < normAmp p) →
      IsCompact (ampLp '' P) → near_rows S D O P)
    {P : Set Amp} (hP : ∀ p ∈ P, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' P)) :
    ∃ r > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P,
      ∀ {f : Amp}, Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ r →
        Amplitude f → (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
        normAmp (weightAmp (labelWeight 4) f) ≤ L^(1/4 : ℝ) →
        normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
        ∀ {v K : x.H.E} {g : Amp} {d : ℝ}, Amplitude g →
        Amplitude (weightAmp (labelWeight 17) g) →
        normAmp (weightAmp (labelWeight 17) g) ≤ L^2 → |d| ≤ L →
        (S.fock c.hbar).energy.graphBound 17 v L →
        (S.fock c.hbar).energy.graphBound 16 K L →
        let e := normAmp (toEnergy c f)^2
        let U := (S.displacement (L • f)).trans (S.scaling L)
        let V := U.trans R.pulse.apply
        (∀ I : Finset ℕ, (∀ i, i ∈ I ↔ L*e/4 ≤ a * scale i ∧ a * scale i ≤ 4*(L*e)) →
          ∃ (b : ℕ → ℝ) (P₁ : ℕ → Amp) (l q : ℕ → x.H.E),
            d = e + ∑ i ∈ I, b i ∧
            g =ᵐ[volume] (-(L/c.hbar)) • (QG.Scalar.Integration.ordinaryFreeEnergyLinearLabel c.hbar f + ∑ i ∈ I, P₁ i) ∧
            Graph (S.fock c.hbar).energy.operator v (K - ∑ i ∈ I, q i) ∧
            ∀ i ∈ I, Amplitude (P₁ i) ∧
              (∃ Y : Spectrum x.H, Stone Y (fun r => S.displacement (r • P₁ i)) ∧
                Graph Y.operator v (l i)) ∧
              ‖O i (U v) - U ((L*b i) • v + l i + L⁻¹ • q i)‖ ≤ L^(-255/128 : ℝ)) →
        ∀ G : Spectrum x.H, Stone G (fun r => S.displacement (r • g)) →
          ∀ u, Graph G.operator v u →
          ∃ y, Graph (R.upper.fit.flat.mult fun p => (p.1 : ℂ)) (V v) (V y) ∧
            ‖L • (y - (L*d) • v) + c.hbar • u - K‖ ≤ L^(-31/32 : ℝ) := by
  obtain ⟨r,hr,hShell⟩ := newton_shell_wait R T S hFree hFlat hC hSpatial hζ zero_lt_one
    (by simpa only [one_mul, scale] using hTransfer) hP hCompact
  obtain ⟨_,_,ρ,hρ,hNear⟩ :=
    hNearRows hP hCompact
  refine ⟨min r ρ,lt_min hr hρ,?_⟩
  filter_upwards [hShell, hNear, newton_velocity_price (H := x.H),
    newton_velocity_graph (c := c) S, eventually_gt_atTop (0:ℝ)]
    with L hShellL hNearL hPrice hTarget hL
  intro p hp f hE hClose hf hfW h₄ h₁₇ v K g d hg hgW hgN hd hv hK e U V hRows G hG u hu
  obtain ⟨I,hCard,hI,hFull⟩ :=
    hNearL p hp hE (hClose.trans (min_le_right _ _)) hf hfW h₁₇
  obtain ⟨b,P₁,l,q,hScalar,hVel,hQuad,hOrder⟩ := hRows I hI
  have hInput : (S.fock c.hbar).energy.graphBound 16 v L := by
    obtain ⟨z,hz,hzN⟩ := hv
    obtain ⟨t,ht,htN⟩ := powerMono (S.energyScale c.quantum).nonnegative
      (by norm_num : (16 : ℝ) ≤ 17) hz
    exact ⟨t,ht,htN.trans hzN⟩
  obtain ⟨t,ht,htN⟩ := hInput
  obtain ⟨y,hy,_,w,hw,hwN⟩ := hFull ht
  let P₀ := QG.Scalar.Integration.ordinaryFreeEnergyLinearLabel c.hbar f
  have hp₀ : Amplitude P₀ := amplitude_smul Complex.I
    (center_budget c.quantum.le hf (by decide : 0 < (1:ℕ)) (hfW 1)).1
  have hp₁ : Amplitude (weightAmp (labelWeight 1) P₀) :=
    (ordinary_linearLabel_budget c.quantum.le hf (by decide : 1+1 ≤ (2:ℕ)) (hfW 2)).1
  obtain ⟨X,hX⟩ := ordinaryStone_exists S hp₀
  obtain ⟨_,_,hLinear⟩ := marked_ordinary_stone_graph_price S c.quantum
  obtain ⟨s,hs,_⟩ := powerMono (S.energyScale c.quantum).nonnegative
    (by norm_num : (1 : ℝ) ≤ 16) ht
  obtain ⟨l₀,hl₀,_⟩ := hLinear hp₀ hp₁ hX hs
  have hSum := newton_velocity_sum S c.quantum I hg hp₀ (fun i hi => (hOrder i hi).1)
    hVel hG hX hu hl₀ (x := l) (fun i hi => (hOrder i hi).2.1)
  have hFreeGraph := newton_free_exact (c := c) S hL hf hfW hX hQuad hl₀
  dsimp only at hFreeGraph
  rw [free_center_energy c f hE] at hFreeGraph
  have hEq := graphUnique hy hFreeGraph
  rw [hEq] at hwN
  exact hShellL p hp hE (hClose.trans (min_le_left _ _)) hf hfW h₄ h₁₇ v u K d ⟨t,ht,htN⟩
    (hTarget hg hgW hgN hG hu hd hv hK) hw
    (hPrice I hCard U c.hbar e d b v u K w l₀ (K - ∑ i ∈ I, q i) l q (fun i => O i (U v))
      hScalar hSum (sub_add_cancel _ _).symm
      (hwN.trans (mul_le_mul_of_nonneg_left htN (by positivity)))
      (fun i hi => (hOrder i hi).2.2))

set_option maxHeartbeats 1900000 in
/-- Scalar, linear and quadratic data of the ordinary dyads determine
the phase density, the displacement velocity and the fluctuation
Hamiltonian. The linear identity is a relation of labels up to null
sets. It supplies the actual Stone value at every signed date. -/
theorem newton_ordinary_wait (hFree : x.F = S.fock c.hbar) (hFlat : R.upper.fit.flat = T.joint)
    (hC : ∀ j, C j * A.active = C j)
    (hSpatial : ∀ j B, MeasurableSet B → Commute (C j) (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hζ : ζ ≤ 1/200)
    (hTransfer : ∀ j, TrialTransferUp x.F.energy (C j) (Real.sqrt (scale j)))
    {zeta : ℕ → ℝ → ℝ} (hzeta : ∀ i, Measurable (zeta i))
    (W : ℕ → MovingOrderedWaitShell x.H)
    (hInstall : ∀ᶠ i : ℕ in atTop, ∃ Q : QG.Scalar.Integration.RegisteredPhysicalCollisionStage R.d i,
      C i = (Q.installed A (hzeta i) (W i)).interaction (scale i) ∧
      registeredPhysicalCollision_signedRowPrice Q R.V.blocks.a ≤ scale i)
    {P : Set Amp} (hP : ∀ p ∈ P, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' P)) :
    ∃ r > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P,
      ∀ {f : Amp}, Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ r →
        Amplitude f → (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
        normAmp (weightAmp (labelWeight 4) f) ≤ L^(1/4 : ℝ) →
        normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
        ∀ {v K : x.H.E} {g : Amp} {d : ℝ}, Amplitude g →
        Amplitude (weightAmp (labelWeight 17) g) →
        normAmp (weightAmp (labelWeight 17) g) ≤ L^2 → |d| ≤ L →
        (S.fock c.hbar).energy.graphBound 17 v L →
        (S.fock c.hbar).energy.graphBound 16 K L →
        let e := normAmp (toEnergy c f)^2
        let U := (S.displacement (L • f)).trans (S.scaling L)
        let V := U.trans R.pulse.apply
        let O (i : ℕ) := (QG.Scalar.Integration.orderedGuardedShell A (zeta i) (hzeta i) (W i) i).guardedOrdinary (scale i)
        (∀ I : Finset ℕ, (∀ i, i ∈ I ↔ L*e/4 ≤ a * scale i ∧ a * scale i ≤ 4*(L*e)) →
          ∃ (b : ℕ → ℝ) (P₁ : ℕ → Amp) (l q : ℕ → x.H.E),
            d = e + ∑ i ∈ I, b i ∧
            g =ᵐ[volume] (-(L/c.hbar)) • (QG.Scalar.Integration.ordinaryFreeEnergyLinearLabel c.hbar f + ∑ i ∈ I, P₁ i) ∧
            Graph (S.fock c.hbar).energy.operator v (K - ∑ i ∈ I, q i) ∧
            ∀ i ∈ I, Amplitude (P₁ i) ∧
              (∃ Y : Spectrum x.H, Stone Y (fun r => S.displacement (r • P₁ i)) ∧
                Graph Y.operator v (l i)) ∧
              ‖O i (U v) - U ((L*b i) • v + l i + L⁻¹ • q i)‖ ≤ L^(-255/128 : ℝ)) →
        ∀ G : Spectrum x.H, Stone G (fun r => S.displacement (r • g)) →
          ∀ u, Graph G.operator v u →
          ∃ y, Graph (R.upper.fit.flat.mult fun p => (p.1 : ℂ)) (V v) (V y) ∧
            ‖L • (y - (L*d) • v) + c.hbar • u - K‖ ≤ L^(-31/32 : ℝ) := by
  exact newton_rows_wait R T S hFree hFlat hC hSpatial hζ hTransfer
    (fun i => (QG.Scalar.Integration.orderedGuardedShell A (zeta i) (hzeta i) (W i) i).guardedOrdinary (scale i))
    (fun hP hCompact => newton_near_ordinary A hzeta W S hFree D hInstall hP hCompact)
    hP hCompact

end QG.Scalar.Fields
