import QG.Scalar.BlackHoles.Records.OpticalTransport.GuardedSwapVariation
import QG.Scalar.BlackHoles.Records.OpticalTransport.ScheduledFlightPulses
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightGuardSupport

/-! The carried logarithm differentiates the installed calendar pulse. -/

noncomputable section
open Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Records
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Recognition Witness
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank

variable {K : Hilbert}

private theorem carriedSwapLog_eq_of_intertwines (S T W : Unitary K K)
    (hS : Function.Involutive S) (hT : Function.Involutive T)
    (hW : ∀ v, T (W v) = W (S v)) :
    carriedSwapLog S (fun _ => W) 0 = logValue (positiveUnitaryLog T) := by
  rw [carriedSwapLog, swapLog_twoCycle S hS, swapLog_twoCycle T hT,
    show (unitaryOp W).adjoint = unitaryOp W.symm from W.adjoint_eq_symm]
  ext x
  obtain ⟨v,rfl⟩ := W.surjective x
  change W ((Real.pi / 2) • (W.symm (W v) - S (W.symm (W v)))) =
    (Real.pi / 2) • (W v - T (W v))
  rw [W.symm_apply_apply, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_sub, hW]

open private attach_flightGenerator from QG.Scalar.BlackHoles.Records.OpticalTransport.ScheduledFlightPulses
open private frame_attach_eq_tensorPull from QG.Scalar.BlackHoles.Records.OpticalTransport.ArmedOpticalLocality

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

/-- A chosen column transport on the closed calendar window determines the
same placed generator at every time. The smooth envelope vanishes outside
its window and no extension of the physical opening there is needed. -/
theorem flightWindowPulse_carried (pose : Frame E) {a b : ℝ} (hab : a < b)
    (U : ∀ q ∈ Icc a b, Unitary E.unsituated E.unsituated)
    (hU : ∀ q h, Function.Involutive (U q h))
    (S : Unitary E.unsituated E.unsituated) (hS : Function.Involutive S)
    (W : ℝ → Unitary E.unsituated E.unsituated)
    (hW : ∀ q h v, U q h (W q v) = W q (S v)) (q : ℝ) :
    (flightWindowPulse pose hab U).op q = pose.attach (contactEnvelope hab q • carriedSwapLog S W q) := by
  have he := flightWindowPulse_positiveSwap pose hab U hU q
  rw [flightWindowPulse_applied] at he
  change (flightWindowPulse pose hab U).op q =
    (Real.pi / 2 * contactEnvelope hab q) • (1 - unitaryOp (placeFlightGate pose (flightWindowGate U q))) at he
  rw [he]
  by_cases hq : q ∈ Icc a b
  · rw [flightWindowGate, dite_eq_left hq, ← attach_flightGenerator]
    have ht : carriedSwapLog S W q = logValue (positiveUnitaryLog (U q hq)) :=
      carriedSwapLog_eq_of_intertwines S (U q hq) (W q) hS (hU q hq) (hW q hq)
    rw [ht, swapLog_twoCycle _ (hU q hq), smul_smul, mul_comm (contactEnvelope hab q)]
  · have hz : contactEnvelope hab q = 0 := by
      by_contra hn
      have ho := (contactEnvelope_smoothDensity hab).2.2.2 (subset_tsupport _ hn)
      exact hq ⟨ho.1.le, ho.2.le⟩
    simp only [hz, mul_zero, zero_smul, frame_attach_eq_tensorPull, map_zero]

/-- Operator variation of the actual placed calendar pulse, on the entire
laboratory including its unrestricted rotor spectator. -/
theorem flightWindowPulse_deriv_norm (pose : Frame E) {a b : ℝ} (hab : a < b)
    (U : ∀ q ∈ Icc a b, Unitary E.unsituated E.unsituated)
    (hU : ∀ q h, Function.Involutive (U q h))
    (S : Unitary E.unsituated E.unsituated) (hS : Function.Involutive S)
    (W : ℝ → Unitary E.unsituated E.unsituated) (hW : ∀ q h v, U q h (W q v) = W q (S v))
    {q : ℝ} {B : Op E.unsituated} (hB : B.adjoint = -B)
    (hW' : HasDerivAt (fun s => unitaryOp (W s)) (B * unitaryOp (W q)) q) :
    ‖deriv (flightWindowPulse pose hab U).op q‖ ≤
      Real.pi * ‖deriv (contactEnvelope hab) q‖ + 2 * Real.pi * contactEnvelope hab q * ‖B‖ := by
  let φ := contactEnvelope hab
  have hφ := contactEnvelope_smoothDensity hab
  let f := (placedPositivePulse S W hab φ hφ).op
  have hφ' : HasDerivAt φ (deriv φ q) q := ((hφ.1 1).differentiable (by decide) q).hasDerivAt
  have hd := hφ'.smul (carriedSwapLog_hasDerivAt S W hB hW')
  have hef : f = φ • carriedSwapLog S W := funext (placedPositivePulse_op S W hab φ hφ)
  rw [← hef] at hd
  have hfd : HasDerivAt f (deriv f q) q := hd.differentiableAt.hasDerivAt
  let J := transportSplit pose.tensor E.placed.symm
  let C := J.left.pull.restrictScalars ℝ
  have heq : (flightWindowPulse pose hab U).op = C ∘ f := by
    funext s
    rw [flightWindowPulse_carried pose hab U hU S hS W hW, frame_attach_eq_tensorPull, hef]
    rfl
  have hp := C.hasFDerivAt.comp_hasDerivAt q hfd
  rw [← heq] at hp
  rw [hp.deriv]
  exact (pullNorm J.left.toOperation _).trans (placedSwapPulse_deriv_norm S hS W hab φ hφ hB hW')

variable {F : Barrier} {s₀ : ℕ} {t : Schedule F d R s₀} {T : Ports E t}
variable {L : Route t} {P : Tape} {D : Receiver t L P} {Y : Engine E} {H : Harmonics} {δ : ℝ}
variable {Z : PortBank T} {U : Lines Y D} {counter : Spectrum U.other} {digit : ℕ → U.other.E}
variable {guide : t.Port → ℝ → ℕ → U.guides.E} {J : Registers Z U counter digit}

/-- The derivative of the scheduled sending pulse pays only for the
rotation inside the field and final relay guard. -/
theorem scheduledLaunchPulse_deriv_norm_of_transport (A : ScheduledFlightOpenings L J H δ guide)
    (pose : Frame E) (hR : 0 < R) (u : t.Port) {q : ℝ}
    (hq : q ∈ Icc (relayLaunchFirst t u) (portTime t u))
    (S : Unitary E.unsituated E.unsituated) (hS : Function.Involutive S)
    (W : ℝ → Unitary E.unsituated E.unsituated)
    (hW : ∀ s hs v, relativeLaunchGate (A.launch u s hs) Z (W s v) = W s (S v))
    (B : Op (Register (↥d.list × Fin (A.launch u q hq).n)))
    (hB : (relativeLaunchRotation (A.launch u q hq) Z B).adjoint =
      -relativeLaunchRotation (A.launch u q hq) Z B)
    (hd : HasDerivAt (fun s => unitaryOp (W s))
      (relativeLaunchRotation (A.launch u q hq) Z B * unitaryOp (W q)) q) :
    let φ := contactEnvelope (relayLaunch_margin t hR u).2
    ‖deriv (scheduledLaunchPulse A pose hR u).op q‖ ≤
      Real.pi * ‖deriv φ q‖ + 2 * Real.pi * φ q * (guard d R * ‖B‖) := by
  have hb := flightWindowPulse_deriv_norm pose (relayLaunch_margin t hR u).2
    (fun s hs => relativeLaunchGate (A.launch u s hs) Z) (fun _ _ => relativeFlightGate_involutive _ _ _ _)
    S hS W hW hB hd
  have hnorm := relativeLaunchRotation_norm (A.launch u q hq) Z J.total B
  have hφ := (contactEnvelope_smoothDensity (relayLaunch_margin t hR u).2).2.1 q
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm
    (mul_nonneg (by positivity : 0 ≤ (2 : ℝ) * Real.pi) hφ)))

/-- The derivative of the scheduled read pulse pays the cutoff times the
larger speed of the field and the whole-guide rotations. -/
theorem scheduledReadPulse_deriv_norm_of_transport (A : ScheduledFlightOpenings L J H δ guide)
    (pose : Frame E) (hR : 0 < R) (hm : ∀ q, 0 ≤ L.m q) (u : t.Port) {q : ℝ}
    (hq : q ∈ Icc (relayReadFirst L u) (L.recv u))
    (S : Unitary E.unsituated E.unsituated) (hS : Function.Involutive S)
    (W : ℝ → Unitary E.unsituated E.unsituated)
    (hW : ∀ s hs v, relativeReadGate J (A.activeGuide u s hs) (A.read u s hs) (W s v) = W s (S v))
    (B : Op (Register (↥d.list × Fin (A.read u q hq).n))) (G : ℕ → Op U.guides) {g : ℝ}
    (hg : 0 ≤ g) (hG : ∀ n, ‖G n‖ ≤ n * g)
    (hB : (relativeReadRotation (A.read u q hq) U B G).adjoint =
      -relativeReadRotation (A.read u q hq) U B G)
    (hd : HasDerivAt (fun s => unitaryOp (W s))
      (relativeReadRotation (A.read u q hq) U B G * unitaryOp (W q)) q) :
    let φ := contactEnvelope (relayRead_margin L hR hm u).2
    ‖deriv (scheduledReadPulse A pose hR hm u).op q‖ ≤
      Real.pi * ‖deriv φ q‖ + 2 * Real.pi * φ q * (guard d R * max ‖B‖ g) := by
  have hb := flightWindowPulse_deriv_norm pose (relayRead_margin L hR hm u).2
    (fun s hs => relativeReadGate J (A.activeGuide u s hs) (A.read u s hs))
    (fun _ _ => relativeFlightGate_involutive _ _ _ _) S hS W hW hB hd
  have hnorm := relativeReadRotation_norm (A.read u q hq) U B G hg hG
  have hφ := (contactEnvelope_smoothDensity (relayRead_margin L hR hm u).2).2.1 q
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm
    (mul_nonneg (by positivity : 0 ≤ (2 : ℝ) * Real.pi) hφ)))

end QG.Scalar.Records
