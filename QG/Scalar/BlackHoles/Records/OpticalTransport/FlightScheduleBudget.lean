import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightScheduleVariation

/-! Add the actual relay, launch and receive variations over the finite calendar. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace QG.Scalar.Records
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Recognition Witness
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank

open private relaySlotWidth relaySlotWidth_pos from QG.Scalar.BlackHoles.Records.OpticalTransport.RelayChronology

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {E : Base x d R} {T : Ports E t}
variable {L : Route t} {P : Tape} {D : Receiver t L P} {Y : Engine E}
variable {H : Harmonics} {δ : ℝ}
variable {Z : PortBank T} {U : Lines Y D} {counter : Spectrum U.other} {digit : ℕ → U.other.E}
variable {guide : t.Port → ℝ → ℕ → U.guides.E} {J : Registers Z U counter digit}

/-- A motion of the installed axes transports the entire fixed exchange,
including the counter and all spectators. The derivative is required
only in the open calendar window. -/
structure FlightWindowTransport {a b : ℝ}
    (G : ∀ q ∈ Icc a b, Unitary E.unsituated E.unsituated) (speed : ℝ) where
  reference : Unitary E.unsituated E.unsituated
  fixed : Function.Involutive reference
  unitary : ℝ → Unitary E.unsituated E.unsituated
  intertwines : ∀ q h v, G q h (unitary q v) = unitary q (reference v)
  velocity : ∀ q ∈ Ioo a b, Op E.unsituated
  skew : ∀ q h, (velocity q h).adjoint = -velocity q h
  equation : ∀ q h, HasDerivAt (fun s => unitaryOp (unitary s))
    (velocity q h * unitaryOp (unitary q)) q
  cap : ∀ q h, ‖velocity q h‖ ≤ speed

/-- Integrate the transported positive logarithm across the actual window. -/
theorem FlightWindowTransport.variation {a b speed : ℝ} (pose : Frame E) (hab : a < b)
    {G : ∀ q ∈ Icc a b, Unitary E.unsituated E.unsituated}
    (hG : ∀ q h, Function.Involutive (G q h)) (M : FlightWindowTransport G speed) :
    Integrable (fun q => ‖deriv (flightWindowPulse pose hab G).op q‖) ∧
    (∫ q, ‖deriv (flightWindowPulse pose hab G).op q‖) ≤
      flightSwitchCost / (b - a) + 2 * Real.pi * speed := by
  have h := flightWindowPulse_deriv_integral_bound pose hab G
    (speed := speed) (fun q hq => by
      have hp := flightWindowPulse_deriv_norm pose hab G hG M.reference M.fixed M.unitary
        M.intertwines (M.skew q hq) (M.equation q hq)
      exact hp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (M.cap q hq)
        (mul_nonneg (by positivity) ((contactEnvelope_smoothDensity hab).2.1 q)))))
  simpa only [flightSwitchCost, mul_div_assoc] using h

/-- The manuscript's one-body motion scale, before multiplication by the
joint occupation cap. The constant in front can depend on the design. -/
def flightBasisMotionScale (d : Mesh) (R : ℝ) : ℝ :=
  gap d R + R / R ^ (5/2 : ℝ) + (guideWidth d R)⁻¹

/-- Count the actual finite port bank and all its relay transfers. -/
def scheduledFlightVariation (A : ScheduledFlightOpenings L J H δ guide) (pose : Frame E)
    (hR : 0 < R) (hm : ∀ q, 0 ≤ L.m q) : ℝ :=
  ∑ u : t.Port,
    ((∑ j : Fin (relays d R), ∫ q, ‖deriv (relayChain Z (relayLaunchFirst t)
      (fun v => (relayLaunch_margin t hR v).1) u j).op q‖) +
    (∫ q, ‖deriv (scheduledLaunchPulse A pose hR u).op q‖) +
    (∫ q, ‖deriv (scheduledReadPulse A pose hR hm u).op q‖))

/-- The release of the full relay chain is at least two guide widths
after the body tick. The ceiling contributes at most one relay. -/
theorem scheduledRelayChain_variation_rate (Z : PortBank T) (hR : 1 ≤ R) (u : t.Port) :
    (∑ j : Fin (relays d R), ∫ q, ‖deriv (relayChain Z (relayLaunchFirst t)
      (fun v => (relayLaunch_margin t (zero_lt_one.trans_le hR) v).1) u j).op q‖) ≤
      (9 / 2) * flightSwitchCost * (R ^ d.ζ * (1 + Real.log R)^4 / R) := by
  have hr := zero_lt_one.trans_le hR
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hr _
  have hspan : 2 * Lw d R ≤ relayLaunchFirst t u - t.date u := by
    unfold relayLaunchFirst portTime
    linarith only [min_le_left (2 * Lw d R) (relaySlotWidth t / 2)]
  let a := Lw d R * (1 + Real.log R)^2 / R
  have hway : R ≤ Lw d R := by
    conv_lhs => rw [← Real.rpow_one R]
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith [d.positive.2.2.1.1])
  have hlog := Real.log_nonneg hR
  have hsq : 1 ≤ (1 + Real.log R)^2 := by nlinarith only [hlog, sq_nonneg (Real.log R)]
  have ha : 1 ≤ a := (le_div_iff₀ hr).mpr (by
    rw [one_mul]
    exact hway.trans (le_mul_of_one_le_right hL.le hsq))
  have hN : (relays d R : ℝ) ≤ 3 * a := by
    unfold relays
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2 * Lw d R * (1 + Real.log R)^2 / R by positivity)
    have he : 2 * Lw d R * (1 + Real.log R)^2 / R = 2 * a := by dsimp [a]; ring
    rw [he] at h ⊢
    exact h.le.trans (by linarith only [ha])
  have hp := (scheduledRelayChain_variation Z hr u).2
  refine hp.trans ?_
  calc
    _ ≤ flightSwitchCost * (3 * a)^2 / (2 * Lw d R) := by
      apply div_le_div₀ (mul_nonneg flightSwitchCost_nonneg (sq_nonneg _)) ?_ (by positivity) hspan
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2) flightSwitchCost_nonneg
    _ = _ := by
      have he : Lw d R = R * R ^ d.ζ := by rw [Lw, Real.rpow_add hr, Real.rpow_one]
      dsimp only [a]
      rw [he]
      field_simp [hr.ne', (Real.rpow_pos_of_pos hr d.ζ).ne']
      ring

private theorem aperture_window_switch_rate (L : Route t) (hR : 1 ≤ R) (hm : ∀ q, 0 ≤ L.m q)
    (hslow : ∀ q, ‖deriv (fun s => L.slit.G (L.m s) (4 * Lw d R)) q‖ ≤ 1) (u : t.Port) :
    let C := flightSwitchCost * (1 + 4 * (t.slots : ℝ) / τ₀ d) / R
    flightSwitchCost / (portTime t u - relayLaunchFirst t u) ≤ C ∧
    flightSwitchCost / (L.recv u - relayReadFirst L u) ≤ C := by
  let w := min (Lw d R) (relaySlotWidth t / 4)
  have hr := zero_lt_one.trans_le hR
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hr _
  have hS := relaySlotWidth_pos t hr
  have hw : 0 < w := lt_min hL (by positivity)
  have hwidth := relay_aperture_window_width L hr hm hslow u
  have hRL : R ≤ Lw d R := by
    conv_lhs => rw [← Real.rpow_one R]
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith only [d.positive.2.2.1.1])
  have hcap : flightSwitchCost / w ≤ flightSwitchCost * (1 + 4 * (t.slots : ℝ) / τ₀ d) / R := by
    have hRcost : flightSwitchCost / (Lw d R) ≤ flightSwitchCost / R :=
      div_le_div_of_nonneg_left flightSwitchCost_nonneg hr hRL
    have hScost : flightSwitchCost / (relaySlotWidth t / 4) =
        flightSwitchCost * (4 * (t.slots : ℝ) / τ₀ d) / R := by
      have hs : 0 < (t.slots : ℝ) := Nat.cast_pos.mpr t.nonempty
      unfold relaySlotWidth
      field_simp [hs.ne', (thermalTau_pos d).ne', hr.ne']
    have htotal : flightSwitchCost * (1 + 4 * (t.slots : ℝ) / τ₀ d) / R =
        flightSwitchCost / R + flightSwitchCost * (4 * (t.slots : ℝ) / τ₀ d) / R := by ring
    dsimp only [w]
    rw [htotal, ← hScost]
    rcases le_total (Lw d R) (relaySlotWidth t / 4) with h | h
    · rw [min_eq_left h]
      exact hRcost.trans (le_add_of_nonneg_right (div_nonneg flightSwitchCost_nonneg (by positivity)))
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (div_nonneg flightSwitchCost_nonneg hr.le)
  exact ⟨(div_le_div_of_nonneg_left flightSwitchCost_nonneg hw hwidth.1).trans hcap,
    (div_le_div_of_nonneg_left flightSwitchCost_nonneg hw hwidth.2).trans hcap⟩

/-- Calendar total of actual relay, launch and read variation. This preserves
the catalogued relay exponent and counts exactly the finite contact bank. -/
theorem scheduledFlightVariation_bound (A : ScheduledFlightOpenings L J H δ guide) (pose : Frame E)
    (hR : 1 ≤ R) (hm : ∀ q, 0 ≤ L.m q)
    (hslow : ∀ q, ‖deriv (fun s => L.slit.G (L.m s) (4 * Lw d R)) q‖ ≤ 1)
    (C : ℝ)
    (launch : ∀ u,
      FlightWindowTransport (fun q h => relativeLaunchGate (A.launch u q h) Z)
        ((guard d R : ℝ) * (C * flightBasisMotionScale d R)))
    (read : ∀ u,
      FlightWindowTransport (fun q h => relativeReadGate J (A.activeGuide u q h) (A.read u q h))
        ((guard d R : ℝ) * (C * flightBasisMotionScale d R))) :
    let hr := zero_lt_one.trans_le hR
    let motion := (guard d R : ℝ) * (C * flightBasisMotionScale d R)
    let aperture := flightSwitchCost * (1 + 4 * (t.slots : ℝ) / τ₀ d) / R + 2 * Real.pi * motion
    let relay := (9 / 2) * flightSwitchCost * (R ^ d.ζ * (1 + Real.log R)^4 / R)
    scheduledFlightVariation A pose hr hm ≤ (t.slots * t.rounds : ℕ) * (relay + 2 * aperture) := by
  dsimp only
  let hr := zero_lt_one.trans_le hR
  let motion := (guard d R : ℝ) * (C * flightBasisMotionScale d R)
  let aperture := flightSwitchCost * (1 + 4 * (t.slots : ℝ) / τ₀ d) / R + 2 * Real.pi * motion
  let relay := (9 / 2) * flightSwitchCost * (R ^ d.ζ * (1 + Real.log R)^4 / R)
  calc
    _ ≤ ∑ _ : t.Port, (relay + 2 * aperture) := by
      unfold scheduledFlightVariation
      apply Finset.sum_le_sum
      intro u _
      have ht := aperture_window_switch_rate L hR hm hslow u
      have hl := ((launch u).variation pose (relayLaunch_margin t hr u).2
        (fun _ _ => relativeFlightGate_involutive _ _ _ _)).2
      have hr' := ((read u).variation pose (relayRead_margin L hr hm u).2
        (fun _ _ => relativeFlightGate_involutive _ _ _ _)).2
      have hL : (∫ q, ‖deriv (scheduledLaunchPulse A pose hr u).op q‖) ≤ aperture :=
        hl.trans (add_le_add ht.1 le_rfl)
      have hR' : (∫ q, ‖deriv (scheduledReadPulse A pose hr hm u).op q‖) ≤ aperture :=
        hr'.trans (add_le_add ht.2 le_rfl)
      have hs := scheduledRelayChain_variation_rate Z hR u
      exact (add_le_add (add_le_add hs hL) hR').trans_eq (by ring)
    _ = _ := by simp only [Schedule.Port, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, relay, aperture, motion]

end QG.Scalar.Records
