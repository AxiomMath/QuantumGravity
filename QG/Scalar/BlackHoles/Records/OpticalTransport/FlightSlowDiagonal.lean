import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightScheduleBudget

/-! Explicit scale factors for the relay and aperture variation on the slow diagonal. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Records
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Recognition Witness
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {E : Base x d R} {T : Ports E t}
variable {L : Route t} {P : Tape} {D : Receiver t L P} {Y : Engine E}
variable {H : Harmonics} {δ : ℝ}
variable {Z : PortBank T} {U : Lines Y D} {counter : Spectrum U.other} {digit : ℕ → U.other.E}
variable {guide : t.Port → ℝ → ℕ → U.guides.E} {J : Registers Z U counter digit}

theorem flightBasisMotionScale_le (hR : 1 ≤ R) :
    flightBasisMotionScale d R ≤ (d.δ + 2) / R := by
  have hr := zero_lt_one.trans_le hR
  have hwidth : R ≤ guideWidth d R := by
    unfold guideWidth
    conv_lhs => rw [← Real.rpow_one R]
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith only [d.positive.2.2.1.1])
  have hp : R ^ 2 ≤ R ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  have hmass : R / R ^ (5 / 2 : ℝ) ≤ 1 / R := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hr _) hr, one_mul, ← pow_two]
    exact hp
  have hguide : (guideWidth d R)⁻¹ ≤ 1 / R := by
    rw [← one_div]
    exact div_le_div_of_nonneg_left zero_le_one hr hwidth
  unfold flightBasisMotionScale gap
  rw [add_div, show (2 : ℝ) = 1 + 1 by norm_num, add_div]
  linarith only [hmass, hguide]

theorem relay_retiming_deriv_bound_scaled (L : Route t) (hR : 0 < R) (hm : ∀ q, 0 ≤ L.m q)
    {density : ℝ → ℝ} (hdiff : Differentiable ℝ density)
    (hdelay : L.delay = delayKernel density R)
    (hsmall : (2 * Real.log 6) *
      (massLevel d R s₀ * ((∫ s, ‖deriv density s‖) / R ^ (5/2 : ℝ))) ≤ 1) (q : ℝ) :
    ‖deriv (fun s => L.slit.G (L.m s) (4 * Lw d R)) q‖ ≤ 1 :=
  (relay_retiming_deriv_bound L hR hm q).trans
    ((mul_le_mul_of_nonneg_left (routeMean_deriv_norm_le_scaled L hR q hdiff hdelay)
      (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))).trans hsmall)

/-- Retain the finite slot count when bounding the slow-diagonal flight
contribution. The factor in front of the powers depends on the mesh,
the quadratic round bound and the one-body speed constant. -/
theorem scheduledFlightVariation_slow_bound (A : ScheduledFlightOpenings L J H δ guide) (pose : Frame E)
    (hR : 1 ≤ R) (hm : ∀ q, 0 ≤ L.m q)
    (hslow : ∀ q, ‖deriv (fun s => L.slit.G (L.m s) (4 * Lw d R)) q‖ ≤ 1)
    {B C : ℝ} (hC : 0 ≤ C) (hrounds : (t.rounds : ℝ) ≤ B * R^2)
    (launch : ∀ u,
      FlightWindowTransport (fun q h => relativeLaunchGate (A.launch u q h) Z)
        ((guard d R : ℝ) * (C * flightBasisMotionScale d R)))
    (read : ∀ u,
      FlightWindowTransport (fun q h => relativeReadGate J (A.activeGuide u q h) (A.read u q h))
        ((guard d R : ℝ) * (C * flightBasisMotionScale d R))) :
    let K := (d.list.card : ℝ) / d.δ
    let budget := (9 / 2) * flightSwitchCost +
      2 * (flightSwitchCost * (1 + 4 * K / τ₀ d) + 4 * Real.pi * C * (d.δ + 2))
    scheduledFlightVariation A pose (zero_lt_one.trans_le hR) hm ≤
      (B * K * budget) * R ^ (1 + 2 * d.ζ) * (1 + Real.log R)^6 := by
  dsimp only
  let K := (d.list.card : ℝ) / d.δ
  let switch := flightSwitchCost * (1 + 4 * K / τ₀ d)
  let motion := 4 * Real.pi * C * (d.δ + 2)
  let relay := (9 / 2) * flightSwitchCost
  let z := R ^ (2 * d.ζ)
  let p := 1 + Real.log R
  have hr := zero_lt_one.trans_le hR
  have hδ := d.positive.2.1
  have hζ := d.positive.2.2.1.1
  have hτ := thermalTau_pos d
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hf := flightSwitchCost_nonneg
  have hswitch : 0 ≤ switch := by dsimp only [switch]; positivity
  have hmotion : 0 ≤ motion := by dsimp only [motion]; positivity
  have hrelay : 0 ≤ relay := by dsimp only [relay]; positivity
  have hp : 1 ≤ p := by dsimp [p]; linarith only [Real.log_nonneg hR]
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hp2 : 1 ≤ p^2 := one_le_pow₀ hp
  have hp4 : p^2 ≤ p^4 := by
    rw [show p^4 = (p^2)^2 by ring, pow_two (p^2)]
    exact le_mul_of_one_le_right (sq_nonneg _) hp2
  have hz : 1 ≤ z := Real.one_le_rpow hR (by positivity)
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  have hRζ : R ^ d.ζ ≤ z :=
    Real.rpow_le_rpow_of_exponent_le hR (by linarith only [hζ])
  have hslot : (t.slots : ℝ) ≤ K * p^2 := by
    have hj : (jMax d R : ℝ) ≤ (Real.log R)^2 / d.δ :=
      Nat.floor_le (div_nonneg (sq_nonneg _) hδ.le)
    have hlog : (Real.log R)^2 ≤ p^2 :=
      pow_le_pow_left₀ (Real.log_nonneg hR) (by dsimp [p]; linarith) 2
    rw [thermalSlots_card t, Nat.cast_mul]
    calc
      _ ≤ (d.list.card : ℝ) * ((Real.log R)^2 / d.δ) := mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)
      _ = K * (Real.log R)^2 := by dsimp [K]; ring
      _ ≤ K * p^2 := mul_le_mul_of_nonneg_left hlog hK
  have hcap : (guard d R : ℝ) ≤ 2 * z := by
    unfold QG.Canonical.RelayBank.guard loan
    have h := Nat.ceil_lt_add_one (Real.rpow_nonneg hr.le (2 * d.ζ))
    change (↑⌈z⌉₊ : ℝ) ≤ 2 * z
    change (↑⌈z⌉₊ : ℝ) < z + 1 at h
    linarith only [h, hz]
  have hcount : ((t.slots * t.rounds : ℕ) : ℝ) ≤ (B * K) * R^2 * p^2 := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hslot hrounds (Nat.cast_nonneg _) (mul_nonneg hK (sq_nonneg _))).trans_eq (by ring)
  have hhop :
      (9 / 2) * flightSwitchCost * (R ^ d.ζ * (1 + Real.log R)^4 / R) ≤ relay * (z * p^4 / R) := by
    apply mul_le_mul_of_nonneg_left _ hrelay
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hRζ (by positivity)) hr.le
  have hswitch' : flightSwitchCost * (1 + 4 * (t.slots : ℝ) / τ₀ d) / R ≤ switch * (z * p^4 / R) := by
    calc
      _ ≤ flightSwitchCost * (1 + 4 * (K * p^2) / τ₀ d) / R := by gcongr
      _ ≤ switch * (p^2 / R) := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hr.le
        dsimp only [switch]
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hf
        linarith only [hp2, show (1 + 4*K/τ₀ d) * p^2 = p^2 + 4 * (K * p^2) / τ₀ d by ring]
      _ ≤ switch * (z * p^4 / R) := by
        apply mul_le_mul_of_nonneg_left _ hswitch
        apply div_le_div_of_nonneg_right _ hr.le
        exact hp4.trans (le_mul_of_one_le_left (by positivity) hz)
  have hmotion' : 2 * Real.pi * ((guard d R : ℝ) * (C * flightBasisMotionScale d R)) ≤
      motion * (z * p^4 / R) := by
    have hnon : 0 ≤ flightBasisMotionScale d R := by
      unfold flightBasisMotionScale gap guideWidth
      positivity
    calc
      _ ≤ 2 * Real.pi * ((2 * z) * (C * ((d.δ + 2) / R))) := by
        gcongr
        exact flightBasisMotionScale_le hR
      _ = motion * (z / R) := by dsimp only [motion]; ring
      _ ≤ motion * (z * p^4 / R) := by
        apply mul_le_mul_of_nonneg_left _ hmotion
        apply div_le_div_of_nonneg_right _ hr.le
        exact le_mul_of_one_le_right hz0 (hp2.trans hp4)
  have hbudget := scheduledFlightVariation_bound A pose hR hm hslow C launch read
  refine hbudget.trans ?_
  calc
    _ ≤ ((t.slots * t.rounds : ℕ) : ℝ) * ((relay + 2 * (switch + motion)) * (z * p^4 / R)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have h := add_le_add hhop (mul_le_mul_of_nonneg_left (add_le_add hswitch' hmotion') (by norm_num : (0 : ℝ) ≤ 2))
      exact h.trans_eq (by ring)
    _ ≤ ((B * K) * R^2 * p^2) * ((relay + 2 * (switch + motion)) * (z * p^4 / R)) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by
      rw [Real.rpow_add hr, Real.rpow_one]
      change _ = B * K * (relay + 2 * (switch + motion)) * (R * z) * p^6
      field_simp [hr.ne']

end QG.Scalar.Records
