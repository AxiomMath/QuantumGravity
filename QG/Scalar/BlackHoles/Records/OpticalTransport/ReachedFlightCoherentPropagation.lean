import QG.Scalar.BlackHoles.Records.OpticalTransport.ReachedFlightCalendar
import QG.Scalar.BlackHoles.Records.OpticalTransport.MountedFlightPropagation

/-! Propagation with a single residual budget for each physical coherent state. -/

noncomputable section

set_option maxHeartbeats 1200000

open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank

open private one_add_pow_pred_le_exp twice_guard_le from QG.Scalar.BlackHoles.Records.OpticalTransport.OccupiedBeltForcing

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t}
variable {E : Base x d R} {T : Ports E t} {Tape₀ : Tape} {D₀ : Receiver t L Tape₀}
variable {Y : Engine E} {Z : PortBank T} {U : Lines Y D₀} {counter : Spectrum U.other}
variable {digit : ℕ → U.other.E} {guide : t.Port → ℝ → ℕ → U.guides.E}
variable {J : Registers Z U counter digit} {H : Harmonics} {δ : ℝ}

section Propagation

variable {α : Type} [Fintype α]

/-- A placed comparison on one calendar cell. The bound is on its coherent
residual vector. The common amplitude factor can be the norm of the
initial coefficient vector in a guarded unitary comparison. -/
structure ReachedFlightCellComparison (Y : Engine E) (g : α → Pulse E.kit.H)
    (a b : ℝ) (n : ℕ) (incoming outgoing : Y.H.E)
    (amplitude bulk : ℝ) (exchange : α → ℝ) where
  column : ℝ → Y.H.E
  velocity : ℝ → Y.H.E
  energy : ℝ → Y.H.E
  first : column (flightWindowDate g a b n) = incoming
  last : column (flightWindowDate g a b (n + 1)) = outgoing
  derivative : ∀ q ∈ Icc (flightWindowDate g a b n) (flightWindowDate g a b (n + 1)),
    HasDerivAt column (velocity q) q
  graph : ∀ q ∈ Icc (flightWindowDate g a b n) (flightWindowDate g a b (n + 1)),
    Graph Y.total.operator (column q) (energy q)
  integrable : IntervalIntegrable (fun q => Complex.I • velocity q - energy q) volume
    (flightWindowDate g a b n) (flightWindowDate g a b (n + 1))
  residual : ∀ q ∈ Icc (flightWindowDate g a b n) (flightWindowDate g a b (n + 1)),
    ‖Complex.I • velocity q - energy q‖ ≤
      (bulk + ∑ i ∈ flightWindowActive g a b n, exchange i * (g i).shape q) * amplitude

private theorem flightEnvelope_mass_between (g : Pulse E.kit.H) {a b : ℝ} (h : g.window a b) :
    (∫ q in a..b, g.shape q) = 1 := by
  have hs := (subset_tsupport g.shape).trans (g.envelope.2.2.2.trans
    (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc h.1 h.2)))
  rw [intervalIntegral.integral_eq_integral_of_support_subset hs, g.envelope.2.2.1]

/-- Compose the exact autonomous steps in date order. The length is charged
once to the bulk residual and each whole pulse envelope is charged once. -/
theorem reachedFlightCoherent_between (Y : Engine E) (g : α → Pulse E.kit.H) {a b : ℝ}
    (hab : a ≤ b) (hwindow : ∀ i, (g i).window a b)
    (ordinary : ℕ → Y.H.E) (input : Y.H.E) (amplitude bulk : ℝ) (exchange : α → ℝ)
    (hcell : ∀ n < flightWindowCells g a b, ReachedFlightCellComparison Y g a b n
      (ordinary n) (ordinary (n + 1)) amplitude bulk exchange) :
    ‖Y.evolution (b - a) input - ordinary (flightWindowCells g a b)‖ ≤
      ‖input - ordinary 0‖ + ((b - a) * bulk + ∑ i, exchange i) * amplitude := by
  let dates := flightWindowDate g a b
  let N := flightWindowCells g a b
  let budget := fun q => (bulk + ∑ i, exchange i * (g i).shape q) * amplitude
  have hc (i : α) : Continuous ((g i).shape) := ((g i).envelope.1 0).continuous
  have hbudget : Continuous budget :=
    (continuous_const.add (continuous_finsetSum _ fun i _ => continuous_const.mul (hc i))).mul continuous_const
  have hs : ∀ n < N, ‖Y.evolution (dates (n + 1) - dates n) (ordinary n) - ordinary (n + 1)‖ ≤
      ∫ q in dates n..dates (n + 1), budget q := by
    intro n hn
    let C := hcell n hn
    have hlt := flightWindowDate_adjacent g hn
    have hstep := autonomous_residual_between Y hlt.le (ordinary n) C.derivative C.graph
      (fun _ _ => rfl) C.integrable
    rw [C.first, C.last, sub_self, norm_zero, zero_add] at hstep
    refine hstep.trans (intervalIntegral.integral_mono_on hlt.le C.integrable.norm
      (hbudget.intervalIntegrable _ _) fun q hq => ?_)
    have hqsum : (∑ i ∈ flightWindowActive g a b n, exchange i * (g i).shape q) =
        ∑ i, exchange i * (g i).shape q := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      simp only [flightWindow_inactive_shape g hab hn hq i hi, mul_zero]
    simpa only [budget, hqsum] using C.residual q hq
  have hchain := autonomous_mountedChain_comparison Y N dates ordinary
    (fun n => ∫ q in dates n..dates (n + 1), budget q) input hs
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hbudget.intervalIntegrable _ _)] at hchain
  have hfirst : dates 0 = a := flightWindowDate_first g hab
  have hlast : dates N = b := flightWindowDate_last g hab
  rw [hfirst, hlast] at hchain
  refine hchain.trans_eq ?_
  congr 1
  unfold budget
  rw [intervalIntegral.integral_mul_const]
  congr 1
  have hsum : IntervalIntegrable (fun q => ∑ i, exchange i * (g i).shape q) volume a b :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul (hc i)).intervalIntegrable _ _
  have hpiece (i : α) (_ : i ∈ Finset.univ) :
      IntervalIntegrable (fun q => exchange i * (g i).shape q) volume a b :=
    (continuous_const.mul (hc i)).intervalIntegrable _ _
  have hmass (i : α) : (∫ q in a..b, (g i).shape q) = 1 :=
    flightEnvelope_mass_between (g i) (hwindow i)
  rw [intervalIntegral.integral_add intervalIntegrable_const hsum,
    intervalIntegral.integral_const, intervalIntegral.integral_finsetSum hpiece]
  simp only [smul_eq_mul, intervalIntegral.integral_const_mul, hmass, mul_one]

end Propagation

/-- The geometric defect costs at most one linear occupation factor when
the one-body synthesis error times the literal cap is at most one. -/
theorem reachedFlight_geometric_payment (d : Mesh) {R ε ρ : ℝ} (hR : 1 ≤ R)
    (hε : 0 ≤ ε) (hρ : 0 ≤ ρ) {N : ℕ} (hN : N ≤ 2 * guard d R)
    (hsmall : (N : ℝ) * ε ≤ 1) :
    (N : ℝ) * (1 + ε) ^ (N - 1) * ρ ≤ (4 * Real.exp 1) * R * ρ := by
  have hcap := (Nat.cast_le.mpr hN).trans (twice_guard_le d hR)
  have hpow := one_add_pow_pred_le_exp hε N hsmall
  calc
    _ ≤ (4 * R) * Real.exp 1 * ρ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hcap hpow (by positivity) (by positivity)) hρ
    _ = _ := by ring

/-- The full scheduled comparison spends polynomial time and polynomially
many normalized envelope masses, with no dependence on the number of
coherent expansion terms. -/
theorem reachedFlightCoherent_whole (Y : Engine E) (A : ScheduledFlightOpenings L J H δ guide)
    (pose : Frame E) (hR : 1 ≤ R) (hm : ∀ q, 0 ≤ L.m q) {B : ℝ}
    (hB : 0 ≤ B) (hrounds : (t.rounds : ℝ) ≤ B * R ^ 2)
    (ordinary : ℕ → Y.H.E) (input : Y.H.E) (amplitude bulk : ℝ)
    (exchange : ReachedFlightStage t → ℝ) {η : ℝ}
    (hamp : 0 ≤ amplitude) (hη : 0 ≤ η) (hbulk : bulk ≤ η)
    (hexchange : ∀ i, exchange i ≤ η) :
    let a := reachedFlightStart R
    let b := relayReturnFirst t
    let g := reachedFlightPulse A pose (zero_lt_one.trans_le hR) hm
    let N := flightWindowCells g a b
    (∀ n < N, ReachedFlightCellComparison Y g a b n
      (ordinary n) (ordinary (n + 1)) amplitude bulk exchange) →
    ‖Y.evolution (b - a) input - ordinary N‖ ≤
      ‖input - ordinary 0‖ +
        ((τ₀ d * B + 9 + 11 * ((d.list.card : ℝ) / d.δ) * B) * R ^ 7 * η) * amplitude := by
  dsimp only
  intro hcell
  have hr := zero_lt_one.trans_le hR
  let a := reachedFlightStart R
  let b := relayReturnFirst t
  let g := reachedFlightPulse A pose hr hm
  have hab := reachedFlight_start_le_end t hr
  have hsum : (∑ i, exchange i) ≤ (11 * ((d.list.card : ℝ) / d.δ) * B * R ^ 7) * η := calc
    _ ≤ ∑ _ : ReachedFlightStage t, η := Finset.sum_le_sum fun i _ => hexchange i
    _ = (Fintype.card (ReachedFlightStage t) : ℝ) * η := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (reachedFlightStage_card_le t hR hB hrounds) hη
  have hbulk' : (b - a) * bulk ≤ ((τ₀ d * B + 9) * R ^ 7) * η := by
    have hτ := thermalTau_pos d
    have hpow : R ^ 3 ≤ R ^ 7 := pow_le_pow_right₀ hR (by decide : 3 ≤ 7)
    have hspan := (reachedFlight_span_le t hR hrounds).trans
      (mul_le_mul_of_nonneg_left hpow (show 0 ≤ τ₀ d * B + 9 from by positivity))
    exact (mul_le_mul_of_nonneg_left hbulk (sub_nonneg.mpr hab)).trans
      (mul_le_mul_of_nonneg_right hspan hη)
  refine (reachedFlightCoherent_between Y g hab
    (reachedFlightPulse_whole_window A pose hr hm) ordinary input amplitude bulk exchange hcell).trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ hamp
  exact (add_le_add hbulk' hsum).trans_eq (by ring)

end QG.Scalar.Records
