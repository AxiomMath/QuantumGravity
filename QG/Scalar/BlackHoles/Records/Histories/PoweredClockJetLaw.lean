import QG.Scalar.BlackHoles.Records.Histories.PoweredClockPrefixLaw
import QG.Scalar.BlackHoles.Records.Histories.PoweredInteriorPower

/-! Prefix discrepancy specialized to the derivatives of the installed
clock-history score. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.RecordTape
open ScalarModel.BH.Driven (Mesh Smooth massLevel Lw guideWidth guideKernel probabilityOf)
open Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J R : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ}
variable (r : Q.Settings) (a : Smooth Q.route)

/-- The numerical-law power uses the same path occupations, port prices,
retarded dates, and normalized guide as the clock-history power. -/
def classicalLatePower (u : ℝ) : ℝ :=
  ∑ l, shiftedPaymentKernel Q a l u * classicalPowerPortPayment Q l

private theorem powerShiftedKernel_contDiff (l : Q.timing.Port) (n : ℕ) :
    ContDiff ℝ n (shiftedPaymentKernel Q a l) := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  unfold shiftedPaymentKernel Canonical.BH.Driven.K
  exact (((guideKernel_contDiff Q.route l hR n).mul
    ((a.edges.2.1 n).comp (contDiff_id.div_const _))).div_const _).comp
    (contDiff_id.sub contDiff_const)

private theorem powerWeightedJet_as_sum (p : Q.timing.Port → ℝ) (n : ℕ) (u : ℝ) :
    iteratedDeriv n (fun u => ∑ l, shiftedPaymentKernel Q a l u * p l) u =
      ∑ l, iteratedDeriv n (shiftedPaymentKernel Q a l) u * p l := by
  have he : (fun u => ∑ l, shiftedPaymentKernel Q a l u * p l) =
      ∑ l, fun u => shiftedPaymentKernel Q a l u * p l := by
    funext u
    simp only [Finset.sum_apply]
  rw [he, iteratedDeriv_sum (fun l _ =>
    ((powerShiftedKernel_contDiff a l n).mul contDiff_const).contDiffAt)]
  exact Finset.sum_congr rfl fun l _ => iteratedDeriv_mul_const_field _ _

/-- The prefix for the unshifted observation date contains the support of
every temporal jet. One discrepancy thus controls all of the jet tests. -/
theorem clockHistoryLatePower_classical_jet_error (n : ℕ) (u : ℝ)
    (hm : poweredDatePrefix Q.timing u ≤ Q.timing.slots * Q.timing.rounds)
    {G : ℝ} (hG₀ : 0 ≤ G) (hG : ∀ l, |iteratedDeriv n (shiftedPaymentKernel Q a l) u| ≤ G) :
    |iteratedDeriv n (clockHistoryLatePower Q r a) u - iteratedDeriv n (classicalLatePower a) u| ≤
      G * massLevel d R Q.start * matrixHistoryDiscrepancy Q.timing r (poweredClockDensity Q)
        (poweredDatePrefix Q.timing u) 0 := by
  unfold clockHistoryLatePower weightedHistoryPayment classicalLatePower
  rw [powerWeightedJet_as_sum, powerWeightedJet_as_sum, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact poweredClockPayment_weighted_error Q r hm
    (fun l => iteratedDeriv n (shiftedPaymentKernel Q a l) u)
    (fun l hl => shiftedPaymentJet_zero_of_suffix a l u n hl) hG₀ hG

/-- Quantitative dial-average specialization at every derivative order,
including the first two orders in the exterior calculation. -/
theorem clockHistoryLatePower_classical_jet_bound (n : ℕ) (u : ℝ) (Dχ : ℕ → ℝ)
    (hm : poweredDatePrefix Q.timing u ≤ Q.timing.slots * Q.timing.rounds)
    (hprice : ∀ l, 2 ≤ guideWidth d R * ScalarModel.BH.Driven.price Q.timing l)
    (hwidth : guideWidth d R ≤ Lw d R) (hg : ∀ p, 0 ≤ Q.route.g p) (hg₀ : 0 < Q.route.g 0)
    (hχ : ∀ j s, |iteratedDeriv j a.χ s| ≤ Dχ j) :
    |iteratedDeriv n (clockHistoryLatePower Q r a) u - iteratedDeriv n (classicalLatePower a) u| ≤
      (64 * (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * (2 : ℝ) ^ j * Dχ (n-j)) /
        guideWidth d R ^ (n+1)) * massLevel d R Q.start *
        matrixHistoryDiscrepancy Q.timing r (poweredClockDensity Q) (poweredDatePrefix Q.timing u) 0 := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have hW : 0 < guideWidth d R := Real.rpow_pos_of_pos hR _
  have hD (j : ℕ) : 0 ≤ Dχ j := (abs_nonneg _).trans (hχ j 0)
  exact clockHistoryLatePower_classical_jet_error r a n u hm (by
    positivity [Finset.sum_nonneg fun j (_ : j ∈ Finset.range (n+1)) =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg (n.choose j)) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j))
        (hD (n-j))])
    (fun l => shiftedPaymentKernel_jet_abs_le a l u n Dχ (hprice l) hwidth hg hg₀ hχ)

/-- Freeze each chronological slot at its reference round. The positive-order
classical calendar estimate separates the payment approximation, chronological
motion, and the signed lattice sum of the frozen term. -/
theorem classicalLatePower_jet_calendar_bound (r₀ : Fin Q.timing.rounds) (n : ℕ) (u : ℝ)
    (P E V : Fin Q.timing.slots → ℝ) (hE : ∀ j, 0 ≤ E j) (hV : ∀ j, 0 ≤ V j)
    {U₀ U₁ Z : ℝ}
    (hpay : ∀ (r : Fin Q.timing.rounds) (j : Fin Q.timing.slots),
      |classicalPowerPortPayment Q (thermalRoundPort Q.timing r j) - P j| ≤
        E j + V j * |(r.val : ℝ) - (r₀.val : ℝ)|)
    (habs : ∀ j : Fin Q.timing.slots, (∑ r : Fin Q.timing.rounds,
      |iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r j)) u|) ≤ U₀)
    (hmoment : ∀ j : Fin Q.timing.slots, (∑ r : Fin Q.timing.rounds,
      |(r.val : ℝ) - (r₀.val : ℝ)| *
        |iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r j)) u|) ≤ U₁)
    (hlattice : ∀ j : Fin Q.timing.slots, |∑ r : Fin Q.timing.rounds,
      iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r j)) u| ≤ Z) :
    |iteratedDeriv n (classicalLatePower a) u| ≤
      (∑ j, E j) * U₀ + (∑ j, V j) * U₁ + (∑ j, |P j|) * Z := by
  let K (r : Fin Q.timing.rounds) (j : Fin Q.timing.slots) :=
    iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r j)) u
  let T (r : Fin Q.timing.rounds) (j : Fin Q.timing.slots) :=
    classicalPowerPortPayment Q (thermalRoundPort Q.timing r j)
  let Δ (r : Fin Q.timing.rounds) := |(r.val : ℝ) - (r₀.val : ℝ)|
  unfold classicalLatePower
  rw [powerWeightedJet_as_sum, powerPorts_sum_by_slot Q.timing]
  change |∑ j, ∑ r, K r j * T r j| ≤ _
  have hsplit (j : Fin Q.timing.slots) : (∑ r, K r j * T r j) =
      (∑ r, (T r j - P j) * K r j) + P j * ∑ r, K r j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hslot (j : Fin Q.timing.slots) : |∑ r, K r j * T r j| ≤ E j * U₀ + V j * U₁ + |P j| * Z := by
    rw [hsplit]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hlattice j) (abs_nonneg _))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ r, (E j * |K r j| + V j * (Δ r * |K r j|)) := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_right (hpay r j) (abs_nonneg _)).trans_eq ?_
        change (E j + V j * Δ r) * |K r j| = _
        ring
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left (habs j) (hE j))
          (mul_le_mul_of_nonneg_left (hmoment j) (hV j))
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hslot j).trans_eq (by
    simp only [Finset.sum_add_distrib, Finset.sum_mul]))

/-- Numerical expectation of the normalized mass at a fixed prefix. -/
def classicalPowerPrefixMass (Q : Plan M A i h d ε C δ) (m : ℕ) : ℝ :=
  ∑ π, ScalarModel.BH.Driven.probability Q.timing π *
    (massLevel d R (ScalarModel.BH.Driven.prior Q.timing π m) / R)

/-- The numerical mean loses exactly the port payments lying between the
prefix boundaries. The normalization uses the same physical radius. -/
theorem classicalPowerPrefixMass_loss (Q : Plan M A i h d ε C δ) {m n : ℕ}
    (hmn : m ≤ n) (hn : n ≤ Q.timing.slots * Q.timing.rounds) :
    classicalPowerPrefixMass Q m - classicalPowerPrefixMass Q n =
      (∑ l : Q.timing.Port, if m ≤ l.val ∧ l.val < n then classicalPowerPortPayment Q l else 0) / R := by
  let p (π : ScalarModel.BH.Driven.Path Q.timing) := ScalarModel.BH.Driven.probability Q.timing π
  let P (π : ScalarModel.BH.Driven.Path Q.timing) (l : Q.timing.Port) :=
    ScalarModel.BH.Driven.price Q.timing l * ((π l).val : ℝ)
  let M (π : ScalarModel.BH.Driven.Path Q.timing) (m : ℕ) :=
    massLevel d R (ScalarModel.BH.Driven.prior Q.timing π m)
  have hpoint (π : ScalarModel.BH.Driven.Path Q.timing) (hπ : p π ≠ 0) :
      M π m - M π n = ∑ l : Q.timing.Port, if m ≤ l.val ∧ l.val < n then P π l else 0 := by
    have hm := prefixPayment_balance Q.timing π hπ (hmn.trans hn)
    have hn' := prefixPayment_balance Q.timing π hπ hn
    have he : M π m - M π n = prefixPayment Q.timing n (fun l => (π l).val) -
        prefixPayment Q.timing m (fun l => (π l).val) := by
      dsimp only [M]
      linarith only [hm, hn']
    rw [he, prefixPayment, prefixPayment, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l.val < m
    · simp only [hl, hl.trans_le hmn, ite_true, sub_self, Nat.not_le.mpr hl, false_and, ite_false]
    · simp only [hl, ite_false, sub_zero, Nat.le_of_not_lt hl, true_and, P]
  unfold classicalPowerPrefixMass
  change (∑ π, p π * (M π m / R)) - (∑ π, p π * (M π n / R)) = _
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub, ← sub_div, ← mul_div_assoc, ← Finset.sum_div]
  apply congrArg (· / R)
  have he (π : ScalarModel.BH.Driven.Path Q.timing) : p π * (M π m - M π n) =
      ∑ l : Q.timing.Port, if m ≤ l.val ∧ l.val < n then P π l * p π else 0 := by
    by_cases hπ : p π = 0
    · simp only [hπ, zero_mul, mul_zero, ite_self, Finset.sum_const_zero]
    · rw [hpoint π hπ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : m ≤ l.val ∧ l.val < n
      · simp only [ite_eq_left hl, mul_comm]
      · simp only [ite_eq_right hl, mul_zero]
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : m ≤ l.val ∧ l.val < n
  · simp only [ite_eq_left hl, classicalPowerPortPayment, P, p]
  · simp only [ite_eq_right hl, Finset.sum_const_zero]

/-- The thermal payment evaluated at the actual incoming mass, clipped at
one positive floor before taking the numerical expectation. -/
def classicalThermalPortPayment (Q : Plan M A i h d ε C δ) (floor : ℝ) (l : Q.timing.Port) : ℝ :=
  ∑ π, ScalarModel.BH.Driven.probability Q.timing π * frozenPowerPayment Q.timing
    (max floor (massLevel d R (ScalarModel.BH.Driven.prior Q.timing π l.val) / R)) l

/-- For the same slot at two ordered rounds, the clipped thermal mean
moves by at most the slot modulus times the actual expected mass loss.
Clipping preserves monotonicity and cannot increase the displacement. -/
theorem classicalThermalPortPayment_motion (Q : Plan M A i h d ε C δ)
    (floor L : ℝ) (hL : 0 ≤ L) (r s : Fin Q.timing.rounds) (hrs : r.val ≤ s.val)
    (j : Fin Q.timing.slots)
    (hLip : ∀ x y, floor ≤ x → floor ≤ y →
      |frozenThermalContact Q.timing x (thermalRoundPort Q.timing r j) -
        frozenThermalContact Q.timing y (thermalRoundPort Q.timing r j)| ≤ L * |x-y|) :
    |classicalThermalPortPayment Q floor (thermalRoundPort Q.timing r j) -
      classicalThermalPortPayment Q floor (thermalRoundPort Q.timing s j)| ≤
      L / R * (classicalPowerPrefixMass Q (thermalRoundPort Q.timing r j).val -
        classicalPowerPrefixMass Q (thermalRoundPort Q.timing s j).val) := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  let l := thermalRoundPort Q.timing r j
  let l' := thermalRoundPort Q.timing s j
  let p (π : ScalarModel.BH.Driven.Path Q.timing) := ScalarModel.BH.Driven.probability Q.timing π
  let X (π : ScalarModel.BH.Driven.Path Q.timing) (m : ℕ) :=
    massLevel d R (ScalarModel.BH.Driven.prior Q.timing π m) / R
  have hm : l.val ≤ l'.val := by
    simp only [l, l', thermalRoundPort_val]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hrs) _
  have hmass (π : ScalarModel.BH.Driven.Path Q.timing) : X π l'.val ≤ X π l.val := by
    apply div_le_div_of_nonneg_right _ hR.le
    apply mul_le_mul_of_nonneg_right _ (div_nonneg d.positive.2.1.le hR.le)
    exact Nat.cast_le.mpr (prior_antitone Q.timing π hm)
  have hcast (y : ℝ) : frozenPowerPayment Q.timing y l' = frozenPowerPayment Q.timing y l := by
    simp only [l, l', frozenPowerPayment, frozenThermalContact, ScalarModel.BH.Driven.Schedule.freq,
      ScalarModel.BH.Driven.Schedule.lineAt, thermalRoundPort_index]
  have hb (π : ScalarModel.BH.Driven.Path Q.timing) :
      |frozenPowerPayment Q.timing (max floor (X π l.val)) l -
        frozenPowerPayment Q.timing (max floor (X π l'.val)) l'| ≤
        L / R * (X π l.val - X π l'.val) := by
    have hx := hmass π
    have he := hLip (max floor (X π l.val)) (max floor (X π l'.val))
      (le_max_left _ _) (le_max_left _ _)
    rw [abs_of_nonneg (sub_nonneg.mpr (max_le_max le_rfl hx))] at he
    have hh : max floor (X π l.val) - max floor (X π l'.val) ≤ X π l.val - X π l'.val := by
      by_cases hr : X π l.val ≤ floor
      · rw [max_eq_left hr, max_eq_left (hx.trans hr), sub_self]
        exact sub_nonneg.mpr hx
      · rw [max_eq_right (le_of_not_ge hr)]
        exact sub_le_sub_left (le_max_right _ _) _
    rw [hcast, frozenPowerPayment, frozenPowerPayment, ← sub_div, neg_sub_neg, abs_div,
      abs_sub_comm, abs_of_pos hR, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_left hh hL)) hR.le
  unfold classicalThermalPortPayment classicalPowerPrefixMass
  change |(∑ π, p π * frozenPowerPayment Q.timing (max floor (X π l.val)) l) -
      ∑ π, p π * frozenPowerPayment Q.timing (max floor (X π l'.val)) l'| ≤
    L / R * ((∑ π, p π * X π l.val) - ∑ π, p π * X π l'.val)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
  have hp := path_probability_nonneg Q.timing hR π
  rw [← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg hp, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb π) hp

/-- Freeze each chronological slot at its reference round. The positive-order
classical calendar estimate uses only contact bounds at nonzero derivative
weights. -/
theorem classicalLatePower_active_jet_calendar_bound (r₀ : Fin Q.timing.rounds) (n : ℕ) (u : ℝ)
    (P E V : Fin Q.timing.slots → ℝ) (hE : ∀ j, 0 ≤ E j) (hV : ∀ j, 0 ≤ V j)
    {U₀ U₁ Z : ℝ}
    (hpay : ∀ (r : Fin Q.timing.rounds) (j : Fin Q.timing.slots),
      iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r j)) u ≠ 0 →
      |classicalPowerPortPayment Q (thermalRoundPort Q.timing r j) - P j| ≤
        E j + V j * |(r.val : ℝ) - (r₀.val : ℝ)|)
    (habs : ∀ j : Fin Q.timing.slots, (∑ r : Fin Q.timing.rounds,
      |iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r j)) u|) ≤ U₀)
    (hmoment : ∀ j : Fin Q.timing.slots, (∑ r : Fin Q.timing.rounds,
      |(r.val : ℝ) - (r₀.val : ℝ)| *
        |iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r j)) u|) ≤ U₁)
    (hlattice : ∀ j : Fin Q.timing.slots, |∑ r : Fin Q.timing.rounds,
      iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r j)) u| ≤ Z) :
    |iteratedDeriv n (classicalLatePower a) u| ≤
      (∑ j, E j) * U₀ + (∑ j, V j) * U₁ + (∑ j, |P j|) * Z := by
  let K (r : Fin Q.timing.rounds) (j : Fin Q.timing.slots) :=
    iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r j)) u
  let T (r : Fin Q.timing.rounds) (j : Fin Q.timing.slots) :=
    classicalPowerPortPayment Q (thermalRoundPort Q.timing r j)
  let Δ (r : Fin Q.timing.rounds) := |(r.val : ℝ) - (r₀.val : ℝ)|
  unfold classicalLatePower
  rw [powerWeightedJet_as_sum, powerPorts_sum_by_slot Q.timing]
  change |∑ j, ∑ r, K r j * T r j| ≤ _
  have hsplit (j : Fin Q.timing.slots) : (∑ r, K r j * T r j) =
      (∑ r, (T r j - P j) * K r j) + P j * ∑ r, K r j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hslot (j : Fin Q.timing.slots) : |∑ r, K r j * T r j| ≤ E j * U₀ + V j * U₁ + |P j| * Z := by
    rw [hsplit]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hlattice j) (abs_nonneg _))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ r, (E j * |K r j| + V j * (Δ r * |K r j|)) := by
        refine Finset.sum_le_sum fun r _ => ?_
        by_cases hz : K r j = 0
        · simp only [hz, mul_zero, abs_zero, add_zero, le_refl]
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_right (hpay r j hz) (abs_nonneg _)).trans_eq ?_
        change (E j + V j * Δ r) * |K r j| = _
        ring
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left (habs j) (hE j))
          (mul_le_mul_of_nonneg_left (hmoment j) (hV j))
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hslot j).trans_eq (by
    simp only [Finset.sum_add_distrib, Finset.sum_mul]))


/-- The absolute lattice mass, its first moment and Poisson cancellation
give the common positive-order power scale. The constants (E_0,V_0,P_0)
bound the slot envelopes for contact approximation, mean motion and the
frozen mean. -/
theorem classicalLatePower_jet_rate_of_calendar (r₀ : Fin Q.timing.rounds)
    (n : ℕ) (u : ℝ) (P E V : Fin Q.timing.slots → ℝ)
    (hE : ∀ j, 0 ≤ E j) (hV : ∀ j, 0 ≤ V j)
    (hpay : ∀ (r : Fin Q.timing.rounds) (j : Fin Q.timing.slots),
      iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r j)) u ≠ 0 →
      |classicalPowerPortPayment Q (thermalRoundPort Q.timing r j) - P j| ≤
        E j + V j * |(r.val : ℝ) - (r₀.val : ℝ)|)
    {τ W E₀ V₀ P₀ A₀ A₁ Z : ℝ} (hτ : 0 < τ) (hW : R ≤ W)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hZ : 0 ≤ Z)
    (hEs : (∑ j, E j) ≤ E₀ / R ^ 3)
    (hVs : (∑ j, V j) ≤ V₀ / R ^ 3)
    (hPs : (∑ j, |P j|) ≤ P₀ / R)
    (habs : ∀ j : Fin Q.timing.slots, (∑ r : Fin Q.timing.rounds,
      |iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r j)) u|) ≤
        A₀ / (τ * R * W ^ n))
    (hmoment : ∀ j : Fin Q.timing.slots, (∑ r : Fin Q.timing.rounds,
      |(r.val : ℝ) - (r₀.val : ℝ)| *
        |iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r j)) u|) ≤
        A₁ * W / ((τ * R) ^ 2 * W ^ n))
    (hlattice : ∀ j : Fin Q.timing.slots, |∑ r : Fin Q.timing.rounds,
      iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r j)) u| ≤
        Z / (τ * R ^ 3 * W ^ n)) :
    |iteratedDeriv n (classicalLatePower a) u| ≤
      (E₀ * A₀ / τ + V₀ * A₁ / τ ^ 2 + P₀ * Z / τ) * W / (R ^ 5 * W ^ n) := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have hW₀ : 0 < W := hR.trans_le hW
  have hE₀ : 0 ≤ E₀ := by
    simpa only [zero_mul] using (le_div_iff₀ (pow_pos hR 3)).mp
      ((Finset.sum_nonneg fun j _ => hE j).trans hEs)
  have hP₀ : 0 ≤ P₀ := by
    simpa only [zero_mul] using (le_div_iff₀ hR).mp
      ((Finset.sum_nonneg fun j _ => abs_nonneg (P j)).trans hPs)
  have h₀ : (E₀ / R ^ 3) * (A₀ / (τ * R * W ^ n)) ≤
      (E₀ * A₀ / τ) * W / (R ^ 5 * W ^ n) := by
    calc
      _ = (E₀ * A₀ / τ) * R / (R ^ 5 * W ^ n) := by field_simp
      _ ≤ _ := by gcongr
  have h₁ : (V₀ / R ^ 3) * (A₁ * W / ((τ * R) ^ 2 * W ^ n)) =
      (V₀ * A₁ / τ ^ 2) * W / (R ^ 5 * W ^ n) := by field_simp
  have h₂ : (P₀ / R) * (Z / (τ * R ^ 3 * W ^ n)) ≤
      (P₀ * Z / τ) * W / (R ^ 5 * W ^ n) := by
    calc
      _ = (P₀ * Z / τ) * R / (R ^ 5 * W ^ n) := by field_simp
      _ ≤ _ := by gcongr
  apply (classicalLatePower_active_jet_calendar_bound a r₀ n u P E V hE hV
    hpay habs hmoment hlattice).trans
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hEs (by positivity))
    (mul_le_mul_of_nonneg_right hVs (by positivity)))
    (mul_le_mul_of_nonneg_right hPs (by positivity))).trans ?_
  rw [add_mul, add_mul, add_div, add_div]
  exact add_le_add (add_le_add h₀ h₁.le) h₂

end QG.Scalar.Records
