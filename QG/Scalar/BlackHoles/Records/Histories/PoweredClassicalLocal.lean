import QG.Scalar.BlackHoles.Records.Histories.PoweredClockJetLaw
import QG.Scalar.BlackHoles.Records.Histories.PoweredClockPrefixLaw
import QG.Scalar.BlackHoles.Records.Histories.PoweredInteriorPower
import QG.Scalar.BlackHoles.Records.Histories.ThermalRoundDrift

/-! Local thermal comparison of the numerical payment mean. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness
open Canonical.BH.Driven (Plan)

section Contact

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- Actual conditional mean price in physical mass units. -/
def poweredContactMeanPayment (l : t.Port) (s : ℕ) : ℝ :=
  ∑ k : Fin (s₀ + 1), contactLaw t l s k.val * (price t l * (k.val : ℝ))

private theorem poweredContactMeanPayment_bounds (hR : 0 < R) (l : t.Port) {s : ℕ}
    (hs : s ≤ s₀) : poweredContactMeanPayment t l s ∈ Icc 0 (massLevel d R s₀) := by
  have hp : 0 ≤ price t l :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg d.positive.2.1.le hR.le)
  constructor
  · exact Finset.sum_nonneg fun k _ => mul_nonneg (contactLaw_nonneg t hR l s k.val)
      (mul_nonneg hp (Nat.cast_nonneg _))
  · unfold poweredContactMeanPayment
    calc
      _ ≤ ∑ k : Fin (s₀ + 1), contactLaw t l s k.val * massLevel d R s₀ := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hk : contactLaw t l s k.val = 0
        · rw [hk, zero_mul, zero_mul]
        · have hle := (contactLaw_support t l hk).trans hs
          apply mul_le_mul_of_nonneg_left _ (contactLaw_nonneg t hR l s k.val)
          change (t.freq l : ℝ) * (d.δ / R) * (k.val : ℝ) ≤ (s₀ : ℝ) * (d.δ / R)
          rw [mul_right_comm, ← Nat.cast_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simpa only [Nat.mul_comm] using hle)) (div_nonneg d.positive.2.1.le hR.le)
      _ = _ := by rw [← Finset.sum_mul, contactLaw_sum t hR l hs, one_mul]

private theorem poweredContactMeanPayment_as_debit (l : t.Port) (s : ℕ) :
    poweredContactMeanPayment t l s =
      -(∑ k : Fin (s₀ + 1), contactLaw t l s k.val * contactLevelIncrement t d.δ l s k) / R := by
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [price, massLevel, gap, contactLevelIncrement, Nat.cast_mul]
  ring

private theorem frozenPowerPayment_nonneg (hR : 0 < R) (l : t.Port) {y : ℝ} (hy : 0 < y) :
    0 ≤ frozenPowerPayment t y l := by
  unfold frozenPowerPayment frozenThermalContact
  rw [neg_mul, neg_neg]
  have hδ := d.positive.2.1
  have hn := nThermal_pos d F hy (t.lineAt l) (t.freq l - 1)
  positivity

private theorem powerContact_thermal_payment_error (hR : 0 < R) (l : t.Port) (s : ℕ)
    {E : ℝ} (hE :
      |(∑ k : Fin (s₀ + 1), contactLaw t l s k.val * contactLevelIncrement t d.δ l s k) -
        frozenThermalContact t (massLevel d R s / R) l| ≤ E) :
    |poweredContactMeanPayment t l s - frozenPowerPayment t (massLevel d R s / R) l| ≤ E / R := by
  rw [poweredContactMeanPayment_as_debit, frozenPowerPayment, ← sub_div, neg_sub_neg, abs_div,
    abs_sub_comm, abs_of_pos hR]
  exact div_le_div_of_nonneg_right hE hR.le

/-- On a positive mass window the actual conditional contact mean has a
uniform per-port unscaled error of order `R⁻²`. -/
theorem poweredContact_mean_eventually (d : Mesh) {a cap : ℝ} (ha : 0 < a) (hc : 0 ≤ cap) :
    ∃ K ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F s₀} (t : Schedule F d R s₀), massLevel d R s₀ / R ≤ cap →
      ∀ l (s : ℕ), s ≤ s₀ → a ≤ massLevel d R s / R →
        |(∑ k : Fin (s₀ + 1), contactLaw t l s k.val * contactLevelIncrement t d.δ l s k) -
          frozenThermalContact t (massLevel d R s / R) l| ≤ K / R ^ 2 := by
  obtain ⟨K, hK, hcontact⟩ := contact_debit_mean_error d ha hc
  refine ⟨K, hK, ?_⟩
  filter_upwards [contact_ordinary_eventually d ha, eventually_ge_atTop (1 : ℝ)]
    with R hordinary hR F s₀ t hcap l s hs hmass
  obtain ⟨hne, he⟩ := hordinary t l s hmass
  exact hcontact t hR hcap l s hs hne he hmass

/-- A summable modulus for each slot of the actual round, uniform in the
round number and over the positive mass half-line. -/
theorem poweredContact_thermal_modulus (d : Mesh) (F : Barrier) {a : ℝ} (ha : 0 < a) :
    ∃ L : ℕ → ℝ, Summable L ∧ (∀ j, 0 ≤ L j) ∧
      ∀ {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀) (l : t.Port) {x y : ℝ},
        a ≤ x → a ≤ y →
        |frozenThermalContact t x l - frozenThermalContact t y l| ≤ L (t.freq l - 1) * |x - y| := by
  obtain ⟨L, hs, hL, hbound⟩ := thermalSummand_lipschitz_envelope d F ha
  refine ⟨L, hs, hL, ?_⟩
  intro R s₀ t l x y hx hy
  have hline : t.lineAt l ∈ d.list := (t.whole.mapsTo (Set.mem_univ (t.index l))).1
  have hj : 1 ≤ t.freq l := (t.whole.mapsTo (Set.mem_univ (t.index l))).2.1
  have he := hbound (t.lineAt l) hline (t.freq l - 1) hx hy
  rw [Nat.cast_sub hj, Nat.cast_one, sub_add_cancel] at he
  exact he

end Contact

section ClassicalPayment

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J R : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} (Q : Plan M A i h d ε C δ)

/-- Exact finite conditioning of the classical debit at one port. -/
theorem classicalPowerPortPayment_eq_contactMean (l : Q.timing.Port) :
    classicalPowerPortPayment Q l =
      ∑ π, ScalarModel.BH.Driven.probability Q.timing π *
        poweredContactMeanPayment Q.timing l (prior Q.timing π l.val) := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have he := pathProbability_contact_expectation Q.timing hR l (fun _ => 1)
    (fun _ _ _ => rfl) (fun _ k => price Q.timing l * (k.val : ℝ))
  simpa only [classicalPowerPortPayment, poweredContactMeanPayment, one_mul,
    mul_comm (price Q.timing l * (_ : ℝ))] using he

/-- Keep the below-floor event charge separate from contact approximation and
motion of the thermal reference. The estimate uses the full classical law. -/
theorem classicalPowerPortPayment_local_error (l : Q.timing.Port) (y E L η tail : ℝ)
    (hy : 0 < y) (hE : 0 ≤ E) (hL : 0 ≤ L) (hη : 0 ≤ η) (bad : Path Q.timing → Prop)
    (hbad : pathEventWeight Q.timing bad ≤ tail)
    (hcontact : ∀ π, ¬ bad π →
      |(∑ k : Fin (Q.start + 1), contactLaw Q.timing l (prior Q.timing π l.val) k.val *
        contactLevelIncrement Q.timing d.δ l (prior Q.timing π l.val) k) -
        frozenThermalContact Q.timing (massLevel d R (prior Q.timing π l.val) / R) l| ≤ E)
    (hthermal : ∀ π, ¬ bad π →
      |frozenThermalContact Q.timing (massLevel d R (prior Q.timing π l.val) / R) l -
        frozenThermalContact Q.timing y l| ≤ L * η) :
    |classicalPowerPortPayment Q l - frozenPowerPayment Q.timing y l| ≤
      (E + L * η) / R + tail * (massLevel d R Q.start + frozenPowerPayment Q.timing y l) := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  let p (π : Path Q.timing) := ScalarModel.BH.Driven.probability Q.timing π
  let F (π : Path Q.timing) := poweredContactMeanPayment Q.timing l (prior Q.timing π l.val)
  let P := frozenPowerPayment Q.timing y l
  let M := massLevel d R Q.start
  let E₀ := (E + L * η) / R
  have hE₀ : 0 ≤ E₀ := div_nonneg (add_nonneg hE (mul_nonneg hL hη)) hR.le
  have hP : 0 ≤ P := frozenPowerPayment_nonneg Q.timing hR l hy
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (div_nonneg d.positive.2.1.le hR.le)
  have hsum : ∑ π, p π = 1 := path_probability_sum Q.timing hR
  have hgood (π : Path Q.timing) (hπ : ¬ bad π) : |F π - P| ≤ E₀ := by
    refine (abs_sub_le _ (frozenPowerPayment Q.timing (massLevel d R
      (prior Q.timing π l.val) / R) l) _).trans ?_
    dsimp only [E₀]
    rw [add_div]
    refine add_le_add (powerContact_thermal_payment_error Q.timing hR l _ (hcontact π hπ)) ?_
    simp only [P, frozenPowerPayment, ← sub_div, neg_sub_neg, abs_div, abs_of_pos hR]
    rw [abs_sub_comm]
    exact div_le_div_of_nonneg_right (hthermal π hπ) hR.le
  have hbad' (π : Path Q.timing) : |F π - P| ≤ M + P := by
    have hF := poweredContactMeanPayment_bounds Q.timing hR l (Nat.sub_le _ _ :
      prior Q.timing π l.val ≤ Q.start)
    refine (abs_sub _ _).trans ?_
    change F π ∈ Icc 0 M at hF
    rw [abs_of_nonneg hF.1, abs_of_nonneg hP]
    exact add_le_add_left hF.2 _
  rw [classicalPowerPortPayment_eq_contactMean]
  change |(∑ π, p π * F π) - P| ≤ E₀ + tail * (M + P)
  have he : (∑ π, p π * F π) - P = ∑ π, (p π * F π - p π * P) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  rw [he]
  calc
    _ ≤ ∑ π, (p π * E₀ + (if bad π then p π else 0) * (M + P)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
      have hp : 0 ≤ p π := path_probability_nonneg Q.timing hR π
      rw [← mul_sub, abs_mul, abs_of_nonneg hp]
      by_cases hb : bad π
      · rw [ite_eq_left hb]
        exact (mul_le_mul_of_nonneg_left (hbad' π) hp).trans
          (le_add_of_nonneg_left (mul_nonneg hp hE₀))
      · rw [ite_eq_right hb, zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_left (hgood π hb) hp
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul, ← Finset.sum_mul]
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_right hbad (add_nonneg hM hP)

/-- The classical local payment error summed against absolute weights. The
lattice bound is per slot, so summable thermal moduli survive without a
factor for the number of working frequencies. -/
theorem classicalPower_weighted_local_error (r₀ : Fin Q.timing.rounds)
    (k : Q.timing.Port → ℝ) {a y E η tail U : ℝ} (ha : 0 < a) (hy : a ≤ y)
    (hE : 0 ≤ E) (hη : 0 ≤ η) (hU : 0 ≤ U)
    (L : ℕ → ℝ) (hLs : Summable L) (hL : ∀ j, 0 ≤ L j)
    (hLip : ∀ l {x y : ℝ}, a ≤ x → a ≤ y →
      |frozenThermalContact Q.timing x l - frozenThermalContact Q.timing y l| ≤
        L (Q.timing.freq l - 1) * |x - y|)
    (hcontact : ∀ l (s : ℕ), s ≤ Q.start → a ≤ massLevel d R s / R →
      |(∑ k : Fin (Q.start + 1), contactLaw Q.timing l s k.val * contactLevelIncrement Q.timing d.δ l s k) -
        frozenThermalContact Q.timing (massLevel d R s / R) l| ≤ E)
    (bad : Path Q.timing → Prop) (hbad : pathEventWeight Q.timing bad ≤ tail) (htail : 0 ≤ tail)
    (htrack : ∀ l, k l ≠ 0 → ∀ π : Path Q.timing, ¬ bad π →
      a ≤ massLevel d R (prior Q.timing π l.val) / R ∧
        |massLevel d R (prior Q.timing π l.val) / R - y| ≤ η)
    (hslot : ∀ j : Fin Q.timing.slots, (τ₀ d * R) *
      (∑ r : Fin Q.timing.rounds, |k (thermalRoundPort Q.timing r j)|) ≤ U) :
    R ^ 2 * (∑ l, |classicalPowerPortPayment Q l - frozenPowerPayment Q.timing y l| * |k l|) ≤
      U / τ₀ d * ((Q.timing.slots : ℝ) * E + (d.list.card : ℝ) * (∑' j, L j) * η +
        R * tail * ((Q.timing.slots : ℝ) * massLevel d R Q.start +
          ∑ j : Fin Q.timing.slots, frozenPowerPayment Q.timing y (thermalRoundPort Q.timing r₀ j))) := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have hv := d.positive.2.2.2.2.1.1
  have hδ := d.positive.2.1
  have hτ : 0 < τ₀ d := by unfold τ₀; positivity
  let T := τ₀ d * R
  have hT : 0 < T := mul_pos hτ hR
  let P (j : Fin Q.timing.slots) := frozenPowerPayment Q.timing y (thermalRoundPort Q.timing r₀ j)
  let B (j : Fin Q.timing.slots) := (E + L (Q.timing.j j - 1) * η) / R +
    tail * (massLevel d R Q.start + P j)
  have hB (j : Fin Q.timing.slots) : 0 ≤ B j := add_nonneg
    (div_nonneg (add_nonneg hE (mul_nonneg (hL _) hη)) hR.le)
    (mul_nonneg htail (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hδ.le hR.le))
      (frozenPowerPayment_nonneg Q.timing hR _ (ha.trans_le hy))))
  have hP (r : Fin Q.timing.rounds) (j : Fin Q.timing.slots) :
      frozenPowerPayment Q.timing y (thermalRoundPort Q.timing r j) = P j := by
    simp only [P, frozenPowerPayment, frozenThermalContact, Schedule.freq, Schedule.lineAt,
      thermalRoundPort_index]
  have herr (r : Fin Q.timing.rounds) (j : Fin Q.timing.slots) :
      let l := thermalRoundPort Q.timing r j
      |classicalPowerPortPayment Q l - frozenPowerPayment Q.timing y l| * |k l| ≤ B j * |k l| := by
    let l := thermalRoundPort Q.timing r j
    change |classicalPowerPortPayment Q l - frozenPowerPayment Q.timing y l| * |k l| ≤ B j * |k l|
    by_cases hk : k l = 0
    · simp only [hk, abs_zero, mul_zero, le_rfl]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have he := classicalPowerPortPayment_local_error Q l y E (L (Q.timing.freq l - 1)) η tail
      (ha.trans_le hy) hE (hL _) hη bad hbad
      (fun π hπ => hcontact l _ (Nat.sub_le _ _) (htrack l hk π hπ).1)
      (fun π hπ => (hLip l (htrack l hk π hπ).1 hy).trans
        (mul_le_mul_of_nonneg_left (htrack l hk π hπ).2 (hL _)))
    have hj : Q.timing.freq l = Q.timing.j j := by simp only [l, Schedule.freq, thermalRoundPort_index]
    simpa only [hj, hP r j, B, l] using he
  rw [powerPorts_sum_by_slot Q.timing]
  calc
    _ ≤ R ^ 2 * ∑ j, ∑ r, B j * |k (thermalRoundPort Q.timing r j)| := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun r _ => herr r j) (sq_nonneg R)
    _ ≤ R ^ 2 * ∑ j, B j * (U / T) := by
      simp only [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (sq_nonneg R)
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hT).mpr (by
        simpa only [T, mul_comm] using hslot j)) (hB j)
    _ = U / τ₀ d * ((Q.timing.slots : ℝ) * E + (∑ j : Fin Q.timing.slots, L (Q.timing.j j - 1)) * η +
        R * tail * ((Q.timing.slots : ℝ) * massLevel d R Q.start + ∑ j, P j)) := by
      rw [← Finset.sum_mul]
      dsimp only [B, T]
      rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    _ ≤ _ := by
      gcongr
      exact thermalSlots_sum_le Q.timing L hLs hL

/-- The predictable payment on each good path satisfies the local thermal
estimate before averaging over paths. The per-slot lattice bound preserves
the summable frequency modulus. -/
theorem predictablePower_weighted_local_error (k : Q.timing.Port → ℝ)
    {a y E η U : ℝ} (hy : a ≤ y) (hE : 0 ≤ E) (hη : 0 ≤ η)
    (hU : 0 ≤ U) (L : ℕ → ℝ) (hLs : Summable L) (hL : ∀ j, 0 ≤ L j)
    (hLip : ∀ l {x y : ℝ}, a ≤ x → a ≤ y →
      |frozenThermalContact Q.timing x l - frozenThermalContact Q.timing y l| ≤
        L (Q.timing.freq l - 1) * |x - y|)
    (hcontact : ∀ l (s : ℕ), s ≤ Q.start → a ≤ massLevel d R s / R →
      |(∑ k : Fin (Q.start + 1), contactLaw Q.timing l s k.val * contactLevelIncrement Q.timing d.δ l s k) -
        frozenThermalContact Q.timing (massLevel d R s / R) l| ≤ E)
    (π : Path Q.timing)
    (htrack : ∀ l, k l ≠ 0 →
      a ≤ massLevel d R (prior Q.timing π l.val) / R ∧
        |massLevel d R (prior Q.timing π l.val) / R - y| ≤ η)
    (hslot : ∀ j : Fin Q.timing.slots, (τ₀ d * R) *
      (∑ r : Fin Q.timing.rounds, |k (thermalRoundPort Q.timing r j)|) ≤ U) :
    R ^ 2 * (∑ l, |poweredContactMeanPayment Q.timing l (prior Q.timing π l.val) -
        frozenPowerPayment Q.timing y l| * |k l|) ≤
      U / τ₀ d * ((Q.timing.slots : ℝ) * E + (d.list.card : ℝ) * (∑' j, L j) * η) := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have hτ : 0 < τ₀ d := by
    have hv := d.positive.2.2.2.2.1.1
    have hδ := d.positive.2.1
    unfold τ₀
    positivity
  let T := τ₀ d * R
  have hT : 0 < T := mul_pos hτ hR
  let B (j : Fin Q.timing.slots) := (E + L (Q.timing.j j - 1) * η) / R
  have hB (j : Fin Q.timing.slots) : 0 ≤ B j :=
    div_nonneg (add_nonneg hE (mul_nonneg (hL _) hη)) hR.le
  have herr (r : Fin Q.timing.rounds) (j : Fin Q.timing.slots) :
      let l := thermalRoundPort Q.timing r j
      |poweredContactMeanPayment Q.timing l (prior Q.timing π l.val) -
        frozenPowerPayment Q.timing y l| * |k l| ≤ B j * |k l| := by
    let l := thermalRoundPort Q.timing r j
    let s := prior Q.timing π l.val
    change |poweredContactMeanPayment Q.timing l s - frozenPowerPayment Q.timing y l| *
      |k l| ≤ B j * |k l|
    by_cases hk : k l = 0
    · simp only [hk, abs_zero, mul_zero, le_rfl]
    have hj : Q.timing.freq l = Q.timing.j j := by
      simp only [l, Schedule.freq, thermalRoundPort_index]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    refine (abs_sub_le _ (frozenPowerPayment Q.timing (massLevel d R s / R) l) _).trans ?_
    rw [show B j = E / R + (L (Q.timing.freq l - 1) * η) / R by rw [hj, ← add_div]]
    refine add_le_add (powerContact_thermal_payment_error Q.timing hR l s
      (hcontact l s (Nat.sub_le _ _) (htrack l hk).1)) ?_
    simp only [frozenPowerPayment, ← sub_div, neg_sub_neg, abs_div, abs_of_pos hR]
    rw [abs_sub_comm]
    exact div_le_div_of_nonneg_right ((hLip l (htrack l hk).1 hy).trans
      (mul_le_mul_of_nonneg_left (htrack l hk).2 (hL _))) hR.le
  rw [powerPorts_sum_by_slot Q.timing]
  calc
    _ ≤ R ^ 2 * ∑ j, ∑ r, B j * |k (thermalRoundPort Q.timing r j)| := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun r _ => herr r j) (sq_nonneg R)
    _ ≤ R ^ 2 * ∑ j, B j * (U / T) := by
      simp only [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (sq_nonneg R)
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hT).mpr (by
        simpa only [T, mul_comm] using hslot j)) (hB j)
    _ = U / τ₀ d * ((Q.timing.slots : ℝ) * E +
        (∑ j : Fin Q.timing.slots, L (Q.timing.j j - 1)) * η) := by
      rw [← Finset.sum_mul]
      dsimp only [B, T]
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    _ ≤ _ := by
      gcongr
      exact thermalSlots_sum_le Q.timing L hLs hL

/-- On the actual pulse support the same compact-horizon tracking event
controls the incoming mass and its displacement from the flow at `u/R³`. -/
theorem poweredClassicalJet_support_tracking (a : Smooth Q.route)
    {u Y x₀ x₁ M C η : ℝ} (hY : Y ∈ Icc 120 Q.timing.endDate)
    (hu₀ : 120 ≤ u / R ^ 3) (huY : u / R ^ 3 ≤ Y) (hYmass : x₁ ≤ Q.timing.flow Y)
    (hcap : massLevel d R Q.start / R ≤ M)
    (hC : ∀ x ∈ Icc d.θ M, |drift d F x| ≤ C) (hC₀ : 0 ≤ C) (hη : η ≤ x₁ - x₀)
    (n : ℕ) (l : Q.timing.Port) (hk : iteratedDeriv n (shiftedPaymentKernel Q a l) u ≠ 0)
    (π : Path Q.timing)
    (hπ : ¬ ∃ j ≤ poweredDatePrefix Q.timing (Y * R ^ 3 + 3), η <
      |massLevel d R (prior Q.timing π j) / R - Q.timing.flow (thermalPrefixDate Q.timing j)|) :
    x₀ ≤ massLevel d R (prior Q.timing π l.val) / R ∧
      |massLevel d R (prior Q.timing π l.val) / R - Q.timing.flow (u / R ^ 3)| ≤
        η + C * ((3 + 4 * Lw d R) / R ^ 3 + τ₀ d / R ^ 2) := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  obtain ⟨hl, ht, hdist⟩ := shiftedPaymentJet_support a l u n hk
  have hdate := (poweredDatePrefix_port_iff Q.timing hR l u).mpr hl
  have huY' := (div_le_iff₀ (pow_pos hR 3)).mp huY
  have hdate' : Q.timing.date l ≤ Y * R ^ 3 + 3 := by linarith
  have hl' := (poweredDatePrefix_port_iff Q.timing hR l _).mp hdate'
  have hclose : |massLevel d R (prior Q.timing π l.val) / R -
      Q.timing.flow (thermalPrefixDate Q.timing l.val)| ≤ η :=
    le_of_not_gt (fun hbad => hπ ⟨l.val, hl'.le, hbad⟩)
  have hlow : 120 ≤ thermalPrefixDate Q.timing l.val := by
    rw [← show thermalPrefixDate Q.timing 0 = 120 by simp [thermalPrefixDate_eq_slotStep]]
    exact thermalPrefixDate_monotone Q.timing hR (Nat.zero_le _)
  have ht' : thermalPrefixDate Q.timing l.val ∈ Icc 120 Q.timing.endDate :=
    ⟨hlow, ht.trans (huY.trans hY.2)⟩
  have hy' : u / R ^ 3 ∈ Icc 120 Q.timing.endDate := ⟨hu₀, huY.trans hY.2⟩
  have hmass := hYmass.trans (scheduleFlow_antitoneOn Q.timing ht' hY (ht.trans huY))
  have hflow := scheduleFlow_abs_sub_le Q.timing hcap hC hy' ht'
  have htime : |thermalPrefixDate Q.timing l.val - u / R ^ 3| =
      u / R ^ 3 - thermalPrefixDate Q.timing l.val := abs_sub_comm _ _ |>.trans
      (abs_of_nonneg (sub_nonneg.mpr ht))
  rw [htime] at hflow
  exact ⟨by linarith only [hmass, hη, (abs_le.mp hclose).1],
    (abs_sub_le _ (Q.timing.flow (thermalPrefixDate Q.timing l.val)) _).trans
      (add_le_add hclose (hflow.trans (mul_le_mul_of_nonneg_left hdist hC₀)))⟩

end ClassicalPayment

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J R : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} (Q : Plan M A i h d ε C δ)

/-- Test the approximation at the actual incoming mass before averaging.
The floor only enters the exceptional path charge. -/
theorem classicalPowerPortPayment_clipped_error (l : Q.timing.Port) {floor E V tail : ℝ}
    (hfloor : 0 < floor) (hE : 0 ≤ E) (hV₀ : 0 ≤ V)
    (hV : ∀ y, floor ≤ y → frozenPowerPayment Q.timing y l ≤ V / R)
    (bad : Path Q.timing → Prop) (hbad : pathEventWeight Q.timing bad ≤ tail)
    (hgood : ∀ π, ¬ bad π → floor ≤ massLevel d R (prior Q.timing π l.val) / R)
    (hcontact : ∀ π, ¬ bad π →
      |(∑ k : Fin (Q.start + 1), contactLaw Q.timing l (prior Q.timing π l.val) k.val *
        contactLevelIncrement Q.timing d.δ l (prior Q.timing π l.val) k) -
        frozenThermalContact Q.timing (massLevel d R (prior Q.timing π l.val) / R) l| ≤ E) :
    |classicalPowerPortPayment Q l - classicalThermalPortPayment Q floor l| ≤
      E / R + tail * (massLevel d R Q.start + V / R) := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  let p (π : Path Q.timing) := ScalarModel.BH.Driven.probability Q.timing π
  let z (π : Path Q.timing) := massLevel d R (prior Q.timing π l.val) / R
  let c (π : Path Q.timing) := poweredContactMeanPayment Q.timing l (prior Q.timing π l.val)
  let v (π : Path Q.timing) := frozenPowerPayment Q.timing (max floor (z π)) l
  let cap := massLevel d R Q.start + V / R
  have hcap : 0 ≤ cap :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg d.positive.2.1.le hR.le))
      (div_nonneg hV₀ hR.le)
  have hEc : 0 ≤ E / R := div_nonneg hE hR.le
  have hclose (π : Path Q.timing) (hπ : ¬ bad π) : |c π - v π| ≤ E / R := by
    dsimp only [c, v]
    rw [max_eq_right (hgood π hπ)]
    exact powerContact_thermal_payment_error Q.timing hR l _ (hcontact π hπ)
  have hcrude (π : Path Q.timing) : |c π - v π| ≤ cap := by
    have hc := poweredContactMeanPayment_bounds Q.timing hR l (Nat.sub_le _ _ :
      prior Q.timing π l.val ≤ Q.start)
    change c π ∈ Icc 0 (massLevel d R Q.start) at hc
    have hv := frozenPowerPayment_nonneg Q.timing hR l (hfloor.trans_le (le_max_left floor (z π)))
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hc.1, abs_of_nonneg hv]
    exact add_le_add hc.2 (hV _ (le_max_left _ _))
  rw [classicalPowerPortPayment_eq_contactMean]
  change |(∑ π, p π * c π) - ∑ π, p π * v π| ≤ E / R + tail * cap
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ π, (p π * (E / R) + (if bad π then p π else 0) * cap) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
      have hp : 0 ≤ p π := path_probability_nonneg Q.timing hR π
      rw [← mul_sub, abs_mul, abs_of_nonneg hp]
      by_cases hπ : bad π
      · rw [ite_eq_left hπ]
        exact (mul_le_mul_of_nonneg_left (hcrude π) hp).trans
          (le_add_of_nonneg_left (mul_nonneg hp hEc))
      · rw [ite_eq_right hπ, zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_left (hclose π hπ) hp
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul,
        show (∑ π, p π) = 1 from path_probability_sum Q.timing hR, one_mul, ← Finset.sum_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hbad hcap) _

theorem classicalThermalPortPayment_le (l : Q.timing.Port) (floor V : ℝ)
    (hV : ∀ y, floor ≤ y → frozenPowerPayment Q.timing y l ≤ V / R) :
    classicalThermalPortPayment Q floor l ≤ V / R := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  unfold classicalThermalPortPayment
  calc
    _ ≤ ∑ π, ScalarModel.BH.Driven.probability Q.timing π * (V / R) := by
      exact Finset.sum_le_sum (fun π _ => mul_le_mul_of_nonneg_left
        (hV _ (le_max_left _ _)) (path_probability_nonneg Q.timing hR π))
    _ = _ := by rw [← Finset.sum_mul, path_probability_sum Q.timing hR, one_mul]

end QG.Scalar.Records
