import QG.Scalar.Measurements.Survey.Apparatus.PilotPriceChronology

/-! True-energy accumulation along the installed switch traces. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Interval

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Recognition Witness
open ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Laboratory.NativePilotTree (histories)
open private histories_zero from QG.Scalar.Measurements.Survey.Apparatus.NativePilotTree
open private sectorUnitary from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrant
open private physicalWait_energy_law rootMoment_eq_lintegral stateMean_eq_column_lintegrals
  from QG.Scalar.Measurements.Survey.Apparatus.NativePilotZeroSector
open private vectorMoment prior_zero from QG.Scalar.Measurements.Survey.Apparatus.PilotPriceChronology
open private pullOp_eq_oneKraus oneKraus_comp_mul from QG.Scalar.Measurements.Survey.Apparatus.NativePilotBranches

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {C : ℝ} {T : PilotPlan w P N L C}

/-- Only the original authorized switches require a nonzero trace. -/
def AuthorizedSwitchTraces (T : PilotPlan w P N L C) : Prop :=
  ∀ i (r : NativePilot.Prefix T i), T.authorized i r.val → ∀ j : Fin (T.arms i r.val).P,
    SwitchTrace ((T.arms i r.val).H j) (L * (T.arms i r.val).start) (L * (T.arms i r.val).stop)

private theorem switchVariation_eq_integral {V : ℝ → Op x.H} {s d t : ℝ}
    (trace : SwitchTrace V s d) (ht : t ∈ Icc s d) :
    switchVariation V s d t = ENNReal.ofReal (∫ u in s..t, ‖deriv V u‖) := by
  have hint : IntegrableOn (deriv V) (Icc s t) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le trace.ordered).mp trace.finite).mono_set
      (Icc_subset_Icc_right ht.2)
  unfold switchVariation
  rw [min_eq_right ht.2, intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
  exact (ofReal_integral_eq_lintegral_ofReal hint.norm
    (Eventually.of_forall fun _ => norm_nonneg _)).symm

private theorem prefixWeight_columns (ρ : State x.H) (i : Fin 6) (r : Record) :
    HasSum (fun n => ‖T.prior r i (ρ.vec n)‖ ^ 2) (PilotAdmission.prefixWeight T ρ i r) := by
  simpa only [PilotAdmission.prefixWeight, ← RCLike.re_to_complex, one_apply_eq_self,
    inner_self_eq_norm_sq, show sandwich (T.prior r i) (1 : Op x.H) =
      oneKraus (T.prior r i) 1 from rfl] using
    Complex.hasSum_re (sandwichSum ρ (T.prior r i) (1 : Op x.H))

private theorem sector_energy_increment (traces : AuthorizedSwitchTraces T)
    (i : Fin 6) (r : NativePilot.Prefix T i) (j : Fin (T.arms i r.val).P)
    {t : ℝ} (ht : t ∈ Icc (L * (T.arms i r.val).start) (L * (T.arms i r.val).stop))
    (v : x.H.E) :
    let a := T.arms i r.val
    vectorMoment x (sectorUnitary T i r.val j t v) ≤ vectorMoment x v +
      ENNReal.ofReal (‖v‖ ^ 2) * switchVariation (pilotDrive T i r.val j) (L * a.start) (L * a.stop) t := by
  dsimp only
  by_cases h : T.authorized i r.val
  · rw [sectorUnitary, ite_eq_left h, pilotDrive, ite_eq_left h]
    let a := T.arms i r.val
    let trace := traces i r h j
    by_cases hf : vectorMoment x v = ⊤
    · simp [hf]
    have hv : v ∈ x.D.energy.root.domain := (rootDom x.D.positive _).mpr
      ((lintegral_ofReal_ne_top_iff_integrable measurable_id.aestronglyMeasurable
        (positiveAE x.D.positive _)).mp hf)
    let p := x.D.energy.root ⟨v, hv⟩
    have hp : Graph x.D.energy.root v p := ⟨hv, rfl⟩
    obtain ⟨q, hq, hqBound⟩ := pilotArm_switch_energy a j trace ht hp
    have hm : 0 ≤ ∫ u in L * a.start..t, ‖deriv (a.H j) u‖ :=
      intervalIntegral.integral_nonneg ht.1 (fun _ _ => norm_nonneg _)
    unfold vectorMoment
    rw [rootMoment_eq_lintegral x.D.positive hp, rootMoment_eq_lintegral x.D.positive hq,
      switchVariation_eq_integral trace ht, mul_comm (ENNReal.ofReal _),
      ← ENNReal.ofReal_mul hm, ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg hm (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hqBound
  · simp only [sectorUnitary, ite_eq_right h, vectorMoment, physicalWait_energy_law]
    exact le_self_add

/-- The weighted, unconditional norm variation for one stage uses the
actual prefix probability, including the probability-zero histories. -/
def pilotStageVariation (T : PilotPlan w P N L C) (ρ : State x.H) (i : Fin 6) : ℝ≥0∞ :=
  ∑ r : ↥(histories T i.val), ∑ j : Fin (T.arms i r.val).P,
    let a := T.arms i r.val
    ENNReal.ofReal (a.weights j ^ 2) * (ENNReal.ofReal (PilotAdmission.prefixWeight T ρ i r.val) *
      switchVariation (pilotDrive T i r.val j) (L * a.start) (L * a.stop) (L * a.stop))

private def priorMean (T : PilotPlan w P N L C) (ρ : State x.H) (i : Fin 6) : ℝ≥0∞ :=
  ∑ r : ↥(histories T i.val), ∑' n, vectorMoment x (T.prior r.val i (ρ.vec n))

private def sectorMean (T : PilotPlan w P N L C) (ρ : State x.H) (i : Fin 6) (time : Record → ℝ) : ℝ≥0∞ :=
  ∑ r : ↥(histories T i.val), ∑ j : Fin (T.arms i r.val).P, ENNReal.ofReal ((T.arms i r.val).weights j ^ 2) *
    ∑' n, vectorMoment x (sectorUnitary T i r.val j (time r.val) (T.prior r.val i (ρ.vec n)))

private theorem sectorMean_le (traces : AuthorizedSwitchTraces T) (ρ : State x.H)
    (i : Fin 6) (time : Record → ℝ)
    (hTime : ∀ r, time r ∈ Icc (L * (T.arms i r).start) (L * (T.arms i r).stop)) :
    sectorMean T ρ i time ≤ priorMean T ρ i + pilotStageVariation T ρ i := by
  unfold sectorMean priorMean pilotStageVariation
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  let a := T.arms i r.val
  let incoming := ∑' n, vectorMoment x (T.prior r.val i (ρ.vec n))
  have hWeights : ∑ j, ENNReal.ofReal (a.weights j ^ 2) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _), a.normalized.1, ENNReal.ofReal_one]
  change _ ≤ incoming + _
  rw [← one_mul incoming, ← hWeights, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_add]
  apply mul_le_mul' le_rfl
  let mass := prefixWeight_columns (T := T) ρ i r.val
  have hMass : (∑' n, ENNReal.ofReal (‖T.prior r.val i (ρ.vec n)‖ ^ 2)) =
      ENNReal.ofReal (PilotAdmission.prefixWeight T ρ i r.val) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) mass.summable, mass.tsum_eq]
  rw [← hMass, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro n
  refine (sector_energy_increment traces i ⟨r.val, r.property⟩ j (hTime r.val) _).trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul' le_rfl
  unfold switchVariation
  rw [min_self]
  exact lintegral_mono_set (Icc_subset_Icc_right (min_le_left _ _))

private theorem priorMean_zero (ρ : State x.H) : priorMean T ρ 0 = ρ.mean x.D.energy := by
  unfold priorMean
  erw [Finset.sum_coe_sort (histories T 0) (fun r : Record => ∑' n, vectorMoment x (T.prior r 0 (ρ.vec n))),
    histories_zero, Finset.sum_singleton, stateMean_eq_column_lintegrals]
  simp only [prior_zero, unitaryOp, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, vectorMoment, physicalWait_energy_law]

private theorem priorMean_succ (ρ : State x.H) (i : Fin 5) :
    priorMean T ρ i.succ = sectorMean T ρ i.castSucc (fun r => L * (T.arms i.castSucc r).stop) := by
  unfold priorMean sectorMean
  simp_rw [← ENNReal.tsum_mul_left, ← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  exact tsum_congr fun n => prior_moments_succ i (ρ.vec n)

private theorem priorMean_le (traces : AuthorizedSwitchTraces T) (ρ : State x.H) (hL : 0 < L)
    (n : ℕ) (hn : n < 6) :
    priorMean T ρ ⟨n, hn⟩ ≤ ρ.mean x.D.energy + ∑ j ∈ Finset.range n,
      if hj : j < 6 then pilotStageVariation T ρ ⟨j, hj⟩ else 0 := by
  induction n with
  | zero =>
      rw [Finset.range_zero, Finset.sum_empty, add_zero]
      change priorMean T ρ 0 ≤ _
      exact (priorMean_zero (T := T) ρ).le
  | succ n ih =>
      let i : Fin 5 := ⟨n, by omega⟩
      change priorMean T ρ i.succ ≤ _
      rw [priorMean_succ, Finset.sum_range_succ, ← add_assoc, dite_eq_left (by omega : n < 6)]
      exact (sectorMean_le traces ρ i.castSucc _ (fun r =>
        ⟨mul_le_mul_of_nonneg_left (T.arms i.castSucc r).forward.le hL.le, le_rfl⟩)).trans
        (add_le_add (ih (by omega)) le_rfl)

private theorem sectorMean_le_full (traces : AuthorizedSwitchTraces T) (ρ : State x.H) (hL : 0 < L)
    (i : Fin 6) (time : Record → ℝ)
    (hTime : ∀ r, time r ∈ Icc (L * (T.arms i r).start) (L * (T.arms i r).stop)) :
    sectorMean T ρ i time ≤ ρ.mean x.D.energy + ∑ j, pilotStageVariation T ρ j := by
  refine (sectorMean_le traces ρ i time hTime).trans ?_
  refine (add_le_add (priorMean_le traces ρ hL i.val i.isLt) le_rfl).trans ?_
  let f (j : ℕ) := if hj : j < 6 then pilotStageVariation T ρ ⟨j, hj⟩ else 0
  have hi : f i.val = pilotStageVariation T ρ i := dite_eq_left i.isLt
  have hSum : (∑ j : Fin 6, pilotStageVariation T ρ j) = ∑ j ∈ Finset.range 6, f j := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp only [f, dite_eq_left j.isLt, Fin.eta]
  change ρ.mean x.D.energy + (∑ j ∈ Finset.range i.val, f j) + pilotStageVariation T ρ i ≤ _
  rw [add_assoc, ← hi, ← Finset.sum_range_succ, hSum]
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset (Finset.range_mono i.isLt))

end QG.Scalar.Laboratory.NativePilotAdmission
