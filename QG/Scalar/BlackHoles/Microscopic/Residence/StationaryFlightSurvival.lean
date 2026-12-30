import QG.Scalar.BlackHoles.Microscopic.Residence.MainMassFlight
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryDriftSurvival

/-! The exact first-hit reference and the sparse time on the native
contact mesh, with the normalized Haar mass on that same cutoff. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal NNReal

namespace QG.Scalar.Microscopic.StationaryFirstZeroTrace

open MainMassDrift MainMassTruncation MainMassReference MainMassFlight
open private installed from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier} {initial : ℕ}
  (A : Allocation d) (root : UpperLevel (d := d) initial)
  (G : StationaryContactData d) (E : ExteriorFallbackMargins d)

local notation "gate" => installed A (F := F) (identityData (initial := initial) G) E
local notation "M" => (Prod.fst (Prod.snd s))
local notation "L" => length₂ s

/-- The first integer number of sparse visits strictly past the square
of the main threshold, in the actual debit units. -/
def sparseVisitAfterMain (d : Mesh s) (debit : ℝ) : ℕ :=
  ⌈(d.x₀ * M)^2 / (debit * L)⌉₊ + 1

/-- The sparse duration is at most the squared fractional threshold in
normalized time, plus two actual contact steps. -/
theorem sparseVisitAfterMain_bounds (d : Mesh s) (hM : 0 < M) (hL : 0 < L)
    {debit : ℝ} (hd : 0 < debit) :
    (d.x₀ * M)^2 < (sparseVisitAfterMain d debit : ℝ) * (debit * L) ∧
      (sparseVisitAfterMain d debit : ℝ) * physicalStep s ≤ d.x₀^2 / debit + 2 * physicalStep s := by
  let q := (d.x₀ * M)^2 / (debit * L)
  have hp : 0 < debit * L := mul_pos hd hL
  have hq : 0 ≤ q := div_nonneg (sq_nonneg _) hp.le
  have hlo := Nat.le_ceil q
  have hhi := Nat.ceil_lt_add_one hq
  have hcast : (sparseVisitAfterMain d debit : ℝ) = (⌈q⌉₊ : ℝ) + 1 := by
    simp only [sparseVisitAfterMain, Nat.cast_add, Nat.cast_one, q]
  constructor
  · apply (div_lt_iff₀ hp).mp
    rw [hcast]
    linarith only [hlo]
  · have hstep : 0 ≤ physicalStep s := (physicalStep_pos hM hL).le
    calc
      _ ≤ (q + 2) * physicalStep s := mul_le_mul_of_nonneg_right (by rw [hcast]; linarith only [hhi]) hstep
      _ = _ := by
        unfold q physicalStep
        field_simp

/-- Normalized contact time restores the original physical period with
the exact factor `1 + d.ε`. -/
theorem physical_period_of_visit (d : Mesh s) (hM : 0 < M) (N : ℕ) :
    (N : ℝ) * period d = (1 + d.ε) * M^3 * ((N : ℝ) * physicalStep s) := by
  unfold period physicalStep
  field_simp

/-- The native Haar survival at the reference first-hit date plus the
literal sparse budget. The exact design drift is used throughout the
main list. The loss assumptions are on the full rounded word law. -/
theorem survival_at_reference_flight
    (hM : 0 < M) (hL : 0 < L) (hs : 0 ≤ spacing s)
    {lo slack B D eps θ χ η debit : ℝ} {slope : ℝ≥0}
    (flight : RateBand (mainMassRate d F) lo (IdleLaw.mass s root.val / M))
    (hlip : LipschitzOnWith slope (mainMassRate d F) (Icc lo 2))
    (hroot : main d root.val) (hslack : 0 < slack) (hlo : lo ≤ d.x₀ - slack)
    (hstep : physicalStep s ≤ (d.x₀ - slack - lo) / flight.upper)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (heps : 0 < eps) (hθ : 0 ≤ θ)
    (hχ : 0 ≤ χ) (hη : 0 ≤ η) (hd : 0 < debit)
    (hclip : ∀ m, main d m → upperDebitProbability gate m M (B * L) ≤ ENNReal.ofReal χ)
    (hmean : ∀ m, main d m →
      |-clippedMean gate m M (B * L) - (-productMean gate m M (2 * d.rate * IdleLaw.mass s m))| ≤ D)
    (htail : ∀ m, lowRange d m →
      (∑' α : IdleLaw.Word, if stationarySquaredDebit s m α < debit * L then
        ENNReal.ofReal (IdleLaw.transition gate m α) else 0) ≤ ENNReal.ofReal η)
    (hbudget : let N := physicalHitIndex d F (IdleLaw.mass s root.val / M) (d.x₀ - slack)
      let step := physicalStep s
      let noise := eps / M^2
      (N * (step * (slope : ℝ) * noise + (D / M^2 + flight.eulerConstant * step^2))) *
        Real.exp (N * (step * (slope : ℝ))) + noise < slack) :
    let N := physicalHitIndex d F (IdleLaw.mass s root.val / M) (d.x₀ - slack)
    let K := sparseVisitAfterMain d debit
    (∫ U, (survivalEffect A root (F := F) G E (N+K) U).trace.re / (dimension d root.val : ℝ)
      ∂mixerTupleHaar (LevelDimension (d := d) (initial := initial))) ≤
        N * χ + 2 * Real.exp (N * ((B*L/2)^2 * θ^2/2) - θ * eps) + K * η ∧
    ((N+K : ℕ) : ℝ) * physicalStep s ≤
      travelTime (mainMassRate d F) (IdleLaw.mass s root.val / M) d.x₀ +
        slack / flight.lower + d.x₀^2 / debit + 3 * physicalStep s := by
  let start := IdleLaw.mass s root.val / M
  let target := d.x₀ - slack
  let N := physicalHitIndex d F start target
  let K := sparseVisitAfterMain d debit
  let step := physicalStep s
  let reference := physicalSample flight
  have hstart : d.x₀ ≤ start := (le_div_iff₀ hM).mpr hroot.1
  have hstartHi : start ≤ 2 := (div_le_iff₀ hM).mpr hroot.2
  have htarget : target ∈ Icc lo start := ⟨hlo, (sub_le_self _ hslack.le).trans hstart⟩
  have hx₀ : d.x₀ ∈ Icc lo start := ⟨hlo.trans (sub_le_self _ hslack.le), hstart⟩
  have htime := physical_hit_time_bounds flight hM hL htarget
  have hband := flight.travelTime_diff_bounds ⟨le_rfl, flight.ordered⟩ htarget htarget.1
  have hfull : (N : ℝ) * step ≤ flight.duration := by
    have ht : (N : ℝ) * step < travelTime (mainMassRate d F) start target + step := htime.2
    have hduration : (target - lo) / flight.upper ≤ flight.duration - travelTime (mainMassRate d F) start target := hband.1
    have hstep' : step ≤ (target - lo) / flight.upper := hstep
    exact (ht.trans_le (by linarith only [hduration, hstep'])).le
  have hsample : reference N ≤ target := (physicalSample_le_iff flight hM hL htarget N).mpr le_rfl
  have hzero : reference 0 = start := by simp only [reference, RateBand.sample, Nat.cast_zero, zero_mul, flight.position_zero, start]
  have hRef (i : ℕ) (hi : i < N) :
      |reference (i+1) - reference i - step * (-mainMassRate d F (reference i))| ≤
        flight.eulerConstant * step^2 := by
    have he := physical_euler_defect flight hM hL i
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (physicalStep_pos hM hL).le).trans hfull)
    simpa only [reference, step, mul_neg, sub_neg_eq_add] using he
  have hMeans (m : ℕ) (hm : main d m) :
     |-clippedMean gate m M (B*L) / M^2 - step * (-mainMassRate d F (IdleLaw.mass s m / M))| ≤ D / M^2 := by
    rw [mul_neg, physicalStep_mul_rate_eq_nominal gate hM hL hm, ← neg_div, ← sub_div, abs_div,
      abs_of_nonneg (sq_nonneg M)]
    exact div_le_div_of_nonneg_right (hmean m hm) (sq_nonneg M)
  have hLip (i : ℕ) (_ : i < N) (m : ℕ) (hm : main d m) :
      |(-mainMassRate d F (IdleLaw.mass s m / M)) - (-mainMassRate d F (reference i))| ≤
        (slope : ℝ) * |IdleLaw.mass s m / M - reference i| := by
    have hm₀ : IdleLaw.mass s m / M ∈ Icc lo 2 :=
      ⟨hx₀.1.trans ((le_div_iff₀ hM).mpr hm.1), (div_le_iff₀ hM).mpr hm.2⟩
    have hv := flight.position_mem ((i : ℝ) * step)
    have hv' : reference i ∈ Icc lo 2 := ⟨hv.1, hv.2.trans hstartHi⟩
    have h := hlip.dist_le_mul _ hm₀ _ hv'
    simpa only [Real.dist_eq, neg_sub_neg, abs_sub_comm] using h
  have hcross :
      reference N + ((|start - reference 0| + N * (step * (slope : ℝ) * (eps / M^2) +
        (D / M^2 + flight.eulerConstant * step^2))) * Real.exp (N * (step * (slope : ℝ))) + eps / M^2) < d.x₀ := by
    rw [hzero, sub_self, abs_zero, zero_add]
    exact (add_lt_add_of_le_of_lt hsample hbudget).trans_eq (by dsimp [target]; ring)
  have hmain := mainSurvivalProbability_le_of_euler A root (F := F) G E N reference
    (fun x => -mainMassRate d F x) hs hM (mul_nonneg hB hL.le) slope.coe_nonneg heps
    (div_nonneg hD (sq_nonneg _)) (mul_nonneg flight.eulerConstant_nonneg (sq_nonneg _))
    hθ hχ hclip hMeans hRef hLip hcross
  obtain ⟨hk, hktime⟩ := sparseVisitAfterMain_bounds d hM hL hd
  constructor
  · rw [survivalEffect_trace_mean_eq_probability]
    exact (survivalProbability_le_main_add_sparse A root (F := F) G E hs N K hη hk htail).trans
      (add_le_add hmain le_rfl)
  · have htravel := (flight.travelTime_diff_bounds htarget hx₀ (sub_le_self _ hslack.le)).2
    have hceil := htime.2
    change (N : ℝ) * step < travelTime (mainMassRate d F) start target + step at hceil
    change (K : ℝ) * step ≤ d.x₀^2 / debit + 2 * step at hktime
    push_cast
    change ((N : ℝ) + K) * step ≤ _
    rw [add_mul]
    have ht : d.x₀ - target = slack := by dsimp [target]; ring
    rw [ht] at htravel
    linarith only [htravel, hceil, hktime]

end QG.Scalar.Microscopic.StationaryFirstZeroTrace
