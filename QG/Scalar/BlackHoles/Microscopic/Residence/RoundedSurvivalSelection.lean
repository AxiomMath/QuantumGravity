import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryResidenceTraceBudget
import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySurvivalSelection
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstHitDate

/-! The cubic upper date enters the existing rounded-entry logical
menu, with a rapid conditional Haar failure bound. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal Topology ComplexOrder

namespace QG.Scalar.Microscopic

open StationaryFirstZeroTrace StationaryFirstZeroSelection

open private lowerSurvivalTrace_continuous lowerSurvivalEffect from QG.Scalar.BlackHoles.Microscopic.Residence.StationarySurvivalSelection

set_option maxHeartbeats 600000 in
/-- The actual rounded entry pays all finite coherent menus within the
stated count of net rows. The open tolerance has slack over the tail threshold,
at the same inverse-power scale. -/
theorem eventually_roundedSurvivalTest_exp
    {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {S : QG.Canonical.BH.System w f J F}
    (ρ a x₀ Hmax K width : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hx₀ : 0 < x₀)
    (hH : 0 ≤ Hmax) (hK : 0 ≤ K) (hwidth : 0 < width) {p : ℝ} (hp : 0 ≤ p) (q : ℝ) :
    ∃ C₀ : ℝ, ∀ Cmax : ℝ, 0 < Cmax → ∃ debit : ℝ, 0 < debit ∧
      ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live S, l.val.1 = j →
      ∀ d : Mesh l.val, ρ ≤ d.rate → a ≤ d.low → x₀ ≤ d.x₀ → d.high ≤ Hmax →
      (d.list.card : ℝ) ≤ K → width ≤ d.high - d.low → C₀ ≤ d.C → d.C ≤ Cmax →
      ∀ (A : Allocation d) (G : StationaryContactData d) (B : ExteriorFallbackMargins d),
      let initial := QG.Canonical.BH.IdleLaw.entry d S
      ∀ (root : UpperLevel (d := d) initial), root.val = initial →
      ∀ (levels : Finset ℕ) (hlevels : ∀ m : UpperLevel (d := d) initial, m.val ∈ levels)
        (ι : Type) [Fintype ι] [Nonempty ι] (rows : ι → EuclideanSpace ℂ (Fin (dimension d root.val))),
        (∀ i, ‖rows i‖ = 1) → (Fintype.card ι : ℝ) ≤ (dimension d root.val : ℝ) *
          Real.exp ((dimension d root.val : ℝ) *
            (r l.val.1 ^ (-p) * stationaryResidenceThreshold (r l.val.1)) / 32) →
      let visits := stationaryDebitVisitBudget l.val root.val debit
      let error := survivalMenuError A root (F := F) G B (visits - 1) levels hlevels rows
      0 < visits ∧ (visits : ℝ) * period d ≤ ((1 + d.ε) * (4 / debit + 2)) * l.val.2.1 ^ 3 ∧
        Continuous error ∧
        0 < r l.val.1 ^ (-p) * stationaryResidenceThreshold (r l.val.1) ∧
        mixerTupleHaar (fun m : levels => dimension d m.val)
          {z | r l.val.1 ^ (-p) * stationaryResidenceThreshold (r l.val.1) / 2 < error z} ≤
          ENNReal.ofReal (r l.val.1 ^ (-q)) := by
  obtain ⟨C₀, hzero⟩ := exists_stationaryFirstHitMean_cubic ρ a x₀ Hmax K width
    hρ ha hx₀ hH hK hwidth
  refine ⟨C₀, fun Cmax hCmax => ?_⟩
  obtain ⟨M₀, debit, hdecay, hhit⟩ := hzero Cmax hCmax
  refine ⟨debit, hdecay, ?_⟩
  let C := 4 / debit + 2
  have hR : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hR.eventually_ge_atTop (max (max 2 (3 * M₀)) (9 * C)),
    eventually_stationaryOpeningEntry (B := S) Cmax x₀ hx₀,
    (Real.tendsto_log_atTop.comp hR).eventually_ge_atTop (1 + Real.log 3),
    eventually_stationaryResidence_dimension_budget_power hρ (div_pos hx₀ (by norm_num : (0 : ℝ) < 3))
      (show (0 : ℝ) < 1 by norm_num) (fraction := 1/2) (by norm_num) (by norm_num) hp (q + 1),
    eventually_stationaryResidence_dimension_budget_power hρ (div_pos hx₀ (by norm_num : (0 : ℝ) < 3))
      (show (0 : ℝ) < 1 by norm_num) (fraction := 1/4) (by norm_num) (by norm_num) hp (q + 1),
    eventually_stationaryResidenceTrace_budget_power hdecay
      (fraction := 1/2) (by norm_num) 3 p (q + 1)] with
    j hr hentry hlog hdim hdimHalf htrace l hl d hrate hlo hxlo hhi hcard hwd hCl hCu
    A G B initial root hroot levels hlevels ι instFintype instNonempty rows hunit hrows
  have hR₂ : 2 ≤ r j := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hRpos : 0 < r j := by linarith
  have hmassLo : r j / 3 ≤ l.val.2.1 := by
    have h := l.property.2.1.1
    change 0.45 * r l.val.1 ≤ l.val.2.1 at h
    rw [hl] at h
    linarith
  have hmassHi : l.val.2.1 ≤ 3 * r j := by
    have h := l.property.2.1.2
    change l.val.2.1 ≤ 2.1 * r l.val.1 at h
    rw [hl] at h
    linarith
  have hM₀ : M₀ ≤ l.val.2.1 := by linarith [le_max_right 2 (3 * M₀) |>.trans ((le_max_left _ _).trans hr)]
  obtain ⟨_, hm, _, _⟩ := hentry l hl d hCu hxlo
  have hm₀ : x₀ / 3 * r j ^ (1 : ℝ) ≤ mass l.val initial := by
    rw [Real.rpow_one]
    calc
      _ = x₀ * (r j / 3) := by ring
      _ ≤ x₀ * l.val.2.1 := mul_le_mul_of_nonneg_left hmassLo hx₀.le
      _ ≤ d.x₀ * l.val.2.1 := mul_le_mul_of_nonneg_right hxlo (by linarith)
      _ ≤ _ := hm.1
  obtain ⟨_, htSmall, _⟩ := hdim l.val hl d initial hrate hm₀
  obtain ⟨_, _, hSize⟩ := hdimHalf l.val hl d initial hrate hm₀
  let t := r l.val.1 ^ (-p) * ((1 / 2 : ℝ) * stationaryResidenceThreshold (r l.val.1))
  have htSmall' : t ∈ Ioc 0 1 := htSmall
  have htEq : r l.val.1 ^ (-p) * stationaryResidenceThreshold (r l.val.1) / 2 = t := by
    dsimp [t]
    ring
  let visits := stationaryDebitVisitBudget l.val root.val debit
  obtain ⟨hpos, hage, hmean⟩ := hhit hM₀ d hrate hlo hxlo hhi hcard hwd hCl hCu A root G B
  change 0 < visits at hpos
  have hSucc : visits - 1 + 1 = visits := Nat.sub_add_cancel hpos
  have hMpos : 0 < l.val.2.1 := (div_pos hRpos (by norm_num)).trans_le hmassLo
  have hlogM : 1 ≤ Real.log l.val.2.1 := by
    have h := Real.log_le_log (div_pos hRpos (by norm_num)) hmassLo
    rw [Real.log_div hRpos.ne' (by norm_num)] at h
    change 1 + Real.log 3 ≤ Real.log (r j) at hlog
    linarith only [hlog, h]
  have hL : 1 ≤ length₂ l.val := by
    simpa only [length₂, one_pow] using pow_le_pow_left₀ zero_le_one hlogM 2
  have hperiod : 0 < (1 + d.ε) * l.val.2.1 := by
    refine mul_pos ?_ hMpos
    linarith only [d.allowed.2.2.2.2.2.1.1]
  have hslots₀ : (visits : ℝ) ≤ C * l.val.2.1 ^ 2 := by
    apply (mul_le_mul_iff_of_pos_right hperiod).mp
    calc
      _ ≤ (visits : ℝ) * period d := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right hperiod.le hL) (Nat.cast_nonneg _)
      _ ≤ _ := hage.trans_eq (by dsimp [C]; ring)
  have hslots : ((visits - 1 + 1 : ℕ) : ℝ) ≤ r l.val.1 ^ (3 : ℝ) := by
    rw [hSucc, hl, show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    have hC : 0 ≤ C := by dsimp [C]; positivity
    calc
      _ ≤ C * l.val.2.1 ^ 2 := hslots₀
      _ ≤ C * (3 * r j) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hMpos.le hmassHi 2) hC
      _ = (9 * C) * r j ^ 2 := by ring
      _ ≤ r j ^ (3 : ℕ) := by
        have h := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hr) (sq_nonneg (r j))
        nlinarith only [h]
  let μ := mixerTupleHaar (LowerDimension root)
  let normalizedTrace := lowerSurvivalTrace A root (F := F) G B (visits - 1)
  have hMean : (∫ z, normalizedTrace z ∂μ) ≤
      ((visits - 1 + 1 : ℕ) : ℝ) * Real.exp (-debit * length₂ l.val) := by
    change (∫ w, lowerSurvivalTrace A root (F := F) G B (visits - 1) w
      ∂mixerTupleHaar (LowerDimension root)) ≤ _
    rw [lowerSurvivalTrace_mean_eq, hSucc]
    exact hmean
  have hTraceBad : μ {z | t / 8 < normalizedTrace z} ≤ ENNReal.ofReal (r l.val.1 ^ (-(q + 1))) := by
    apply htrace l.val hl (by simpa only [hl] using hmassLo) (visits - 1) hslots μ normalizedTrace
    · exact Eventually.of_forall fun w => div_nonneg
        ((Complex.nonneg_iff.mp (survivalEffect_pos A root (F := F) G B (visits - 1 + 1)
          (extendLower root w)).trace_nonneg).1) (Nat.cast_nonneg (dimension d root.val))
    · exact Continuous.integrable_of_hasCompactSupport
        (lowerSurvivalTrace_continuous A root (F := F) G B (visits - 1)) (.of_compactSpace _)
    · exact hMean
  have hDimBad : (dimension d root.val : ℝ) *
      Real.exp (-(dimension d root.val : ℝ) * t / 16) ≤ r l.val.1 ^ (-(q + 1)) := by
    rw [hroot]
    rw [show -(dimension d initial : ℝ) * t / 16 =
      -(dimension d initial : ℝ) *
        (r l.val.1 ^ (-p) * (1/4 * stationaryResidenceThreshold (r l.val.1))) / 8 by
      unfold t
      ring]
    exact hSize
  have hsum : ENNReal.ofReal (r l.val.1 ^ (-(q + 1))) + ENNReal.ofReal (r l.val.1 ^ (-(q + 1))) ≤
      ENNReal.ofReal (r l.val.1 ^ (-q)) := by
    have hp : 0 ≤ r l.val.1 ^ (-(q + 1)) := Real.rpow_nonneg (by rw [hl]; exact hRpos.le) _
    rw [← ENNReal.ofReal_add hp hp]
    apply ENNReal.ofReal_le_ofReal
    rw [hl, neg_add, Real.rpow_add hRpos, Real.rpow_neg_one]
    calc
      _ = r j ^ (-q) * (2 / r j) := by ring
      _ ≤ _ := mul_le_of_le_one_right (Real.rpow_nonneg hRpos.le _)
        ((div_le_iff₀ hRpos).mpr (by simpa using hR₂))
  let error := survivalMenuError A root (F := F) G B (visits - 1) levels hlevels rows
  have hrowBad : (Fintype.card ι : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (-(dimension d root.val : ℝ) * t / 8)) ≤
        ENNReal.ofReal (r l.val.1 ^ (-(q + 1))) :=
    by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      let N : ℝ := dimension d root.val
      change (Fintype.card ι : ℝ) * Real.exp (-N * t / 8) ≤ _
      have hcap : (Fintype.card ι : ℝ) ≤ N * Real.exp (N * t / 16) := by
        rw [show N * t / 16 =
          (dimension d root.val : ℝ) * (r l.val.1 ^ (-p) * stationaryResidenceThreshold (r l.val.1)) / 32 by
          unfold N t
          ring]
        exact hrows
      calc
        _ ≤ (N * Real.exp (N * t / 16)) * Real.exp (-N * t / 8) :=
          mul_le_mul_of_nonneg_right hcap (Real.exp_nonneg _)
        _ = N * Real.exp (-N * t / 16) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := hDimBad
  refine ⟨hpos, hage, survivalMenuError_continuous A root G B (visits - 1) levels hlevels rows, ?_, ?_⟩
  · have h := htSmall'.1
    rw [← htEq] at h
    linarith
  · rw [htEq]
    exact (survivalMenuError_bad_le A root G B (visits - 1) levels hlevels rows hunit
      ⟨htSmall'.1.le, htSmall'.2⟩ hTraceBad hrowBad).trans hsum

end QG.Scalar.Microscopic
