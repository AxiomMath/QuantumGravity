import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryResidenceTraceBudget
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLogicalResidenceSelection
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryZeroTrace

/-! The logical residence test at the literal rounded entry has
polynomially scaled tolerance and arbitrary inverse-power Haar failure. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal Topology

namespace QG.Scalar.Microscopic

open StationaryFirstZeroTrace StationaryFirstZeroSelection

set_option maxHeartbeats 400000 in
/-- The actual rounded entry pays all finite coherent menus within the
stated count of net rows. The open tolerance has slack over the tail threshold,
at the same inverse-power scale. -/
theorem eventually_roundedLogicalResidenceTest_exp_uniform
    {c : Constants} {x : Realized c}
    (ρ a x₀ Hmax K width : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hx₀ : 0 < x₀)
    (hH : 0 ≤ Hmax) (hK : 0 ≤ K) (hwidth : 0 < width) {p : ℝ} (hp : 0 ≤ p) (q : ℝ) :
    ∃ C₀ : ℝ, ∀ Cmax : ℝ, 0 < Cmax →
      ∀ᶠ j : ℕ in atTop, ∀ {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
        (S : QG.Canonical.BH.System w f J F), ∀ l : QG.Canonical.BH.IdleLaw.Live S, l.val.1 = j →
      ∀ d : Mesh l.val, ρ ≤ d.rate → a ≤ d.low → x₀ ≤ d.x₀ → d.high ≤ Hmax →
      (d.list.card : ℝ) ≤ K → width ≤ d.high - d.low → C₀ ≤ d.C → d.C ≤ Cmax →
      ∀ (H : Harmonics) (A : Allocation d) (G : StationaryContactData d) (B : ExteriorFallbackMargins d),
      let initial := QG.Canonical.BH.IdleLaw.entry d S
      ∀ (root : UpperLevel (d := d) initial), root.val = initial →
      ∀ (levels : Finset ℕ) (hlevels : ∀ m : UpperLevel (d := d) initial, m.val ∈ levels)
        (ι : Type) [Fintype ι] [Nonempty ι] (rows : ι → EuclideanSpace ℂ (Fin (dimension d root.val))),
        (∀ i, ‖rows i‖ = 1) → (Fintype.card ι : ℝ) ≤ (dimension d root.val : ℝ) *
          Real.exp ((dimension d root.val : ℝ) *
            (r l.val.1 ^ (-p) * stationaryResidenceThreshold (r l.val.1)) / 32) →
      let error := logicalMenuError x H A root (F := F) G B levels hlevels rows
      Continuous error ∧
        0 < r l.val.1 ^ (-p) * stationaryResidenceThreshold (r l.val.1) ∧
        mixerTupleHaar (fun m : levels => dimension d m.val)
          {z | r l.val.1 ^ (-p) * stationaryResidenceThreshold (r l.val.1) / 2 < error z} ≤
          ENNReal.ofReal (r l.val.1 ^ (-q)) := by
  obtain ⟨C₀, hzero⟩ := stationaryTransition_zero_uniform_largeMass ρ a x₀ Hmax K width
    hρ ha hx₀ hH hK hwidth
  refine ⟨C₀, fun Cmax hCmax => ?_⟩
  obtain ⟨M₀, decay, hdecay, hzero⟩ := hzero Cmax hCmax
  have hR : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hR.eventually_ge_atTop (max 2 (3 * M₀)),
    eventually_stationaryOpeningEntry_uniform (x := x) Cmax x₀ hx₀,
    eventually_stationaryOpeningMargins (max Cmax 1) Hmax 1 ρ (le_max_right _ _)
      hH le_rfl hρ,
    eventually_stationaryResidence_dimension_budget_power hρ (div_pos hx₀ (by norm_num : (0 : ℝ) < 3))
      (show (0 : ℝ) < 1 by norm_num) (fraction := 1/2) (by norm_num) (by norm_num) hp (q + 1),
    eventually_stationaryResidence_dimension_budget_power hρ (div_pos hx₀ (by norm_num : (0 : ℝ) < 3))
      (show (0 : ℝ) < 1 by norm_num) (fraction := 1/4) (by norm_num) (by norm_num) hp (q + 1),
    eventually_stationaryResidenceTrace_entry_budget_power_uniform (x := x) Cmax x₀ hx₀ hdecay
      (fraction := 1/2) (by norm_num) p (q + 1)] with
    j hr hentry hMargin hdim hdimHalf htrace w f J F S l hl d hrate hlo hxlo hhi hcard hwd hCl hCu
    H A G B initial root hroot levels hlevels ι instFintype instNonempty rows hunit hrows
  have hR₂ : 2 ≤ r j := (le_max_left _ _).trans hr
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
  have hM₀ : M₀ ≤ l.val.2.1 := by linarith [le_max_right 2 (3 * M₀) |>.trans hr]
  obtain ⟨_, hm, _, ht⟩ := hentry S l hl d hCu hxlo
  obtain ⟨_, _, _, _, hcross, _, _, _⟩ := hMargin l.val hl hmassLo hmassHi d
    (hCu.trans (le_max_left _ _)) hhi hrate
  have hsep : d.C * Real.sqrt (length₂ l.val) < d.x₀ * l.val.2.1 := hcross.trans_lt ht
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
  let μ := mixerTupleHaar (LowerDimension root)
  let normalizedTrace := lowerTrace x H A root (F := F) G B
  have hcut : root.val + 1 = initial + 1 := congrArg (· + 1) hroot
  have hMean : (∫ z, normalizedTrace z ∂μ) ≤
      ((initial + 1 : ℕ) : ℝ) * Real.exp (-decay * length₂ l.val) := by
    rw [← hcut]
    apply effect_trace_lower_Haar_mean_le x H A root G B hsep
    intro m hm'
    exact hzero hM₀ d hrate hlo hxlo hhi hcard hwd hCl hCu _ m hm'
  have hTraceBad : μ {z | t / 8 < normalizedTrace z} ≤ ENNReal.ofReal (r l.val.1 ^ (-(q + 1))) := by
    apply htrace S l hl d hCu hxlo μ normalizedTrace
    · exact Eventually.of_forall (effect_trace_lower_nonneg x H A root G B (root.val + 1))
    · exact effect_trace_lower_Haar_integrable x H A root G B hsep (root.val + 1)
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
  let error := logicalMenuError x H A root (F := F) G B levels hlevels rows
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
  refine ⟨logicalMenuError_continuous x H A root G B levels hlevels hsep rows, ?_, ?_⟩
  · have h := htSmall'.1
    rw [← htEq] at h
    linarith
  · rw [htEq]
    exact (logicalMenuError_bad_le x H A root G B levels hlevels hsep rows hunit
      ⟨htSmall'.1.le, htSmall'.2⟩ hTraceBad hrowBad).trans hsum

/-- Scaled logical-residence test on the specified physical system. -/
theorem eventually_roundedLogicalResidenceTest_exp
    {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {S : QG.Canonical.BH.System w f J F}
    (ρ a x₀ Hmax K width : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hx₀ : 0 < x₀)
    (hH : 0 ≤ Hmax) (hK : 0 ≤ K) (hwidth : 0 < width) {p : ℝ} (hp : 0 ≤ p) (q : ℝ) :
    ∃ C₀ : ℝ, ∀ Cmax : ℝ, 0 < Cmax →
      ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live S, l.val.1 = j →
      ∀ d : Mesh l.val, ρ ≤ d.rate → a ≤ d.low → x₀ ≤ d.x₀ → d.high ≤ Hmax →
      (d.list.card : ℝ) ≤ K → width ≤ d.high - d.low → C₀ ≤ d.C → d.C ≤ Cmax →
      ∀ (H : Harmonics) (A : Allocation d) (G : StationaryContactData d) (B : ExteriorFallbackMargins d),
      let initial := QG.Canonical.BH.IdleLaw.entry d S
      ∀ (root : UpperLevel (d := d) initial), root.val = initial →
      ∀ (levels : Finset ℕ) (hlevels : ∀ m : UpperLevel (d := d) initial, m.val ∈ levels)
        (ι : Type) [Fintype ι] [Nonempty ι] (rows : ι → EuclideanSpace ℂ (Fin (dimension d root.val))),
        (∀ i, ‖rows i‖ = 1) → (Fintype.card ι : ℝ) ≤ (dimension d root.val : ℝ) *
          Real.exp ((dimension d root.val : ℝ) *
            (r l.val.1 ^ (-p) * stationaryResidenceThreshold (r l.val.1)) / 32) →
      let error := logicalMenuError x H A root (F := F) G B levels hlevels rows
      Continuous error ∧
        0 < r l.val.1 ^ (-p) * stationaryResidenceThreshold (r l.val.1) ∧
        mixerTupleHaar (fun m : levels => dimension d m.val)
          {z | r l.val.1 ^ (-p) * stationaryResidenceThreshold (r l.val.1) / 2 < error z} ≤
          ENNReal.ofReal (r l.val.1 ^ (-q)) := by
  obtain ⟨C₀, h⟩ := eventually_roundedLogicalResidenceTest_exp_uniform (x := x)
    ρ a x₀ Hmax K width hρ ha hx₀ hH hK hwidth hp q
  exact ⟨C₀, fun Cmax hCmax => (h Cmax hCmax).mono fun _ hj => hj S⟩

/-- The original microscopic row budget is a special case of the
exponential menu bound. -/
theorem eventually_roundedLogicalResidenceTest
    {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {S : QG.Canonical.BH.System w f J F}
    (ρ a x₀ Hmax K width : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hx₀ : 0 < x₀)
    (hH : 0 ≤ Hmax) (hK : 0 ≤ K) (hwidth : 0 < width) {p : ℝ} (hp : 0 ≤ p) (q : ℝ) :
    ∃ C₀ : ℝ, ∀ Cmax : ℝ, 0 < Cmax →
      ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live S, l.val.1 = j →
      ∀ d : Mesh l.val, ρ ≤ d.rate → a ≤ d.low → x₀ ≤ d.x₀ → d.high ≤ Hmax →
      (d.list.card : ℝ) ≤ K → width ≤ d.high - d.low → C₀ ≤ d.C → d.C ≤ Cmax →
      ∀ (H : Harmonics) (A : Allocation d) (G : StationaryContactData d) (B : ExteriorFallbackMargins d),
      let initial := QG.Canonical.BH.IdleLaw.entry d S
      ∀ (root : UpperLevel (d := d) initial), root.val = initial →
      ∀ (levels : Finset ℕ) (hlevels : ∀ m : UpperLevel (d := d) initial, m.val ∈ levels)
        (ι : Type) [Fintype ι] [Nonempty ι] (rows : ι → EuclideanSpace ℂ (Fin (dimension d root.val))),
        (∀ i, ‖rows i‖ = 1) → Fintype.card ι ≤ dimension d root.val →
      let error := logicalMenuError x H A root (F := F) G B levels hlevels rows
      Continuous error ∧
        0 < r l.val.1 ^ (-p) * stationaryResidenceThreshold (r l.val.1) ∧
        mixerTupleHaar (fun m : levels => dimension d m.val)
          {z | r l.val.1 ^ (-p) * stationaryResidenceThreshold (r l.val.1) / 2 < error z} ≤
          ENNReal.ofReal (r l.val.1 ^ (-q)) := by
  obtain ⟨C₀, h⟩ := eventually_roundedLogicalResidenceTest_exp (S := S)
    ρ a x₀ Hmax K width hρ ha hx₀ hH hK hwidth hp q
  refine ⟨C₀, fun Cmax hCmax => ?_⟩
  filter_upwards [h Cmax hCmax] with j hj l hl d hrate hlo hxlo hhi hcard hwd hCl hCu
    H A G B initial root hroot levels hlevels ι instFintype instNonempty rows hunit hrows
  apply hj l hl d hrate hlo hxlo hhi hcard hwd hCl hCu H A G B
    root hroot levels hlevels ι rows hunit
  refine (Nat.cast_le.mpr hrows).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) ?_)
  apply Real.one_le_exp (by
    have hr : 0 < r l.val.1 := by unfold r; positivity
    have ht : 0 ≤ stationaryResidenceThreshold (r l.val.1) := by
      unfold stationaryResidenceThreshold
      positivity
    positivity)

end QG.Scalar.Microscopic
