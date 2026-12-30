import QG.Scalar.Geometry.Radial.Mesh.RadialActivationProjection
import QG.Scalar.Integration.Operations.Schedule

/-! Physical costs on the original activation dates and the Volume IV cap. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Integration (ScheduleInputs StageSchedule)

/-- A common spatial decay and Fourier energy price on the exact relative date
set of dyad `j`. The Fourier norm is the original order-`p` energy norm. -/
def ReferenceActivationCost {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (s : Schedule) (p j : ℕ) (B : ℝ) : Prop :=
  ∀ i : Bool, ∀ t ∈ Icc 0 (200 * s.h (j + 4)),
    (∀ n ≤ 2, decay (referencePath a i t) n B) ∧ xNorm p (referencePath a i t) ≤ B

private theorem referenceActivationCost_mono {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {s : Schedule} {p j : ℕ} {B C : ℝ} (h : ReferenceActivationCost a s p j B) (hBC : B ≤ C) :
    ReferenceActivationCost a s p j C := by
  intro i t ht
  obtain ⟨hd, hx⟩ := h i t ht
  exact ⟨fun n hn x l hl => (hd n hn x l hl).trans hBC, hx.trans hBC⟩

/-- Compact stationarity and the compact Fourier estimate give one finite
physical price for both reference profiles at each exact scheduled dyad. -/
theorem exists_referenceActivationCost {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (s : Schedule) (p j : ℕ) : ∃ B ≥ (0 : ℝ), ReferenceActivationCost a s p j B := by
  have hOne (i : Bool) : ∃ B ≥ (0 : ℝ), ∀ t ∈ Icc 0 (200 * s.h (j + 4)),
      (∀ n ≤ 2, decay (referencePath a i t) n B) ∧ xNorm p (referencePath a i t) ≤ B := by
    let A := (a.ref i).evolution
    let l := A.launch 8
    let I := Icc l (l + 200 * s.h (j + 4))
    have hI : IsCompact I := isCompact_Icc
    choose d hd S hS using fun n => A.stationary I hI n
    obtain ⟨X, hX, hx⟩ := continuation_compact_xNorm_bound A hI p
    let B := max (S 0 0) (max (S 1 0) (max (S 2 0) X))
    have hXB : X ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hSB (n : ℕ) (hn : n ≤ 2) : S n 0 ≤ B := by
      interval_cases n
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    refine ⟨B, hX.trans hXB, fun t ht => ?_⟩
    have ht' : l + t ∈ I := ⟨le_add_of_nonneg_right ht.1, add_le_add_right ht.2 l⟩
    exact ⟨fun n hn x l' hl => ((hS n (l + t) ht').1 x l' hl).trans (hSB n hn),
      (hx (l + t) ht').trans hXB⟩
  obtain ⟨B₀, hB₀, h₀⟩ := hOne false
  obtain ⟨B₁, _, h₁⟩ := hOne true
  refine ⟨max B₀ B₁, hB₀.trans (le_max_left _ _), fun i t ht => ?_⟩
  cases i
  · obtain ⟨hd, hx⟩ := h₀ t ht
    exact ⟨fun n hn x l hl => (hd n hn x l hl).trans (le_max_left _ _),
      hx.trans (le_max_left _ _)⟩
  · obtain ⟨hd, hx⟩ := h₁ t ht
    exact ⟨fun n hn x l hl => (hd n hn x l hl).trans (le_max_right _ _),
      hx.trans (le_max_right _ _)⟩

/-- The clock cost cap is paid by twice the original regular bandwidth when
the regular divisor is bounded by the square of the shifted clock index.
Natural division is the floor in the Volume IV bandwidth. -/
theorem activation_clockCap_le_band (s : Schedule) (j mReg : ℕ)
    (hReg : 0 < mReg) (hOrder : mReg ≤ (s.m j + 16)^2)
    (hBand : (2 : ℝ) ^ (j / mReg) ≤ s.band j) :
    r j ^ ScheduleInputs.exponent (s.m j) ≤ 2 * s.band j := by
  have hm : (0 : ℝ) < mReg := by exact_mod_cast hReg
  have hOrder' : (mReg : ℝ) ≤ ((s.m j : ℝ) + 16)^2 := by exact_mod_cast hOrder
  have hExp : ScheduleInputs.exponent (s.m j) ≤ 1 / (mReg : ℝ) :=
    one_div_le_one_div_of_le hm hOrder'
  have hRem : ((j % mReg : ℕ) : ℝ) < mReg := by exact_mod_cast Nat.mod_lt j hReg
  have hDiv : ((j % mReg : ℕ) : ℝ) + (mReg : ℝ) * (↑(j / mReg) : ℝ) = j := by
    exact_mod_cast Nat.mod_add_div j mReg
  have hFloor : (j : ℝ) / mReg ≤ (↑(j / mReg) : ℝ) + 1 := by
    apply (div_le_iff₀ hm).mpr
    linarith only [hDiv, hRem, show ((↑(j / mReg) : ℝ) + 1) * mReg =
      (mReg : ℝ) * ↑(j / mReg) + mReg by ring]
  calc
    _ = (2 : ℝ) ^ ((j : ℝ) * ScheduleInputs.exponent (s.m j)) := by
      rw [r, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ ((↑(j / mReg) : ℝ) + 1) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact (mul_le_mul_of_nonneg_left hExp (Nat.cast_nonneg j)).trans
        (by simpa only [mul_one_div] using hFloor)
    _ = 2 * (2 : ℝ) ^ (j / mReg) := by
      rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast, mul_comm]
    _ ≤ 2 * s.band j := mul_le_mul_of_nonneg_left hBand (by norm_num)

/-- A row of the published stage schedule pays the physical cost when the
selected clock index and the physical cost row have both been identified. -/
theorem referenceActivationCost_of_stage {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (s : Schedule) (p : ℕ) {A : ScheduleInputs} (S : StageSchedule A)
    (row : ℕ → ℕ)
    (hBind : ∀ᶠ j in atTop, S.index (r j) = s.m j ∧ row j ≤ s.m j + 1 ∧
      ReferenceActivationCost a s p j (A.cost (row j) (r j))) :
    ∀ᶠ j in atTop, ReferenceActivationCost a s p j (r j ^ ScheduleInputs.exponent (s.m j)) := by
  have hr : Tendsto r atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hBind, hr.eventually S.indexEventually] with j h hStage
  change A.stage (S.index (r j)) (r j) at hStage
  rw [h.1] at hStage
  exact referenceActivationCost_mono h.2.2
    ((le_abs_self _).trans (hStage.2.2.2.1 _ h.2.1))

/-- The native scalar error is linear in a common order-`p` physical cost
on the exact activation intervals. The constant is uniform over both
references, all active radii and placements of norm at most the bandwidth. -/
theorem referencePath_native_projection_activation_le_cost {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (s : Schedule) {p : ℕ} (hp : p ≤ 27) (B : ℕ → ℝ)
    (hB : ∀ j, 0 ≤ B j) (hCost : ∀ᶠ j in atTop, ReferenceActivationCost a s p j (B j)) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ j, active R j → ∀ i : Bool,
      ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ x : Space3, ‖x‖ ≤ s.band j →
        let z := DS.translate x (native R j (referencePath a i t))
        lpNorm (fun k => nativeRadialPhysicalProject s j z k sc - z k sc) 2 volume ≤
          C * B j / s.band j ^ p := by
  have hOne (i : Bool) : ∃ C ≥ (0 : ℝ), ∀ᶠ j in atTop, ∀ R, active R j →
      ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ x : Space3, ‖x‖ ≤ s.band j →
        let z := DS.translate x (native R j (referencePath a i t))
        lpNorm (fun k => nativeRadialPhysicalProject s j z k sc - z k sc) 2 volume ≤
          C * B j / s.band j ^ p := by
    obtain ⟨K, hK, hBound⟩ :=
      continuation_native_projection_of_slice_decay (g := (a.ref i).g)
    let L := 2 * 4 ^ p / Real.sqrt units.hbar
    refine ⟨3 * K + L, by dsimp [L]; positivity, ?_⟩
    filter_upwards [hCost, radial_mesh_infrared_rate s p] with j hPrice hIR R hR t ht x hx
    let A := (a.ref i).evolution
    let b := s.band j
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    have hb : 1 ≤ b := by dsimp [b]; linarith [s.aperture j, Real.log_nonneg hr]
    have ht' : t ∈ Icc 0 (200 * s.h (j + 4)) :=
      ⟨ht.1, ht.2.trans (activation_relative_le_fourth s hR)⟩
    obtain ⟨hd, hX⟩ := hPrice i t ht'
    refine (hBound A (A.launch 8 + t) s (hB j) (hd 0 (by decide)) (hd 1 (by decide))
      (hd 2 le_rfl) p j R hR x hx).trans ?_
    have hTrunc : 1 / b ^ 27 ≤ 1 / b ^ p :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ hb hp)
    have hLow := mul_le_mul_of_nonneg_left (add_le_add hIR hTrunc) (mul_nonneg hK (hB j))
    have hHigh := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ (2 : ℝ) * 4 ^ p))
      (by positivity : 0 ≤ Real.sqrt units.hbar * b ^ p)
    calc
      _ ≤ K * B j * (2 / b ^ p + 1 / b ^ p) +
          (2 * 4 ^ p * B j) / (Real.sqrt units.hbar * b ^ p) := add_le_add hLow hHigh
      _ = (3 * K + L) * B j / b ^ p := by dsimp only [L, b]; ring
  obtain ⟨C₀, hC₀, h₀⟩ := hOne false
  obtain ⟨C₁, _, h₁⟩ := hOne true
  refine ⟨max C₀ C₁, hC₀.trans (le_max_left _ _), eventually_active_stage_of_eventually ?_⟩
  filter_upwards [h₀, h₁] with j hLeft hRight R hR i t ht x hx
  have hBand : 0 ≤ s.band j ^ p := (pow_pos ((s.slow s.band (by simp)).2.2 j) p).le
  cases i
  · exact (hLeft R hR t ht x hx).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hB j)) hBand)
  · exact (hRight R hR t ht x hx).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hB j)) hBand)

/-- The order-ten cost paid by the clock cap gives an inverse-ninth-band
bound with a single constant for the complete activation comparison. -/
theorem referencePath_native_projection_activation_rate_of_clockCap {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (s : Schedule) (mReg : ℕ → ℕ)
    (hPaid : ∀ᶠ j in atTop,
      ReferenceActivationCost a s 10 j (r j ^ ScheduleInputs.exponent (s.m j)))
    (hReg : ∀ᶠ j in atTop, 0 < mReg j ∧ mReg j ≤ (s.m j + 16)^2 ∧
      (2 : ℝ) ^ (j / mReg j) ≤ s.band j) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ j, active R j → ∀ i : Bool,
      ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ x : Space3, ‖x‖ ≤ s.band j →
        let z := DS.translate x (native R j (referencePath a i t))
        lpNorm (fun k => nativeRadialPhysicalProject s j z k sc - z k sc) 2 volume ≤
          C / s.band j ^ (9 : ℕ) := by
  obtain ⟨C, hC, hProj⟩ := referencePath_native_projection_activation_le_cost a s
    (p := 10) (by decide) (fun j => r j ^ ScheduleInputs.exponent (s.m j))
    (fun j => Real.rpow_nonneg (by unfold r; positivity) _) hPaid
  have hReg' := eventually_active_stage_of_eventually
    (hReg.mono (fun j h _ _ => activation_clockCap_le_band s j (mReg j) h.1 h.2.1 h.2.2))
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hProj, hReg'] with R hP hCap j hR i t ht x hx
  have hb := (s.slow s.band (by simp)).2.2 j
  refine (hP j hR i t ht x hx).trans ?_
  calc
    _ ≤ C * (2 * s.band j) / s.band j ^ (10 : ℕ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hCap j hR) hC) (by positivity)
    _ = 2 * C / s.band j ^ (9 : ℕ) := by
      rw [show (10 : ℕ) = 9 + 1 by rfl, pow_succ]
      field_simp

/-- The Volume IV clock cap pays the order-ten physical cost and supplies the
original inverse-eighth-band scalar error on every actual activation slab.
The two schedule comparisons are explicit and the supplied schedule is used
throughout. -/
theorem referencePath_native_projection_activation_of_clockCap {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (s : Schedule) (mReg : ℕ → ℕ)
    (hPaid : ∀ᶠ j in atTop,
      ReferenceActivationCost a s 10 j (r j ^ ScheduleInputs.exponent (s.m j)))
    (hReg : ∀ᶠ j in atTop, 0 < mReg j ∧ mReg j ≤ (s.m j + 16)^2 ∧
      (2 : ℝ) ^ (j / mReg j) ≤ s.band j) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j → ∀ i : Bool,
      ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ x : Space3, ‖x‖ ≤ s.band j →
        let z := DS.translate x (native R j (referencePath a i t))
        lpNorm (fun k => nativeRadialPhysicalProject s j z k sc - z k sc) 2 volume ≤
          1 / s.band j ^ (8 : ℕ) := by
  apply referencePath_native_projection_activation_of_decay a s 1 (D := 2) (X := 2) (by norm_num)
  filter_upwards [hPaid, hReg] with j hCost hOrder i t ht
  have hCap := activation_clockCap_le_band s j (mReg j) hOrder.1 hOrder.2.1 hOrder.2.2
  obtain ⟨hd, hx⟩ := referenceActivationCost_mono hCost hCap i t ht
  have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hb : 1 ≤ s.band j := by linarith [s.aperture j, Real.log_nonneg hr]
  have hBand : 2 * s.band j ≤ 2 * s.band j ^ (18 : ℕ) :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ hb (by decide : (18 : ℕ) ≠ 0)) (by norm_num)
  exact ⟨fun n hn x l hl => (hd n hn x l hl).trans hBand, by simpa only [pow_one] using hx⟩

end QG.Scalar.Geometry
