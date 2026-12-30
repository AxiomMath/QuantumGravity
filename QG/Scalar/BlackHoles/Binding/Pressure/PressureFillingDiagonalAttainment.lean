import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptLimits
import QG.Scalar.BlackHoles.Records.Memory.Readout

/-! Diagonal selection of fixed-slack families and restriction of finite codes. -/

noncomputable section

open Filter Set QG.ScalarModel
open scoped Classical Topology

namespace QG.Scalar.Binding.PressureFillingDiagonalAttainment

open QG.Scalar.Records (labelIso labelIso_ket)

/-- Bounds at every natural order imply the rapid bound of the canonical
attainment definition, which tests every positive real order. -/
theorem rapid_of_nat_orders {δ : ℝ → ℝ}
    (hOrders : ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, |δ R| ≤ C / R ^ m) :
    rapid atTop id δ := by
  intro p hp
  obtain ⟨m, hm⟩ := exists_nat_gt p
  obtain ⟨C, hC⟩ := hOrders m
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with R hRate hR
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  rw [id_eq, abs_of_nonneg (Real.rpow_nonneg hRpos.le _)]
  calc
    _ ≤ C / R ^ m := hRate
    _ ≤ max 1 C / R ^ m := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
    _ = max 1 C * R ^ (-(m : ℝ)) := by
      rw [Real.rpow_neg hRpos.le, Real.rpow_natCast, div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg hm.le)) (zero_le_one.trans (le_max_left _ _))

/-- A fixed stage eventually admits the coefficient-one decay bound at
its own order, by applying its rapid estimate one order higher. -/
private theorem eventually_stage_rate {δ : ℝ → ℝ} (hRapid : rapid atTop id δ) (n : ℕ) :
    ∀ᶠ R : ℝ in atTop, |δ R| ≤ R ^ (-(n : ℝ)) := by
  obtain ⟨C, hC, hRate⟩ := hRapid ((n : ℝ) + 1) (by positivity)
  filter_upwards [hRate, eventually_ge_atTop (max 1 C)] with R hRateR hR
  have hRpos : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
  have hOrder : -((n : ℝ) + 1) = -(n : ℝ) - 1 := by ring
  rw [id_eq, abs_of_nonneg (Real.rpow_nonneg hRpos.le _), hOrder, Real.rpow_sub_one hRpos.ne'] at hRateR
  calc
    _ ≤ C * (R ^ (-(n : ℝ)) / R) := hRateR
    _ = (C / R) * R ^ (-(n : ℝ)) := by ring
    _ ≤ 1 * R ^ (-(n : ℝ)) := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hRpos).mpr (by simpa only [one_mul] using (le_max_right 1 C).trans hR))
      (Real.rpow_nonneg hRpos.le _)
    _ = _ := one_mul _

/-- A single increasing stage traverses eventual witness families and
retains rapid decay for the selected errors. -/
theorem exists_attainment_stage (ready : ℕ → ℝ → Prop) (defect : ℕ → ℝ → ℝ)
    (hReady : ∀ n, ∀ᶠ R : ℝ in atTop, ready n R)
    (hOrder : ∀ n, ∀ᶠ R : ℝ in atTop, |defect n R| ≤ R ^ (-(n : ℝ))) :
    ∃ stage : ℝ → ℕ, Monotone stage ∧ Tendsto stage atTop atTop ∧
      (∀ R, stage R ≤ receiptStage R) ∧ rapid atTop id (fun R => defect (stage R) R) ∧
      ∀ᶠ R : ℝ in atTop, ready (stage R) R := by
  have hFixed (n : ℕ) : ∃ T : ℝ, ∀ R ≥ T, ready n R ∧ |defect n R| ≤ R ^ (-(n : ℝ)) :=
    eventually_atTop.mp ((hReady n).and (hOrder n))
  choose threshold hThreshold using hFixed
  let stage (R : ℝ) := Nat.findGreatest (fun n => threshold n ≤ R) (receiptStage R)
  have hMonotone : Monotone stage := fun _ _ h =>
    Nat.findGreatest_mono (fun _ hn => hn.trans h) (receiptStage_monotone h)
  have hTop : Tendsto stage atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [receiptStage_top.eventually_ge_atTop n, eventually_ge_atTop (threshold n)]
      with R hn hR
    exact Nat.le_findGreatest hn hR
  have hStage : ∀ᶠ R : ℝ in atTop, ready (stage R) R ∧
      |defect (stage R) R| ≤ R ^ (-(stage R : ℝ)) := by
    filter_upwards [eventually_ge_atTop (threshold 0)] with R hR
    exact hThreshold (stage R) R (Nat.findGreatest_spec (P := fun n => threshold n ≤ R)
      (Nat.zero_le (receiptStage R)) hR)
  refine ⟨stage, hMonotone, hTop, fun R => Nat.findGreatest_le (receiptStage R), ?_, hStage.mono fun _ h => h.1⟩
  intro p hp
  obtain ⟨m, hm⟩ := exists_nat_gt p
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [hStage, hTop.eventually_ge_atTop m, eventually_ge_atTop (1 : ℝ)] with R hR hStageR hLarge
  have hOrder : p ≤ (stage R : ℝ) := hm.le.trans (Nat.cast_le.mpr hStageR)
  rw [id_eq, one_mul, abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hLarge) _)]
  exact hR.2.trans (Real.rpow_le_rpow_of_exponent_le hLarge (neg_le_neg hOrder))

private def attainmentSlack (n : ℕ) : ℝ := (((n + 1 : ℕ) : ℝ))⁻¹

private theorem attainmentSlack_pos (n : ℕ) : 0 < attainmentSlack n := by
  dsimp [attainmentSlack]
  positivity

private theorem eventually_nat_order_cost (C : ℝ) (n : ℕ) :
    ∀ᶠ R : ℝ in atTop, |C / R ^ (n + 1)| ≤ R ^ (-(n : ℝ)) := by
  filter_upwards [eventually_ge_atTop (max 1 |C|)] with R hR
  have hRpos : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
  rw [abs_div, abs_of_nonneg (pow_nonneg hRpos.le _), pow_succ, Real.rpow_neg hRpos.le, Real.rpow_natCast]
  calc
    _ = (|C| / R) * (R ^ n)⁻¹ := by ring
    _ ≤ 1 * (R ^ n)⁻¹ := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hRpos).mpr (by simpa only [one_mul] using (le_max_right 1 |C|).trans hR))
      (by positivity)
    _ = _ := one_mul _

private theorem assemble_diagonal_attainment (W : ℝ → Type*) (P : ∀ R : ℝ, ℝ → ℝ → W R → Prop)
    (δ : ℕ → ℝ → ℝ)
    (hReady : ∀ n, ∀ᶠ R : ℝ in atTop, ∃ w : W R, P R (attainmentSlack n) (δ n R) w)
    (hOrder : ∀ n, ∀ᶠ R : ℝ in atTop, |δ n R| ≤ R ^ (-(n : ℝ))) :
    ∃ (R₀ : ℝ) (η δ : ℝ → ℝ) (w : ∀ R, R₀ ≤ R → W R),
      (∀ R, 0 < η R) ∧ Tendsto η atTop (𝓝 0) ∧ rapid atTop id δ ∧
      ∀ R hR, P R (η R) (δ R) (w R hR) := by
  have hSlackZero : Tendsto attainmentSlack atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  obtain ⟨stage, _, hTop, _, hDefect, hWitness⟩ :=
    exists_attainment_stage (fun n R => ∃ w : W R, P R (attainmentSlack n) (δ n R) w) δ hReady hOrder
  obtain ⟨R₀, hFinal⟩ := eventually_atTop.mp hWitness
  refine ⟨R₀, fun R => attainmentSlack (stage R), fun R => δ (stage R) R,
    fun R hR => Classical.choose (hFinal R hR), fun R => attainmentSlack_pos (stage R), hSlackZero.comp hTop,
    hDefect, fun R hR => Classical.choose_spec (hFinal R hR)⟩

/-- Select one dependent family of the original witnesses. The slack tends
to zero and the selected defect is rapid. The witness predicate can include
exact physical identities and estimates quantified over its whole range. -/
theorem exists_diagonal_attainment (W : ℝ → Type*) (P : ∀ R : ℝ, ℝ → ℝ → W R → Prop)
    (hFixed : ∀ η > (0 : ℝ), ∃ δ : ℝ → ℝ, rapid atTop id δ ∧
      ∀ᶠ R : ℝ in atTop, ∃ w : W R, P R η (δ R) w) :
    ∃ (R₀ : ℝ) (η δ : ℝ → ℝ) (w : ∀ R, R₀ ≤ R → W R),
      (∀ R, 0 < η R) ∧ Tendsto η atTop (𝓝 0) ∧ rapid atTop id δ ∧
      ∀ R hR, P R (η R) (δ R) (w R hR) := by
  choose δ hRapid hReady using fun n => hFixed (attainmentSlack n) (attainmentSlack_pos n)
  exact assemble_diagonal_attainment W P δ hReady (fun n => eventually_stage_rate (hRapid n) n)

/-- The diagonal also accepts eventual witnesses with separate constants
for each order. It keeps the actual defect argument of each selected
witness together with every condition in the predicate. -/
theorem exists_diagonal_attainment_from_orders (W : ℝ → Type*) (P : ∀ R : ℝ, ℝ → ℝ → W R → Prop)
    (hFixed : ∀ η > (0 : ℝ), ∀ m : ℕ, ∃ C : ℝ,
      ∀ᶠ R : ℝ in atTop, ∃ w : W R, P R η (C / R ^ m) w) :
    ∃ (R₀ : ℝ) (η δ : ℝ → ℝ) (w : ∀ R, R₀ ≤ R → W R),
      (∀ R, 0 < η R) ∧ Tendsto η atTop (𝓝 0) ∧ rapid atTop id δ ∧
      ∀ R hR, P R (η R) (δ R) (w R hR) := by
  choose C hReady using fun n => hFixed (attainmentSlack n) (attainmentSlack_pos n) (n + 1)
  exact assemble_diagonal_attainment W P (fun n R => C n / R ^ (n + 1)) hReady
    (fun n => eventually_nat_order_cost (C n) n)

/-- A fallback below the eventual radius gives the total dependent family
used in the statement of canonical attainment. -/
theorem exists_diagonal_total_attainment (W : ℝ → Type*) (P : ∀ R : ℝ, ℝ → ℝ → W R → Prop)
    (fallback : ∀ R, W R)
    (hFixed : ∀ η > (0 : ℝ), ∃ δ : ℝ → ℝ, rapid atTop id δ ∧
      ∀ᶠ R : ℝ in atTop, ∃ w : W R, P R η (δ R) w) :
    ∃ (η δ : ℝ → ℝ) (w : ∀ R, W R),
      (∀ R, 0 < η R) ∧ Tendsto η atTop (𝓝 0) ∧ rapid atTop id δ ∧
      ∀ᶠ R : ℝ in atTop, P R (η R) (δ R) (w R) := by
  obtain ⟨R₀, η, δ, w, hη, hZero, hRapid, hWitness⟩ := exists_diagonal_attainment W P hFixed
  refine ⟨η, δ, fun R => if hR : R₀ ≤ R then w R hR else fallback R, hη, hZero, hRapid, ?_⟩
  filter_upwards [eventually_ge_atTop R₀] with R hR
  simpa only [dite_eq_left hR] using hWitness R hR

/-- Rounding down the exponential of the target logarithm loses at most
the logarithm of two, and yields a positive subdimension of the code. -/
theorem floor_exp_log_window {d : ℕ} (hd : 0 < d) {y : ℝ}
    (hy : 0 ≤ y) (hTarget : y ≤ Real.log (d : ℝ)) :
    let d' := ⌊Real.exp y⌋₊
    1 ≤ d' ∧ d' ≤ d ∧ Real.log (d' : ℝ) ∈ Icc (y - Real.log 2) y := by
  intro d'
  have hOne : 1 ≤ d' := (Nat.le_floor_iff (Real.exp_nonneg y)).mpr (by
    simpa only [Nat.cast_one] using Real.one_le_exp hy)
  have hFloor : (d' : ℝ) ≤ Real.exp y := Nat.floor_le (Real.exp_nonneg y)
  have hExp : Real.exp y ≤ (d : ℝ) :=
    (Real.exp_le_exp.mpr hTarget).trans_eq (Real.exp_log (Nat.cast_pos.mpr hd))
  have hFloorPos : 0 < (d' : ℝ) := Nat.cast_pos.mpr hOne
  have hHalf : Real.exp y / 2 ≤ (d' : ℝ) := by
    have hOne' : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hOne
    have hNext : Real.exp y < (d' : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hOne', hNext]
  refine ⟨hOne, Nat.cast_le.mp (hFloor.trans hExp), ?_, ?_⟩
  · have hLog := Real.log_le_log (div_pos (Real.exp_pos y) (by norm_num : (0 : ℝ) < 2)) hHalf
    rwa [Real.log_div (Real.exp_pos y).ne' (by norm_num), Real.log_exp] at hLog
  · simpa only [Real.log_exp] using Real.log_le_log hFloorPos hFloor

/-- Restrict a code to its first `d'` coordinates through the original
label isometry. -/
def restrictCode {H : Hilbert} {d d' : ℕ} (V : Iso (Dits d) H) (hFit : d' ≤ d) :
    Iso (Dits d') H :=
  V.comp (labelIso (Fin.castLEEmb hFit))

@[simp] theorem restrictCode_ket {H : Hilbert} {d d' : ℕ} (V : Iso (Dits d) H)
    (hFit : d' ≤ d) (j : Fin d') :
    restrictCode V hFit (ket j) = V (ket (Fin.castLE hFit j)) := by
  exact congrArg V (labelIso_ket (Fin.castLEEmb hFit) j)

theorem restrictCode_range {H : Hilbert} {d d' : ℕ} (V : Iso (Dits d) H) (hFit : d' ≤ d) :
    range (restrictCode V hFit) ⊆ range V := by
  rintro _ ⟨w, rfl⟩
  exact ⟨labelIso (Fin.castLEEmb hFit) w, rfl⟩

/-- A defect bound on the full original code survives restriction with the
same constant, since the labelled inclusion preserves the input norm. -/
theorem restrictCode_defect_le {H : Hilbert} {d d' : ℕ} (V : Iso (Dits d) H)
    (hFit : d' ≤ d) {defect : H.E → ℝ} {δ : ℝ}
    (hBound : ∀ u, defect (V u) ≤ δ * ‖u‖) (u : (Dits d').E) :
    defect (restrictCode V hFit u) ≤ δ * ‖u‖ := by
  change defect (V (labelIso (Fin.castLEEmb hFit) u)) ≤ _
  simpa only [LinearIsometry.norm_map] using
    hBound (labelIso (Fin.castLEEmb hFit) u)

/-- An available code can be trimmed to the requested logarithmic window
with its retained columns and all inherited range predicates intact. -/
theorem trim_code_to_log_rank {H : Hilbert} {d : ℕ} (V : Iso (Dits d) H)
    (hd : 0 < d) {y : ℝ} (hy : 0 ≤ y) (hTarget : y ≤ Real.log (d : ℝ)) :
    ∃ (d' : ℕ) (hFit : d' ≤ d) (U : Iso (Dits d') H),
      1 ≤ d' ∧ Real.log (d' : ℝ) ∈ Icc (y - Real.log 2) y ∧
      (∀ j, U (ket j) = V (ket (Fin.castLE hFit j))) ∧ range U ⊆ range V := by
  obtain ⟨hOne, hFit, hLog⟩ := floor_exp_log_window hd hy hTarget
  exact ⟨⌊Real.exp y⌋₊, hFit, restrictCode V hFit, hOne, hLog,
    restrictCode_ket V hFit, restrictCode_range V hFit⟩

end QG.Scalar.Binding.PressureFillingDiagonalAttainment
