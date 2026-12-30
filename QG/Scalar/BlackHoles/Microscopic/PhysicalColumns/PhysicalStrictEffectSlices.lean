import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictInstalledMenu
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictSourceFactor

/-! Grouped source slices of the placed, retained clock column on the routed frontier. -/

noncomputable section

open MeasureTheory
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (terminalMeasure)
open scoped Classical InnerProductSpace Matrix

namespace QG.Scalar.Microscopic.PhysicalStrictInstalledMenu.FrontierClock

open PhysicalStrictOmission (History HistoryAt weight)
open QG.Scalar.Evaporation.ClockFiniteColumns (BodyClock BodyDim)
open QG.Scalar.Evaporation.ClockEntangledMean (GridWord gridContact)
open QG.Scalar.Evaporation.ScalarBypass (Body mix)
open StrictMixerPath

variable {s : IdleLaw.Setting} {d : Mesh s} {D : Allocation d}
  {J : Finset ℕ} {frame : Measure Mat3} {fibre : QG.Scalar.Evaporation.ClockTest → Hilbert}
  (P : FrontierClock D J frame fibre) (F : Barrier)

local notation "Dim" => BodyDim d (J := J)
local notation "Output" => (fun j => Lp (Hilbert.E (fibre j)) 2 (terminalMeasure frame))
local notation "Sector" => (fun j t => Body (Dim t) (Hilbert.E (FrontierClock.spectator P j t)))

variable (j : QG.Scalar.Evaporation.ClockTest) (r : J)

private def visits (t : J) (i : HistoryAt P.family t) : Prop :=
  P.accept j i.val.val ∧ r ∈ (P.path j t i).sources

private abbrev Visitors (t : J) := {i : HistoryAt P.family t // P.visits j r t i}

private def split {t : J} (i : P.Visitors j r t) : SourceSplit (P.path j t i.val) r :=
  splitSource _ i.property.2

/-- One coordinate for each distinct retained prefix at the redrawn source. -/
def effectPrefixes : Finset (StrictMixerPath GridWord P.start r) :=
  Finset.univ.biUnion fun t : J => Finset.univ.image fun i : P.Visitors j r t =>
    (P.split j r i).prefixPath

private def prefixIndex {t : J} (i : P.Visitors j r t) : P.effectPrefixes j r :=
  ⟨(P.split j r i).prefixPath, Finset.mem_biUnion.mpr
    ⟨t, Finset.mem_univ _, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩⟩

/-- In each prefix block the spectator retains all original incident body indices. -/
def effectSpectator : Hilbert where
  E := PiLp 2 (fun _ : P.effectPrefixes j r × Fin (Dim P.start) => ℂ)

/-- The exact prefix matrix entries, with a shared block for each distinct prefix. -/
def effectActive (z : MixerTuple Dim) : Body (Dim r) (P.effectSpectator j r).E :=
  WithLp.toLp 2 fun k => WithLp.toLp 2 fun x =>
    amplitude (gridContact D F) x.1.val z k x.2

private def tailMatrix (z : MixerTuple Dim) {t : J} (i : P.Visitors j r t) :
    Matrix (Fin (Dim t)) (Fin (Dim r)) ℂ :=
  let c := P.split j r i
  amplitude (gridContact D F) c.suffix z * gridContact D F r c.next c.edge

private def prefixEntry (x : P.effectPrefixes j r × Fin (Dim P.start)) (k : Fin (Dim r)) :
    Body (Dim r) (P.effectSpectator j r).E →L[ℂ] ℂ :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : P.effectPrefixes j r × Fin (Dim P.start) => ℂ) x).comp
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin (Dim r) => (P.effectSpectator j r).E) k)

private theorem prefixEntry_mix (z : MixerTuple Dim) (u : LevelMixer (Dim r))
    (x : P.effectPrefixes j r × Fin (Dim P.start)) (k : Fin (Dim r)) :
    P.prefixEntry j r x k (mix u (P.effectActive F j r z)) =
      ∑ l, u.val k l * amplitude (gridContact D F) x.1.val z l x.2 := by
  let read := PiLp.proj (𝕜 := ℂ) 2 (fun _ : P.effectPrefixes j r × Fin (Dim P.start) => ℂ) x
  let entries (l : Fin (Dim r)) : PiLp 2 (fun _ : P.effectPrefixes j r × Fin (Dim P.start) => ℂ) :=
    WithLp.toLp 2 fun y => amplitude (gridContact D F) y.1.val z l y.2
  change read (∑ l, u.val k l • entries l) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => map_smul read (u.val k l) (entries l)

private def suffixPath (z : MixerTuple Dim) {t : J} (i : P.Visitors j r t) :
    Body (Dim r) (P.effectSpectator j r).E →L[ℂ] Sector j t :=
  ∑ a : Fin (Dim P.start), ∑ k : Fin (Dim r),
    (P.prefixEntry j r (P.prefixIndex j r i, a) k).smulRight
      (WithLp.toLp 2 fun b => P.tailMatrix F j r z i b k • P.sections j t i.val a)

/-- Apply the original departing contact and suffix, followed by placement
in the same terminal space as the full clock test. -/
def effectSuffix (z : MixerTuple Dim) : Body (Dim r) (P.effectSpectator j r).E →L[ℂ] Output j :=
  (P.place j).toContinuousLinearMap.comp
    ((PiLp.continuousLinearEquiv 2 ℂ (Sector j)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun t => ∑ i : P.Visitors j r t, P.suffixPath F j r z i))

private def maskedSections (keep : QG.Scalar.Evaporation.ClockTest → (t : J) → HistoryAt P.family t → Prop)
    (q : QG.Scalar.Evaporation.ClockTest) (t : J) (i : HistoryAt P.family t) (a : Fin (Dim P.start)) :
    (P.spectator q t).E :=
  if keep q t i then P.sections q t i a else 0

/-- The original incident sections restricted to the retained histories. -/
def retainedSections := P.maskedSections fun q _ i => P.accept q i.val.val
private def bypassSections := P.maskedSections fun q t i =>
  P.accept q i.val.val ∧ r ∉ (P.path q t i).sources

/-- The retained histories which do not visit the redrawn source. -/
def effectBypass (z : MixerTuple Dim) : Output j :=
  P.place j (QG.Scalar.Evaporation.ClockFiniteColumns.column D F P.path (P.bypassSections r) j z)

private theorem suffixPath_mix (z : MixerTuple Dim) (u : LevelMixer (Dim r))
    {t : J} (i : P.Visitors j r t) :
    P.suffixPath F j r z i (mix u (P.effectActive F j r z)) =
      QG.Scalar.Evaporation.ClockEntangledMean.column (gridContact D F) (P.path j t) (P.sections j t) i.val
        (Function.update z r u) := by
  let c := P.split j r i
  have hc := c.amplitude_update (gridContact D F) z u
  rw [QG.Scalar.Evaporation.ClockEntangledMean.column, hc, Matrix.mul_assoc]
  apply PiLp.ext
  intro b
  simp only [suffixPath, sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, WithLp.ofLp_smul, Pi.smul_apply,
    prefixEntry_mix, prefixIndex, tailMatrix, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul, mul_comm]

private theorem masked_column_apply
    (keep : QG.Scalar.Evaporation.ClockTest → (t : J) → HistoryAt P.family t → Prop)
    (z : MixerTuple Dim) (t : J) :
    QG.Scalar.Evaporation.ClockFiniteColumns.column D F P.path (P.maskedSections keep) j z t =
      ∑ i : HistoryAt P.family t, if keep j t i then
        QG.Scalar.Evaporation.ClockEntangledMean.column (gridContact D F) (P.path j t) (P.sections j t) i z
      else 0 := by
  change (∑ i : HistoryAt P.family t, _) = _
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : keep j t i
  · simp [QG.Scalar.Evaporation.ClockEntangledMean.column, maskedSections, hi]
  · apply PiLp.ext
    intro k
    simp [QG.Scalar.Evaporation.ClockEntangledMean.column, maskedSections, hi, PiLp.zero_apply]

private theorem kept_update (z : MixerTuple Dim) (u : LevelMixer (Dim r)) :
    P.retained F j (Function.update z r u) =
      P.effectBypass F j r z + P.effectSuffix F j r z (mix u (P.effectActive F j r z)) := by
  change P.place j (QG.Scalar.Evaporation.ClockFiniteColumns.column D F P.path P.retainedSections j
    (Function.update z r u)) = _
  unfold effectBypass effectSuffix
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [← map_add]
  congr 1
  apply PiLp.ext
  intro t
  simp only [PiLp.add_apply, ContinuousLinearEquiv.coe_coe, PiLp.coe_symm_continuousLinearEquiv,
    ContinuousLinearMap.pi_apply, sum_apply, suffixPath_mix]
  rw [retainedSections, bypassSections, masked_column_apply, masked_column_apply]
  have hvisits := Finset.sum_subtype_eq_sum_filter
    (s := (Finset.univ : Finset (HistoryAt P.family t))) (p := P.visits j r t)
    (fun i => QG.Scalar.Evaporation.ClockEntangledMean.column (gridContact D F) (P.path j t) (P.sections j t) i
      (Function.update z r u))
  rw [← Finset.subtype_univ (P.visits j r t), hvisits, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ha : P.accept j i.val.val
  · by_cases hr : r ∈ (P.path j t i).sources
    · simp [ha, hr, visits]
    · simp only [ha, hr, visits, not_false_eq_true, and_true,
        and_false, ite_true, ite_false, add_zero, QG.Scalar.Evaporation.ClockEntangledMean.column]
      rw [amplitude_update_of_not_mem_sources _ _ hr]
  · simp [ha, visits]

/-- The slice of the actual retained output, on the original coordinate update. -/
def effectSlice (z : MixerTuple Dim) :
    QG.Scalar.Evaporation.ScalarProductVariance.EffectSlice r (P.retained F j) z where
  spectator := P.effectSpectator j r
  suffix := P.effectSuffix F j r z
  active := P.effectActive F j r z
  bypass := P.effectBypass F j r z
  column_eq u := by
    rw [show (fun a b : J => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq J)
      from Subsingleton.elim _ _]
    exact P.kept_update F j r z u

/-- The grouped active norm counts each exact prefix once. -/
theorem effectActive_norm_sq (z : MixerTuple Dim) :
    ‖P.effectActive F j r z‖ ^ 2 =
      ∑ k : Fin (Dim r), ∑ x : P.effectPrefixes j r × Fin (Dim P.start),
        ‖amplitude (gridContact D F) x.1.val z k x.2‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro k _
  let v : PiLp 2 (fun _ : P.effectPrefixes j r × Fin (Dim P.start) => ℂ) :=
    P.effectActive F j r z k
  exact PiLp.norm_sq_eq_of_L2 _ v

/-- The raw incident matrix carries the full entrance identity whenever
the empty prefix is present. -/
theorem dim_le_effectActive_start_norm_sq
    (h : StrictMixerPath.nil ∈ P.effectPrefixes j P.start) (z : MixerTuple Dim) :
    (Dim P.start : ℝ) ≤ ‖P.effectActive F j P.start z‖ ^ 2 := by
  rw [P.effectActive_norm_sq F j P.start z]
  calc
    (Dim P.start : ℝ) = ∑ _ : Fin (Dim P.start), (1 : ℝ) := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun k _ => ?_
      let x : P.effectPrefixes j P.start × Fin (Dim P.start) := (⟨.nil, h⟩, k)
      have hx : ‖amplitude (gridContact D F) x.1.val z k x.2‖ ^ 2 = 1 := by
        simp [x, StrictMixerPath.amplitude]
      rw [← hx]
      exact Finset.single_le_sum
        (f := fun y : P.effectPrefixes j P.start × Fin (Dim P.start) =>
          ‖amplitude (gridContact D F) y.1.val z k y.2‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ x)

/-- Section cost on a fixed subset of the original terminal histories. -/
def sectionCost (keep : (t : J) → HistoryAt P.family t → Prop) : ℝ :=
  ∑ t, ∑ i : HistoryAt P.family t, if keep t i then
    weight D F i.val.val * ∑ a, ‖P.sections j t i a‖ ^ 2 else 0

private theorem placed_masked_integral_norm_sq
    (keep : QG.Scalar.Evaporation.ClockTest → (t : J) → HistoryAt P.family t → Prop) :
    (∫ z, ‖P.place j (QG.Scalar.Evaporation.ClockFiniteColumns.column D F P.path (P.maskedSections keep) j z)‖ ^ 2
      ∂mixerTupleHaar Dim) = P.sectionCost F j (keep j) := by
  simp_rw [(P.place j).norm_map]
  rw [QG.Scalar.Evaporation.ClockFiniteColumns.integral_norm_sq D F P.path _ P.path_injective j]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro i _
  have hw : (numericalWeight (gridContact D F) (P.path j t i)).re = weight D F i.val.val :=
    congrArg (weight D F) (PhysicalStrictOmission.pathAt_history i)
  by_cases hi : keep j t i <;> simp [maskedSections, hw, hi]

/-- The squared retained norm has the original numerical weights, after the
isometric placement in the measured terminal space. -/
theorem retained_integral_norm_sq :
    (∫ z, ‖P.retained F j z‖ ^ 2 ∂mixerTupleHaar Dim) =
      P.sectionCost F j (fun _ i => P.accept j i.val.val) :=
  P.placed_masked_integral_norm_sq F j (fun q _ i => P.accept q i.val.val)

/-- The same squared mean with the additional fixed bypass mask. -/
theorem bypass_integral_norm_sq :
    (∫ z, ‖P.effectBypass F j r z‖ ^ 2 ∂mixerTupleHaar Dim) =
      P.sectionCost F j (fun t i => P.accept j i.val.val ∧ r ∉ (P.path j t i).sources) :=
  P.placed_masked_integral_norm_sq F j (fun q t i =>
    P.accept q i.val.val ∧ r ∉ (P.path q t i).sources)

private theorem sectionCost_le (hs : 0 < spacing s)
    (keep : (t : J) → HistoryAt P.family t → Prop) {M : ℝ} (hM : 0 ≤ M)
    (hsection : ∀ t i, keep t i → ∑ a, ‖P.sections j t i a‖ ^ 2 ≤ M) :
    P.sectionCost F j keep ≤ M := by
  calc
    _ ≤ ∑ t, ∑ i : HistoryAt P.family t, M * weight D F i.val.val := by
      apply Finset.sum_le_sum
      intro t _
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : keep t i
      · rw [ite_eq_left hi, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hsection t i hi) (PhysicalStrictOmission.weight_nonneg D F _)
      · rw [ite_eq_right hi]
        exact mul_nonneg hM (PhysicalStrictOmission.weight_nonneg D F _)
    _ = M * ∑ p ∈ P.family, weight D F p := by
      simp_rw [← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_coe_sort P.family (weight D F)]
      exact Fintype.sum_fiberwise (fun i : P.family => i.val.1) (fun i => weight D F i.val)
    _ ≤ M := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (PhysicalStrictOmission.histories_weight_le_one D F hs P.stop P.depth) hM

theorem retained_integral_norm_sq_le (hs : 0 < spacing s) {M : ℝ} (hM : 0 ≤ M)
    (hsection : ∀ t (i : HistoryAt P.family t), P.accept j i.val.val →
      ∑ a, ‖P.sections j t i a‖ ^ 2 ≤ M) :
    (∫ z, ‖P.retained F j z‖ ^ 2 ∂mixerTupleHaar Dim) ≤ M := by
  rw [P.retained_integral_norm_sq F j]
  exact P.sectionCost_le F j hs _ hM hsection

theorem bypass_integral_norm_sq_le (hs : 0 < spacing s) {M : ℝ} (hM : 0 ≤ M)
    (hsection : ∀ t (i : HistoryAt P.family t), P.accept j i.val.val →
      r ∉ (P.path j t i).sources → ∑ a, ‖P.sections j t i a‖ ^ 2 ≤ M) :
    (∫ z, ‖P.effectBypass F j r z‖ ^ 2 ∂mixerTupleHaar Dim) ≤ M := by
  rw [P.bypass_integral_norm_sq F j r]
  exact P.sectionCost_le F j hs _ hM fun t i h => hsection t i h.1 h.2

private theorem kept_continuous : Continuous (P.retained F j) :=
  (P.place j).continuous.comp (QG.Scalar.Evaporation.ClockFiniteColumns.column_continuous D F P.path P.retainedSections j)

/-- The real scalar mean in the bias term of the effect allowance. -/
def effectMean (B : Output j →L[ℂ] Output j) : ℝ :=
  ∫ z, (⟪P.retained F j z, B (P.retained F j z)⟫_ℂ).re ∂mixerTupleHaar Dim

/-- A placed effect always has this coarse deterministic mean bound. -/
theorem abs_effectMean_le (B : Output j →L[ℂ] Output j) :
    |P.effectMean F j B| ≤ ‖B‖ * P.sectionCost F j (fun _ i => P.accept j i.val.val) := by
  have hkeep := P.kept_continuous F j
  have hread := Complex.continuous_re.comp (hkeep.inner (B.continuous.comp hkeep))
  have hsq := (hkeep.norm.pow 2).const_mul ‖B‖
  unfold effectMean
  refine abs_integral_le_integral_abs.trans ((integral_mono
    (hread.abs.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hsq.integrable_of_hasCompactSupport (.of_compactSpace _)) ?_).trans_eq ?_)
  · intro z
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    change ‖P.retained F j z‖ * ‖B (P.retained F j z)‖ ≤ ‖B‖ * ‖P.retained F j z‖ ^ 2
    exact (mul_le_mul_of_nonneg_left (B.le_opNorm (P.retained F j z))
      (norm_nonneg (P.retained F j z))).trans_eq (by ring)
  · rw [integral_const_mul]
    change ‖B‖ * (∫ z, ‖P.retained F j z‖ ^ 2 ∂mixerTupleHaar Dim) = _
    rw [P.retained_integral_norm_sq F j]

/-- The terminal charge effect gives an exact scalar mean when its read
agrees with the placed operator on this retained column. -/
theorem effectMean_eq_terminal (B : Output j →L[ℂ] Output j)
    (C : ∀ t, (P.spectator j t).E →L[ℂ] (P.spectator j t).E)
    (hread : ∀ z, ⟪P.retained F j z, B (P.retained F j z)⟫_ℂ =
      QG.Scalar.Evaporation.ClockFiniteColumns.expectation D F P.path P.retainedSections j C z) :
    P.effectMean F j B = (∑ t, ∑ i : HistoryAt P.family t, if P.accept j i.val.val then
      numericalWeight (gridContact D F) (P.path j t i) *
        ∑ a, ⟪P.sections j t i a, C t (P.sections j t i a)⟫_ℂ else 0).re := by
  let read (z : MixerTuple Dim) := ⟪P.retained F j z, B (P.retained F j z)⟫_ℂ
  have hc : Continuous read :=
    (P.kept_continuous F j).inner (B.continuous.comp (P.kept_continuous F j))
  have hi : Integrable read (mixerTupleHaar Dim) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∫ z, RCLike.re (read z) ∂mixerTupleHaar Dim) = _
  rw [integral_re hi]
  change (∫ z, read z ∂mixerTupleHaar Dim).re = _
  simp_rw [show ∀ z, read z = _ from hread]
  rw [QG.Scalar.Evaporation.ClockFiniteColumns.integral_expectation D F P.path P.retainedSections P.path_injective j C]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro i _
  by_cases ha : P.accept j i.val.val <;> simp [retainedSections, maskedSections, ha]

/-- The retained variance estimate with the actual norms of the grouped slice. The supplied
per-source budgets are uniform over mixer draws. -/
theorem retained_effect_variance_le (B : Output j →L[ℂ] Output j)
    (dimension_ge : ∀ i : J, 2 ≤ Dim i) {budget : J → ℝ}
    (hbudget : ∀ i z,
      let T := P.effectSuffix F j i z
      let v := P.effectActive F j i z
      let b := P.effectBypass F j i z
      3 * ((Dim i : ℝ) * ‖T.adjoint.comp (B.comp T)‖ ^ 2 * ‖v‖ ^ 4 /
        ((Dim i : ℝ) ^ 2 - 1) + 2 * (‖B‖ ^ 2 * ‖T‖ ^ 2 * ‖b‖ ^ 2 * ‖v‖ ^ 2) /
          (Dim i : ℝ)) ≤ budget i) :
    (∫ z, ((⟪P.retained F j z, B (P.retained F j z)⟫_ℂ).re - P.effectMean F j B) ^ 2
      ∂mixerTupleHaar Dim) ≤ ∑ i, budget i :=
  QG.Scalar.Evaporation.ScalarProductVariance.retained_effect_variance (P.kept_continuous F j)
    B (P.effectSlice F j) dimension_ge hbudget

/-- Supply the physical effect budget using the concrete grouped slice and
the existing omission estimate. Bounds here are uniform over mixer draws. -/
def effectAllowance (B : Output j →L[ℂ] Output j) (target radius bias : ℝ)
    (omission : P.OmissionAllowance F j)
    (dimension_ge : ∀ i : J, 2 ≤ Dim i)
    (suffix_le : ∀ i z, ‖P.effectSuffix F j i z‖ ≤ 1)
    (active_le : ∀ i z, ‖P.effectActive F j i z‖ ≤ 1)
    (bypass_le : ∀ i z, ‖P.effectBypass F j i z‖ ≤ 1)
    (actual_le : ∀ z, ‖(P.tests F).actual j z‖ ≤ radius)
    (retained_le : ∀ z, ‖P.retained F j z‖ ≤ radius)
    (bias_le : (P.effectMean F j B - target) ^ 2 ≤ bias) : P.EffectAllowance F j B target where
  omission := omission
  radius := radius
  bias := bias
  slice := P.effectSlice F j
  dimension_ge := dimension_ge
  suffix_le := suffix_le
  active_le := active_le
  bypass_le := bypass_le
  actual_le := actual_le
  retained_le := retained_le
  bias_le := bias_le

end QG.Scalar.Microscopic.PhysicalStrictInstalledMenu.FrontierClock
