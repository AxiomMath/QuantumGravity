import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeBandTail

/-! The active-read condition on both scheduled scalar paths. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry NativePlaneLocality
open QG.Scalar.Integration (ScheduleInputs)
open private active_real_pos from QG.Scalar.Geometry.Radial.Mesh.RadialActivationDates

set_option maxHeartbeats 1300000

/-- With a common finite installed probe list, the actual projected
probe power outside the bandwidth is bounded by a constant times the
inverse square of that bandwidth. A common positive edge then excludes
all strictly active reads there, for both the fitted and reference paths. -/
theorem regularHeatScheduledTube_exterior_power {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {s : Schedule} (P : FittedPath s a) (S : ∀ j, Stage s j) (mReg : ℕ → ℕ)
    {m : ℕ} (p : Fin m → Amp) (identify : ∀ j, Fin (S j).count → Fin m)
    (hCount : ∀ j, (S j).count ≤ m)
    (hProbes : ∀ q, Annular (p q) ∧ radialScalar (p q) ∧ scalar (p q) = p q)
    (hIdentify : ∀ j q, (S j).probe q = p (identify j q))
    (hCost : ∀ᶠ j in atTop, ReferenceActivationCost a s 10 j
      (r j ^ ScheduleInputs.exponent (s.m j)))
    (hReg : ∀ᶠ j in atTop, 0 < mReg j ∧ mReg j ≤ (s.m j + 16)^2 ∧
      (2 : ℝ) ^ (j / mReg j) ≤ s.band j)
    (hProj : ∀ᶠ j in atTop, ∀ z : Amp, Amplitude z →
      scalar ((S j).project z) = scalar (nativeRadialPhysicalProject s j z))
    (hAmp : ∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      lpNorm (fun k => toAmp units (P.z i R t - referencePath a i t) k sc) 2 volume ≤ R⁻¹) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ R in atTop, ∀ j, active R j → ∀ (i f : Bool),
      ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ y ∉ closedBall (0 : Space3) (s.band j),
      let z := native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)
      probePower (S j).probe ((S j).project (DS.translate y z)) ≤ K / s.band j ^ (2 : ℕ) := by
  classical
  have hOne (q : Fin m) := regularHeatScheduledTube_scheduled_probe_exterior
    a S mReg (hProbes q).1 (hProbes q).2.1 (hProbes q).2.2 hCost hReg
    (hProj.mono fun j h => h (p q) (hProbes q).1.1)
  choose D hD hTail using hOne
  let A := ∑ q, (D q + normAmp (p q))
  have hNorm (q : Fin m) : 0 ≤ normAmp (p q) := by unfold normAmp; positivity
  have hA : 0 ≤ A := Finset.sum_nonneg fun q _ => add_nonneg (hD q) (hNorm q)
  have hEach (q : Fin m) : D q + normAmp (p q) ≤ A :=
    Finset.single_le_sum (fun i _ => add_nonneg (hD i) (hNorm i)) (Finset.mem_univ q)
  have hFit := regularHeatScheduledTube_mismatch_quarter P (c := 1) one_pos hAmp
  refine ⟨(m : ℝ) * A ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_all.mpr hTail, hFit, P.follows false, P.follows true]
    with R hTail hFit hF hT j hAct i f t ht y hy
  let b := s.band j
  let w := native R j (referencePath a i t)
  let z := native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)
  have hR := active_real_pos hAct
  have hb : 1 ≤ b := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hr]
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hz : Amplitude z := by
    apply amplitude_native hR j
    cases f
    · exact ((a.ref i).evolution.lift _).2.2.1
    · cases i
      · exact (hF t ht).2.1
      · exact (hT t ht).2.1
  have hErr : lpNorm (fun k => z k sc - w k sc) 2 volume ≤ 1 / b := by
    refine (hFit j hAct i f t ht).le.trans ?_
    refine (div_le_self (by positivity) (by norm_num : (1 : ℝ) ≤ 4)).trans ?_
    exact div_le_div_of_nonneg_left zero_le_one hb₀
      ((pow_one b).symm.trans_le (pow_le_pow_right₀ hb (by decide)))
  have hRead (q : Fin (S j).count) :
      ‖pairAmp ((S j).probe q) (scalar ((S j).project (DS.translate y z)))‖ ≤ A / b := by
    rw [hIdentify]
    have h := hTail (identify j q) j hAct i t ht hz q (hIdentify j q) y hy
    calc
      _ ≤ D (identify j q) / b + normAmp (p (identify j q)) * (1 / b) :=
        h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hErr (hNorm _)) _)
      _ = (D (identify j q) + normAmp (p (identify j q))) / b := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (hEach _) hb₀.le
  change probePower (S j).probe ((S j).project (DS.translate y z)) ≤ _
  unfold probePower
  calc
    _ ≤ ∑ _q : Fin (S j).count, (A / b) ^ (2 : ℕ) :=
      Finset.sum_le_sum fun q _ => pow_le_pow_left₀ (norm_nonneg _) (hRead q) 2
    _ = ((S j).count : ℝ) * (A / b) ^ (2 : ℕ) := by simp
    _ ≤ (m : ℝ) * (A / b) ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hCount j) (sq_nonneg _)
    _ = _ := by rw [div_pow, mul_div_assoc]

/-- Apply the quantitative exterior estimate to the original positive
cutoff edge, keeping the chosen stage bandwidth as the placement radius. -/
theorem regularHeatScheduledTube_active_read_of_exterior {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {s : Schedule} (P : FittedPath s a) (S : ∀ j, Stage s j) {K e : ℝ} (hK : 0 ≤ K) (he : 0 < e)
    (hEdge : ∀ᶠ j in atTop, e ≤ (S j).edge)
    (hTail : ∀ᶠ R in atTop, ∀ j, active R j → ∀ (i f : Bool),
      ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ y ∉ closedBall (0 : Space3) (s.band j),
      let z := native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)
      probePower (S j).probe ((S j).project (DS.translate y z)) ≤ K / s.band j ^ (2 : ℕ)) :
    ∀ᶠ R in atTop, ∀ j, active R j → ∀ (i f : Bool),
      ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ y : Space3,
      let z := native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)
      (S j).edge < probePower (S j).probe ((S j).project (DS.translate y z)) →
        y ∈ closedBall (0 : Space3) (s.band j) := by
  have hBand := (s.slow s.band (by simp)).1.eventually_ge_atTop (max 1 (K / e))
  have hLate := eventually_active_stage_of_eventually
    ((hEdge.and hBand).mono fun _ h _ _ => h)
  filter_upwards [hTail, hLate] with R hTail hLate j hAct i f t ht y z hRead
  by_contra hOut
  obtain ⟨hEdge', hBand'⟩ := hLate j hAct
  let b := s.band j
  have hb : 1 ≤ b := (le_max_left _ _).trans hBand'
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hPrice : K / b ^ (2 : ℕ) ≤ e := by
    calc
      _ ≤ K / b := div_le_div_of_nonneg_left hK hb₀ (by simpa only [pow_one] using
        (pow_le_pow_right₀ hb (show (1 : ℕ) ≤ 2 by decide)))
      _ ≤ e := by
        apply (div_le_iff₀ hb₀).mpr
        simpa only [mul_comm] using (div_le_iff₀ he).mp ((le_max_right _ _).trans hBand')
  exact hRead.not_ge ((hTail j hAct i f t ht y hOut).trans (hPrice.trans hEdge'))


/-- A single lower physical radius yields the active-read premise for
every original activation collar, with placement radius equal to its band. -/
theorem regularHeatScheduledTube_activation_read_radius {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {s : Schedule} (P : FittedPath s a) (S : ∀ j, Stage s j)
    (hLate : ∀ᶠ R in atTop, ∀ j, active R j → ∀ (i f : Bool),
      ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ y : Space3,
      let z := native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)
      (S j).edge < probePower (S j).probe ((S j).project (DS.translate y z)) →
        y ∈ closedBall (0 : Space3) (s.band j)) :
    ∃ R₀ > (0 : ℝ), ∀ R₁ ≥ R₀, ∀ j,
      ∀ (γ : regularHeatScheduledTubeActivationIndex s R₁ j) (f : Bool) (y : Space3),
      let z := native γ.val.1 j (regularHeatScheduledPath (referencePath a) P.z f
        γ.val.2.1 γ.val.1 γ.val.2.2)
      (S j).edge < probePower (S j).probe ((S j).project (DS.translate y z)) →
        y ∈ closedBall (0 : Space3) (s.band j) := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp hLate
  refine ⟨max 1 R, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro R₁ h₁ j γ f y z hRead
  have hγ : R ≤ γ.val.1 := (le_max_right _ _).trans (h₁.trans γ.property.1)
  exact hR γ.val.1 hγ j γ.property.2.1 γ.val.2.1 f γ.val.2.2 γ.property.2.2 y hRead

end QG.Scalar.Fields
