import QG.Scalar.BlackHoles.Records.Histories.ThermalAngularExhaustion
import QG.Scalar.BlackHoles.Records.Histories.FlowIntervals
import QG.Scalar.BlackHoles.Records.Memory.PageCurve

/-! Deterministic Page profile from the actual driven thermal schedule. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven
open QG.Scalar.Barriers (alpha_pos sigmaRate_pos)
open QG.Canonical.BH.Page (z h capacity curve pageDate)

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The accumulated normalized production after the old record at date 120. -/
def thermalPageProduction (y : ℝ) : ℝ :=
  ∫ u in (120 : ℝ)..y, production d F (t.flow u)

/-- The finite design capacity uses the actual mesh rate. -/
def thermalPageCapacity (y : ℝ) : ℝ := d.rate * t.flow y ^ 2

private theorem scheduleFlow_continuousOn :
    ContinuousOn t.flow (Icc 120 t.endDate) :=
  fun u hu => (t.solution.2.2.2 u hu).2.continuousWithinAt

private theorem scheduleFlow_rate_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ioi 0)) : ContinuousOn (fun u => g (t.flow u)) (Icc 120 t.endDate) :=
  hg.comp (scheduleFlow_continuousOn t) (fun u hu =>
    d.positive.2.2.2.1.1.trans_le (t.solution.2.2.2 u hu).1)

private theorem flow_uIcc_subset {y : ℝ} (hy : y ∈ Icc 120 t.endDate) :
    uIcc (120 : ℝ) y ⊆ Icc 120 t.endDate := by
  rw [uIcc_of_le hy.1]
  exact Icc_subset_Icc_right hy.2

private theorem flow_live_mass {y L M : ℝ} (hy : y ∈ Icc 120 t.endDate)
    (hL : L ≤ t.flow y) (hM : massLevel d R s₀ / R ≤ M) (u : ℝ) (hu : u ∈ Icc 120 y) :
    t.flow u ∈ Icc L M := by
  have hu' : u ∈ Icc 120 t.endDate := ⟨hu.1, hu.2.trans hy.2⟩
  exact ⟨hL.trans (scheduleFlow_antitoneOn t hu' hy hu.2),
    (scheduleFlow_mem_massInterval t hM hu').2⟩

/-- Integrating the derivative of a positive integer power of the scheduled
mass gives the corresponding weighted drift identity. -/
theorem scheduleFlow_integral_pow_drift (n : ℕ) {y : ℝ} (hy : y ∈ Icc 120 t.endDate) :
    (∫ u in (120 : ℝ)..y, ((n : ℝ) + 1) * t.flow u ^ n * drift d F (t.flow u)) =
      (massLevel d R s₀ / R) ^ (n + 1) - t.flow y ^ (n + 1) := by
  let I := Icc (120 : ℝ) t.endDate
  let G := fun u => -(t.flow u ^ (n + 1))
  let G' := fun u => ((n : ℝ) + 1) * t.flow u ^ n * drift d F (t.flow u)
  have hc := scheduleFlow_continuousOn t
  have hd := scheduleFlow_rate_continuousOn t (drift_continuousOn d F)
  have hGc : ContinuousOn G I := (hc.pow (n + 1)).neg
  have hGc' : ContinuousOn G' I := (continuousOn_const.mul (hc.pow n)).mul hd
  have hder (u : ℝ) (hu : u ∈ Ioo 120 y) : HasDerivWithinAt G (G' u) (Ioi u) u := by
    have hlt := hu.2.trans_le hy.2
    have hu' : u ∈ I := ⟨hu.1.le, hlt.le⟩
    have hD := ((t.solution.2.2.2 u hu').2.hasDerivAt (Icc_mem_nhds hu.1 hlt)).pow (n + 1)
    have hE := hD.neg.hasDerivWithinAt (s := Ioi u)
    convert hE using 1
    push_cast
    dsimp only [G']
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hy.1
    (hGc.mono (Icc_subset_Icc_right hy.2)) hder (hGc'.mono (flow_uIcc_subset t hy)).intervalIntegrable
  change _ = _
  rw [show (∫ u in (120 : ℝ)..y, ((n : ℝ) + 1) * t.flow u ^ n * drift d F (t.flow u)) =
        ∫ u in (120 : ℝ)..y, G' u from rfl, he]
  dsimp only [G]
  rw [t.solution.2.1, neg_sub_neg]

/-- Cubic mass follows the exact thermal drift with the actual rounded datum. -/
theorem scheduleFlow_cubic_identity {y : ℝ} (hy : y ∈ Icc 120 t.endDate) :
    t.flow y ^ 3 = (massLevel d R s₀ / R) ^ 3 -
      3 * ∫ u in (120 : ℝ)..y, t.flow u ^ 2 * drift d F (t.flow u) := by
  have he := scheduleFlow_integral_pow_drift t 2 hy
  norm_num at he
  simp_rw [mul_assoc] at he
  rw [intervalIntegral.integral_const_mul] at he
  linarith

/-- The weighted drift integral used in the entropy comparison is a difference
of squared masses. -/
theorem scheduleFlow_weighted_drift_identity {y : ℝ} (hy : y ∈ Icc 120 t.endDate) :
    (∫ u in (120 : ℝ)..y, t.flow u * drift d F (t.flow u)) =
      ((massLevel d R s₀ / R) ^ 2 - t.flow y ^ 2) / 2 := by
  have he := scheduleFlow_integral_pow_drift t 1 hy
  norm_num at he
  simp_rw [mul_assoc] at he
  rw [intervalIntegral.integral_const_mul] at he
  linarith

private theorem flow_integral_error {y C : ℝ} (hy : 120 ≤ y)
    {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 120 y)
    (hg : IntervalIntegrable g volume 120 y)
    (hC : ∀ u ∈ Icc 120 y, |f u - g u| ≤ C) :
    |(∫ u in (120 : ℝ)..y, f u) - ∫ u in (120 : ℝ)..y, g u| ≤ C * (y - 120) := by
  rw [← intervalIntegral.integral_sub hf hg]
  have hnorm (u : ℝ) (hu : u ∈ uIoc (120 : ℝ) y) : ‖f u - g u‖ ≤ C := by
    rw [uIoc_of_le hy] at hu
    simpa only [Real.norm_eq_abs] using hC u ⟨hu.1.le, hu.2⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy)] using
    intervalIntegral.norm_integral_le_of_norm_le_const hnorm

/-- A uniform error in the mass-squared weighted drift gives a cubic mass
error proportional to the elapsed scaled time. -/
theorem scheduleFlow_cubic_error {y L M E : ℝ} (hy : y ∈ Icc 120 t.endDate)
    (hL : L ≤ t.flow y) (hM : massLevel d R s₀ / R ≤ M)
    (hE : ∀ x ∈ Icc L M, |x ^ 2 * drift d F x - alpha F| ≤ E) :
    |t.flow y ^ 3 - ((massLevel d R s₀ / R) ^ 3 - 3 * alpha F * (y - 120))| ≤
      3 * E * (y - 120) := by
  have hp := (scheduleFlow_continuousOn t).pow 2
  have hd := scheduleFlow_rate_continuousOn t (drift_continuousOn d F)
  have hi := flow_integral_error hy.1
    (((hp.mul hd).mono (flow_uIcc_subset t hy)).intervalIntegrable)
    (g := fun _ => alpha F) intervalIntegrable_const
    (fun u hu => hE _ (flow_live_mass t hy hL hM u hu))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  rw [scheduleFlow_cubic_identity t hy]
  have he : (massLevel d R s₀ / R) ^ 3 -
      3 * (∫ u in (120 : ℝ)..y, t.flow u ^ 2 * drift d F (t.flow u)) -
      ((massLevel d R s₀ / R) ^ 3 - 3 * alpha F * (y - 120)) =
      -3 * ((∫ u in (120 : ℝ)..y, t.flow u ^ 2 * drift d F (t.flow u)) - (y - 120) * alpha F) := by ring
  rw [he, abs_mul, show |(-3 : ℝ)| = 3 by norm_num, mul_assoc]
  exact mul_le_mul_of_nonneg_left hi (by norm_num)

/-- Production is compared to the thermal mass loss using the actual drift,
so the error in integrated entropy is linear in elapsed scaled time. -/
theorem scheduleFlow_production_error {y L M E : ℝ} (hy : y ∈ Icc 120 t.endDate)
    (hL : L ≤ t.flow y) (hM : massLevel d R s₀ / R ≤ M)
    (hE : ∀ x ∈ Icc L M,
      |production d F x - (sigmaRate F / alpha F) * (x * drift d F x)| ≤ E) :
    |thermalPageProduction t y -
      sigmaRate F / (2 * alpha F) * ((massLevel d R s₀ / R) ^ 2 - t.flow y ^ 2)| ≤
      E * (y - 120) := by
  have hd := scheduleFlow_rate_continuousOn t (drift_continuousOn d F)
  have hp := scheduleFlow_rate_continuousOn t (production_continuousOn d F)
  have hc := (continuousOn_const.mul ((scheduleFlow_continuousOn t).mul hd) :
    ContinuousOn (fun u => (sigmaRate F / alpha F) * (t.flow u * drift d F (t.flow u)))
      (Icc 120 t.endDate))
  have he := flow_integral_error hy.1
    ((hp.mono (flow_uIcc_subset t hy)).intervalIntegrable)
    ((hc.mono (flow_uIcc_subset t hy)).intervalIntegrable)
    (fun u hu => hE _ (flow_live_mass t hy hL hM u hu))
  change |thermalPageProduction t y - (∫ u in (120 : ℝ)..y,
    (sigmaRate F / alpha F) * (t.flow u * drift d F (t.flow u)))| ≤ _ at he
  rw [intervalIntegral.integral_const_mul, scheduleFlow_weighted_drift_identity t hy] at he
  convert he using 3
  field_simp [(alpha_pos F).ne']

private theorem cubic_rate_error {L M ε : ℝ} (hL : 0 < L)
    (hf : ∀ x ∈ Icc L M, |drift d F x - alpha F / x ^ 2| ≤ ε)
    (x : ℝ) (hx : x ∈ Icc L M) :
    |x ^ 2 * drift d F x - alpha F| ≤ M ^ 2 * ε := by
  have hxpos := hL.trans_le hx.1
  rw [show x ^ 2 * drift d F x - alpha F =
      x ^ 2 * (drift d F x - alpha F / x ^ 2) by field_simp [hxpos.ne'],
    abs_mul, abs_of_nonneg (sq_nonneg x)]
  exact mul_le_mul (pow_le_pow_left₀ hxpos.le hx.2 2) (hf x hx) (abs_nonneg _) (sq_nonneg M)

private theorem production_rate_error {L M ε : ℝ} (hL : 0 < L)
    (hf : ∀ x ∈ Icc L M, |drift d F x - alpha F / x ^ 2| ≤ ε)
    (hg : ∀ x ∈ Icc L M, |production d F x - sigmaRate F / x| ≤ ε)
    (x : ℝ) (hx : x ∈ Icc L M) :
    |production d F x - (sigmaRate F / alpha F) * (x * drift d F x)| ≤
      (1 + (sigmaRate F / alpha F) * M) * ε := by
  let Q := sigmaRate F / alpha F
  have hQ : 0 ≤ Q := div_nonneg (sigmaRate_pos F).le (alpha_pos F).le
  have hxpos := hL.trans_le hx.1
  have he : production d F x - Q * (x * drift d F x) =
      (production d F x - sigmaRate F / x) - Q * x * (drift d F x - alpha F / x ^ 2) := by
    dsimp only [Q]
    field_simp [hxpos.ne', (alpha_pos F).ne']
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (mul_nonneg hQ hxpos.le)]
  calc
    _ ≤ ε + (Q * M) * ε := add_le_add (hg x hx)
      (mul_le_mul (mul_le_mul_of_nonneg_left hx.2 hQ) (hf x hx) (abs_nonneg _)
        (mul_nonneg hQ (hxpos.le.trans hx.2)))
    _ = _ := by ring

private theorem page_mass_rad_pos {J : ℝ} (a : QG.Canonical.BH.Pair J) (F : Barrier)
    (i : Bool) {y : ℝ} (hy : y < QG.Canonical.BH.extinction a F i) :
    0 < (QG.Canonical.BH.mf a i) ^ 3 - 3 * alpha F * y := by
  have hα := alpha_pos F
  rw [QG.Canonical.BH.extinction, lt_div_iff₀ (by positivity)] at hy
  linarith

private theorem page_mass_cube {J : ℝ} (a : QG.Canonical.BH.Pair J) (F : Barrier)
    (i : Bool) {y : ℝ} (hy : y < QG.Canonical.BH.extinction a F i) :
    z a F i y ^ 3 = (QG.Canonical.BH.mf a i) ^ 3 - 3 * alpha F * y := by
  have hpos := page_mass_rad_pos a F i hy
  rw [z, max_eq_left hpos.le]
  simpa only [Nat.cast_ofNat, one_div] using
    Real.rpow_inv_natCast_pow hpos.le (by decide : (3 : ℕ) ≠ 0)

private theorem page_mass_nonneg {J : ℝ} (a : QG.Canonical.BH.Pair J) (F : Barrier)
    (i : Bool) (y : ℝ) : 0 ≤ z a F i y :=
  Real.rpow_nonneg (le_max_right _ _) _

private theorem page_mass_antitone {J : ℝ} (a : QG.Canonical.BH.Pair J) (F : Barrier)
    (i : Bool) : Antitone (z a F i) := by
  have hα := alpha_pos F
  intro u v huv
  unfold z
  exact Real.rpow_le_rpow (le_max_right _ _)
    (max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left huv (by positivity)) _) le_rfl)
    (by norm_num)

private theorem cube_sub_estimate {u v M : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huM : u ≤ M) (hvM : v ≤ M) :
    |u ^ 3 - v ^ 3| ≤ 3 * M ^ 2 * |u - v| := by
  have hM : 0 ≤ M := hu.trans huM
  have hfac : 0 ≤ u ^ 2 + u * v + v ^ 2 := by positivity
  have hbound : u ^ 2 + u * v + v ^ 2 ≤ 3 * M ^ 2 := by
    nlinarith only [pow_le_pow_left₀ hu huM 2, pow_le_pow_left₀ hv hvM 2,
      mul_le_mul huM hvM hv hM]
  rw [show u ^ 3 - v ^ 3 = (u ^ 2 + u * v + v ^ 2) * (u - v) by ring,
    abs_mul, abs_of_nonneg hfac]
  exact mul_le_mul_of_nonneg_right hbound (abs_nonneg _)

private theorem square_sub_estimate {u v M : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huM : u ≤ M) (hvM : v ≤ M) :
    |u ^ 2 - v ^ 2| ≤ 2 * M * |u - v| := by
  rw [show u ^ 2 - v ^ 2 = (u + v) * (u - v) by ring,
    abs_mul, abs_of_nonneg (add_nonneg hu hv)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

private theorem mass_sub_of_cube {u v L B : ℝ}
    (hL : 0 < L) (hu : L ≤ u) (hv : 0 ≤ v) (hB : |u ^ 3 - v ^ 3| ≤ B) :
    |u - v| ≤ B / L ^ 2 := by
  have hu' := hL.le.trans hu
  have hfac : 0 ≤ u ^ 2 + u * v + v ^ 2 := by positivity
  have hbound : L ^ 2 ≤ u ^ 2 + u * v + v ^ 2 :=
    (pow_le_pow_left₀ hL.le hu 2).trans (by
      linarith only [mul_nonneg hu' hv, sq_nonneg v])
  rw [show u ^ 3 - v ^ 3 = (u ^ 2 + u * v + v ^ 2) * (u - v) by ring,
    abs_mul, abs_of_nonneg hfac] at hB
  exact (le_div_iff₀ (pow_pos hL 2)).mpr (by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hbound (abs_nonneg _)).trans hB)

private theorem square_sub_of_cube {u v L B : ℝ}
    (hL : 0 < L) (hu : L ≤ u) (hv : 0 ≤ v) (hB : |u ^ 3 - v ^ 3| ≤ B) :
    |u ^ 2 - v ^ 2| ≤ B / L := by
  have hu' := hL.le.trans hu
  have hfac : 0 ≤ u ^ 2 + u * v + v ^ 2 := by positivity
  have hbound : L * (u + v) ≤ u ^ 2 + u * v + v ^ 2 := by
    calc
      _ ≤ u * (u + v) := mul_le_mul_of_nonneg_right hu (add_nonneg hu' hv)
      _ ≤ _ := by nlinarith only [sq_nonneg v]
  rw [show u ^ 3 - v ^ 3 = (u ^ 2 + u * v + v ^ 2) * (u - v) by ring,
    abs_mul, abs_of_nonneg hfac] at hB
  rw [show u ^ 2 - v ^ 2 = (u + v) * (u - v) by ring,
    abs_mul, abs_of_nonneg (add_nonneg hu' hv)]
  apply (le_div_iff₀ hL).mpr
  calc
    _ = (L * (u + v)) * |u - v| := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hbound (abs_nonneg _)).trans hB

/-- On a positive live mass interval the canonical cubic profile differs from
the scheduled cubic mass by the integrated drift error and the datum error
at the actual join date. -/
theorem scheduleFlow_canonical_cubic_error {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (i : Bool) {y L M ε ρ : ℝ} (hy : y ∈ Icc 120 t.endDate)
    (hyref : y < QG.Canonical.BH.extinction a F i) (hL : 0 < L) (hLy : L ≤ t.flow y)
    (hM : massLevel d R s₀ / R ≤ M) (hzM : z a F i 120 ≤ M)
    (hinit : |massLevel d R s₀ / R - z a F i 120| ≤ ρ)
    (hf : ∀ x ∈ Icc L M, |drift d F x - alpha F / x ^ 2| ≤ ε) :
    |t.flow y ^ 3 - z a F i y ^ 3| ≤ 3 * M ^ 2 * (ρ + ε * (y - 120)) := by
  have hstart := flow_live_mass t hy hLy hM 120 ⟨le_rfl, hy.1⟩
  rw [t.solution.2.1] at hstart
  have hactual := scheduleFlow_cubic_error t hy hLy hM (cubic_rate_error hL hf)
  have hreference : z a F i y ^ 3 = z a F i 120 ^ 3 - 3 * alpha F * (y - 120) := by
    rw [page_mass_cube a F i hyref, page_mass_cube a F i (hy.1.trans_lt hyref)]
    ring
  rw [hreference]
  calc
    _ ≤ |t.flow y ^ 3 - ((massLevel d R s₀ / R) ^ 3 - 3 * alpha F * (y - 120))| +
        |((massLevel d R s₀ / R) ^ 3 - 3 * alpha F * (y - 120)) -
          (z a F i 120 ^ 3 - 3 * alpha F * (y - 120))| := abs_sub_le _ _ _
    _ ≤ 3 * (M ^ 2 * ε) * (y - 120) + 3 * M ^ 2 * ρ := by
      refine add_le_add hactual ?_
      rw [sub_sub_sub_cancel_right]
      exact (cube_sub_estimate (hL.le.trans hstart.1) (page_mass_nonneg a F i 120) hM hzM).trans
        (mul_le_mul_of_nonneg_left hinit (by positivity))
    _ = _ := by ring

/-- The live interval persists up to the desired comparison cut whenever
the canonical cubic mass at that cut exceeds the stopping-threshold cube
by more than the drift and initial-data errors. -/
theorem scheduleFlow_common_live {J : ℝ} (a : QG.Canonical.BH.Pair J) (i : Bool)
    {Y L M ε ρ : ℝ} (hY : 120 ≤ Y) (hYref : Y < QG.Canonical.BH.extinction a F i)
    (hL : 0 < L) (hθ : d.θ ≤ L) (hinitL : L ≤ massLevel d R s₀ / R)
    (hM : massLevel d R s₀ / R ≤ M) (hzM : z a F i 120 ≤ M)
    (hinit : |massLevel d R s₀ / R - z a F i 120| ≤ ρ) (hε : 0 ≤ ε)
    (hf : ∀ x ∈ Icc L M, |drift d F x - alpha F / x ^ 2| ≤ ε)
    (hgap : 3 * M ^ 2 * (ρ + ε * (Y - 120)) < z a F i Y ^ 3 - L ^ 3) :
    Y ∈ Icc 120 t.endDate ∧ L ≤ t.flow Y := by
  have hvalues : L ∈ Icc (t.flow t.endDate) (t.flow 120) := by
    rw [t.solution.2.2.1, t.solution.2.1]
    exact ⟨hθ, hinitL⟩
  obtain ⟨u, hu, huf⟩ := intermediate_value_Icc' t.solution.1.le
    (scheduleFlow_continuousOn t) hvalues
  have hYu : Y < u := by
    by_contra! huY
    have hE := scheduleFlow_canonical_cubic_error t a i hu (huY.trans_lt hYref)
      hL (huf.ge) hM hzM hinit hf
    rw [huf] at hE
    have hEz : z a F i u ^ 3 - L ^ 3 ≤ 3 * M ^ 2 * (ρ + ε * (u - 120)) :=
      calc
        _ = -(L ^ 3 - z a F i u ^ 3) := by ring
        _ ≤ _ := (neg_le_abs _).trans hE
    have hupper : 3 * M ^ 2 * (ρ + ε * (u - 120)) ≤ 3 * M ^ 2 * (ρ + ε * (Y - 120)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right huY _) hε)) (by positivity)
    have hmono : z a F i Y ^ 3 ≤ z a F i u ^ 3 :=
      pow_le_pow_left₀ (page_mass_nonneg a F i Y) (page_mass_antitone a F i huY) 3
    linarith only [hgap, hEz, hupper, hmono]
  have hY' : Y ∈ Icc 120 t.endDate := ⟨hY, hYu.le.trans hu.2⟩
  exact ⟨hY', huf ▸ scheduleFlow_antitoneOn t hY' hu hYu.le⟩

/-- Quantitative comparison of the scheduled mass, production with its
supplied old entropy, and finite-mesh capacity on a common live cut. -/
theorem thermalPageFlow_pointwise_bounds {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (i : Bool) {y L M ε ρ old eOld : ℝ} (hy : y ∈ Icc 120 t.endDate)
    (hyref : y < QG.Canonical.BH.extinction a F i) (hL : 0 < L) (hLy : L ≤ t.flow y)
    (hM : massLevel d R s₀ / R ≤ M) (hzM : z a F i 120 ≤ M)
    (hinit : |massLevel d R s₀ / R - z a F i 120| ≤ ρ)
    (hold : |old - h a F i 120| ≤ eOld)
    (hf : ∀ x ∈ Icc L M, |drift d F x - alpha F / x ^ 2| ≤ ε)
    (hg : ∀ x ∈ Icc L M, |production d F x - sigmaRate F / x| ≤ ε) :
    let B := 3 * M ^ 2 * (ρ + ε * (y - 120))
    |t.flow y - z a F i y| ≤ B / L ^ 2 ∧
    |old + thermalPageProduction t y - h a F i y| ≤
      eOld + (1 + sigmaRate F / alpha F * M) * ε * (y - 120) +
        sigmaRate F / (2 * alpha F) * (2 * M * ρ + B / L) ∧
    |thermalPageCapacity t y - capacity a F i y| ≤
      M ^ 2 * |d.rate - 4 * Real.pi| + 4 * Real.pi * (B / L) := by
  let m := massLevel d R s₀ / R
  let B := 3 * M ^ 2 * (ρ + ε * (y - 120))
  let K := sigmaRate F / (2 * alpha F)
  let A := thermalPageProduction t y
  have hK : 0 ≤ K := div_nonneg (sigmaRate_pos F).le (by positivity [alpha_pos F])
  have hxpos : 0 ≤ t.flow y := hL.le.trans hLy
  have hstart := flow_live_mass t hy hLy hM 120 ⟨le_rfl, hy.1⟩
  rw [t.solution.2.1] at hstart
  have hMpos : 0 ≤ M := (hL.le.trans hstart.1).trans hM
  have hcube : |t.flow y ^ 3 - z a F i y ^ 3| ≤ B :=
    scheduleFlow_canonical_cubic_error t a i hy hyref hL hLy hM hzM hinit hf
  have hsq := square_sub_of_cube hL hLy (page_mass_nonneg a F i y) hcube
  have hsq₀ : |m ^ 2 - z a F i 120 ^ 2| ≤ 2 * M * ρ :=
    (square_sub_estimate (hL.le.trans hstart.1) (page_mass_nonneg a F i 120) hM hzM).trans
      (mul_le_mul_of_nonneg_left hinit (by positivity))
  have hA : |A - K * (m ^ 2 - t.flow y ^ 2)| ≤
      (1 + sigmaRate F / alpha F * M) * ε * (y - 120) :=
    scheduleFlow_production_error t hy hLy hM (production_rate_error hL hf hg)
  refine ⟨mass_sub_of_cube hL hLy (page_mass_nonneg a F i y) hcube, ?_, ?_⟩
  · have he : old + A - h a F i y =
        (old - h a F i 120) + (A - K * (m ^ 2 - t.flow y ^ 2)) +
          K * ((m ^ 2 - z a F i 120 ^ 2) - (t.flow y ^ 2 - z a F i y ^ 2)) := by
      rw [h, h]
      dsimp only [K]
      ring
    change |old + A - _| ≤ _
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hK]
    exact add_le_add ((abs_add_le _ _).trans (add_le_add hold hA))
      (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hsq₀ hsq)) hK)
  · have he : thermalPageCapacity t y - capacity a F i y =
        (d.rate - 4 * Real.pi) * t.flow y ^ 2 +
          (4 * Real.pi) * (t.flow y ^ 2 - z a F i y ^ 2) := by
      rw [thermalPageCapacity, capacity]
      ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (t.flow y)),
      abs_of_nonneg (show 0 ≤ 4 * Real.pi by positivity), mul_comm |d.rate - 4 * Real.pi|]
    exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hxpos
      (scheduleFlow_mem_massInterval t hM hy).2 2) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hsq (by positivity))

/-- Rounding a calibrated nonnegative arrival mass changes the normalized
initial value by at most half a level spacing divided by the radius. -/
theorem thermalPage_rounded_start_error {m u E : ℝ} (hR : 0 < R) (hm : 0 ≤ m)
    (hs : s₀ = Driven.nearest (m / gap d R)) (hmean : |m / R - u| ≤ E) :
    |t.flow 120 - u| ≤ E + d.δ / (2 * R ^ 2) := by
  have hround := massLevel_nearest d hR hm
  rw [← hs] at hround
  rw [t.solution.2.1]
  refine (abs_sub_le _ (m / R) _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos hR]
  have he : d.δ / (2 * R) / R = d.δ / (2 * R ^ 2) := by
    rw [div_div, pow_two]
    ring_nf
  calc
    _ ≤ d.δ / (2 * R) / R + E :=
      add_le_add (div_le_div_of_nonneg_right hround hR.le) hmean
    _ = _ := by rw [he, add_comm]

/-- The actual canonical rounded level uses the measured arrival mean at
physical time `120 R³`. Its calibration to the canonical join mass remains
an explicit input. -/
theorem thermalPage_canonical_rounded_start_error {c : Constants} {x : Realized c}
    {w : ScalarModel.Field x} {f : Factors x} {J : ℝ} (Q : QG.Canonical.BH.System w f J F)
    (i : Bool) {E : ℝ} (hR : 0 < R)
    (hs : s₀ = QG.Canonical.BH.Driven.startLevel d Q i R)
    (hm : 0 ≤ QG.Canonical.BH.means Q i R (loadTime R))
    (hmean : |QG.Canonical.BH.means Q i R (loadTime R) / R - z Q.pair F i 120| ≤ E) :
    |t.flow 120 - z Q.pair F i 120| ≤ E + d.δ / (2 * R ^ 2) :=
  thermalPage_rounded_start_error t hR hm hs hmean

/-- On every compact live interval starting at the join date, the frozen
degree and mesh choices approximate the scheduled mass, emitted entropy and
capacity jointly. The only calibration inputs are the normalized rounded
mass and the entropy of the old record at the join date. -/
theorem thermalPageFlow_frozen_profile {J : ℝ} (a : QG.Canonical.BH.Pair J) (F : Barrier)
    (i : Bool) {Y ε : ℝ} (hY : 120 ≤ Y) (hYref : Y < QG.Canonical.BH.extinction a F i)
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ lines : Finset ModeIndex, degreeLines N ⊆ lines →
      ∃ η > (0 : ℝ), ∀ {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀) (old : ℝ),
        d.list = lines → d.δ < η → |d.rate - 4 * Real.pi| < η → |d.v - 1| < η →
        d.θ < η → |t.flow 120 - z a F i 120| ≤ η → |old - h a F i 120| ≤ η →
        ∀ y ∈ Icc (120 : ℝ) Y, y ∈ Icc 120 t.endDate ∧
          |t.flow y - z a F i y| < ε ∧
          |old + thermalPageProduction t y - h a F i y| < ε ∧
          |thermalPageCapacity t y - capacity a F i y| < ε ∧
          (y ≤ pageDate a F i → |old + thermalPageProduction t y - curve a F i y| < ε) := by
  let L := z a F i Y / 2
  let M := z a F i 120 + 1
  let T := Y - 120
  let B := 3 * M ^ 2 * (1 + T)
  let Q := sigmaRate F / alpha F
  let K := sigmaRate F / (2 * alpha F)
  let Cm := B / L ^ 2
  let Ce := 1 + (1 + Q * M) * T + K * (2 * M + B / L)
  let Cc := M ^ 2 + 4 * Real.pi * (B / L)
  let C := Cm + Ce + Cc
  let G := z a F i Y ^ 3 - L ^ 3
  have hz : 0 < z a F i Y := by
    have hz₀ := page_mass_nonneg a F i Y
    have hcube := page_mass_cube a F i hYref
    have hrad := page_mass_rad_pos a F i hYref
    by_contra! hn
    rw [le_antisymm hn hz₀] at hcube
    norm_num at hcube
    linarith
  have hL : 0 < L := half_pos hz
  have hLz : L < z a F i 120 := (half_lt_self hz).trans_le (page_mass_antitone a F i hY)
  have hM : 0 < M := add_pos_of_nonneg_of_pos (page_mass_nonneg a F i 120) zero_lt_one
  have hT : 0 ≤ T := sub_nonneg.mpr hY
  have hB : 0 < B := by dsimp only [B]; positivity
  have hQ : 0 ≤ Q := div_nonneg (sigmaRate_pos F).le (alpha_pos F).le
  have hK : 0 ≤ K := div_nonneg (sigmaRate_pos F).le (by positivity [alpha_pos F])
  have hCm : 0 < Cm := by dsimp only [Cm]; positivity
  have hCe : 0 ≤ Ce := by dsimp only [Ce]; positivity
  have hCc : 0 ≤ Cc := by dsimp only [Cc]; positivity
  have hC : 0 < C := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hCm hCe) hCc
  have hG : 0 < G := sub_pos.mpr (pow_lt_pow_left₀ (half_lt_self hz) hL.le (by decide))
  let τ := min L (min (z a F i 120 - L) (min 1 (min (G / (2 * B)) (ε / (2 * C)))))
  have hτ : 0 < τ := lt_min hL (lt_min (sub_pos.mpr hLz)
    (lt_min zero_lt_one (lt_min (by positivity) (by positivity))))
  have hτL : τ ≤ L := min_le_left _ _
  have hτinit : τ ≤ z a F i 120 - L := (min_le_right _ _).trans (min_le_left _ _)
  have hτM : τ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτG : τ ≤ G / (2 * B) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hτε : τ ≤ ε / (2 * C) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hGsmall : B * τ < G := by
    have hu := (le_div_iff₀ (show 0 < 2 * B by positivity)).mp hτG
    nlinarith only [hu, hG]
  have hεsmall : C * τ < ε := by
    have hu := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp hτε
    nlinarith only [hu, hε]
  have hsmall {D : ℝ} (hD : D ≤ C) : D * τ < ε :=
    (mul_le_mul_of_nonneg_right hD hτ.le).trans_lt hεsmall
  obtain ⟨N, hN⟩ := thermalRates_frozen_approximation F (x₀ := L) (x₁ := M) hL hτ
  refine ⟨N, fun lines hl => ?_⟩
  obtain ⟨η₁, hη₁, hmesh⟩ := hN lines hl
  refine ⟨min τ η₁, lt_min hτ hη₁, fun {d R s₀} t old hd hδ hr hv hθ hi ho y hy => ?_⟩
  have hητ : min τ η₁ ≤ τ := min_le_left _ _
  have hηmesh : min τ η₁ ≤ η₁ := min_le_right _ _
  have hrate x hx := hmesh d hd (hδ.trans_le hηmesh) (hr.trans_le hηmesh)
    (hv.trans_le hηmesh) x hx
  have hf (x : ℝ) (hx : x ∈ Icc L M) : |drift d F x - alpha F / x ^ 2| ≤ τ :=
    (hrate x hx).1.le
  have hg (x : ℝ) (hx : x ∈ Icc L M) : |production d F x - sigmaRate F / x| ≤ τ :=
    (hrate x hx).2.le
  have hi' : |massLevel d R s₀ / R - z a F i 120| ≤ τ := by
    rw [← t.solution.2.1]
    exact hi.trans hητ
  have hinitL : L ≤ massLevel d R s₀ / R := by
    have hh := (abs_le.mp hi').1
    linarith only [hh, hτinit]
  have hinitM : massLevel d R s₀ / R ≤ M := by
    have hh := (abs_le.mp hi').2
    dsimp only [M]
    linarith only [hh, hτM]
  have hzM : z a F i 120 ≤ M := by dsimp only [M]; linarith
  have hgap : 3 * M ^ 2 * (τ + τ * (Y - 120)) < z a F i Y ^ 3 - L ^ 3 := by
    change 3 * M ^ 2 * (τ + τ * T) < G
    convert hGsmall using 1
    dsimp only [B]
    ring
  have hθL : d.θ ≤ L := (hθ.le.trans hητ).trans hτL
  obtain ⟨hY', hLY⟩ := scheduleFlow_common_live t a i hY hYref hL hθL hinitL hinitM
    hzM hi' hτ.le hf hgap
  have hy' : y ∈ Icc 120 t.endDate := ⟨hy.1, hy.2.trans hY'.2⟩
  have hLy : L ≤ t.flow y := hLY.trans (scheduleFlow_antitoneOn t hy' hY' hy.2)
  obtain ⟨hMass, hEntropy, hCapacity⟩ := thermalPageFlow_pointwise_bounds t a i hy'
    (hy.2.trans_lt hYref) hL hLy hinitM hzM hi' (ho.trans hητ) hf hg
  have hdy : y - 120 ≤ T := sub_le_sub_right hy.2 120
  have hBy : 3 * M ^ 2 * (τ + τ * (y - 120)) ≤ B * τ := by
    dsimp only [B]
    calc
      _ ≤ 3 * M ^ 2 * (τ + τ * T) := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdy hτ.le)) (by positivity)
      _ = _ := by ring
  have hMass' : |t.flow y - z a F i y| < ε := by
    refine hMass.trans_lt ((div_le_div_of_nonneg_right hBy (sq_nonneg L)).trans_lt ?_)
    rw [show B * τ / L ^ 2 = Cm * τ by dsimp only [Cm]; ring]
    exact hsmall (by dsimp only [C]; linarith only [hCe, hCc])
  have hEntropy' : |old + thermalPageProduction t y - h a F i y| < ε := by
    refine hEntropy.trans_lt ?_
    have haux : (1 + Q * M) * τ * (y - 120) ≤ (1 + Q * M) * τ * T :=
      mul_le_mul_of_nonneg_left hdy (by positivity)
    have haux' : 3 * M ^ 2 * (τ + τ * (y - 120)) / L ≤ B * τ / L :=
      div_le_div_of_nonneg_right hBy hL.le
    calc
      _ ≤ τ + (1 + Q * M) * τ * T + K * (2 * M * τ + B * τ / L) :=
        add_le_add (add_le_add le_rfl haux)
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl haux') hK)
      _ = Ce * τ := by dsimp only [Ce]; ring
      _ < _ := hsmall (by dsimp only [C]; linarith only [hCm, hCc])
  have hCapacity' : |thermalPageCapacity t y - capacity a F i y| < ε := by
    refine hCapacity.trans_lt ?_
    calc
      _ ≤ M ^ 2 * τ + 4 * Real.pi * (B * τ / L) :=
        add_le_add (mul_le_mul_of_nonneg_left (hr.le.trans hητ) (sq_nonneg M))
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hBy hL.le) (by positivity))
      _ = Cc * τ := by dsimp only [Cc]; ring
      _ < _ := hsmall (by dsimp only [C]; linarith only [hCm, hCe])
  refine ⟨hy', hMass', hEntropy', hCapacity', fun hearly => ?_⟩
  rwa [(canonical_page_branches a F i).1 y hearly]

/-- The same compact live comparison through the actual measured arrival and
rounded start level. The supplied mass calibration includes the half-level
rounding allowance, and the supplied old entropy is normalized by `R²`. -/
theorem thermalPageFlow_frozen_arrival {c : Constants} {x : Realized c}
    {w : ScalarModel.Field x} {f : Factors x} {J : ℝ} {F : Barrier}
    (Q : QG.Canonical.BH.System w f J F) (i : Bool) {Y ε : ℝ} (hY : 120 ≤ Y)
    (hYref : Y < QG.Canonical.BH.extinction Q.pair F i) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ lines : Finset ModeIndex, degreeLines N ⊆ lines →
      ∃ η > (0 : ℝ), ∀ {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀) (old : ℝ),
        d.list = lines → d.δ < η → |d.rate - 4 * Real.pi| < η → |d.v - 1| < η → d.θ < η →
        0 < R → s₀ = QG.Canonical.BH.Driven.startLevel d Q i R →
        0 ≤ QG.Canonical.BH.means Q i R (loadTime R) →
        |QG.Canonical.BH.means Q i R (loadTime R) / R - z Q.pair F i 120| +
          d.δ / (2 * R ^ 2) ≤ η → |old - h Q.pair F i 120| ≤ η →
        ∀ y ∈ Icc (120 : ℝ) Y, y ∈ Icc 120 t.endDate ∧
          |t.flow y - z Q.pair F i y| < ε ∧
          |old + thermalPageProduction t y - h Q.pair F i y| < ε ∧
          |thermalPageCapacity t y - capacity Q.pair F i y| < ε ∧
          (y ≤ pageDate Q.pair F i → |old + thermalPageProduction t y - curve Q.pair F i y| < ε) := by
  obtain ⟨N, hN⟩ := thermalPageFlow_frozen_profile Q.pair F i hY hYref hε
  refine ⟨N, fun lines hl => ?_⟩
  obtain ⟨η, hη, ht⟩ := hN lines hl
  refine ⟨η, hη, fun t old hlist hδ hr hv hθ hR hs hm hcal hold => ?_⟩
  have hinit := thermalPage_canonical_rounded_start_error t Q i hR hs hm
    (le_rfl (a := |QG.Canonical.BH.means Q i _ (loadTime _) / _ - z Q.pair F i 120|))
  exact ht t old hlist hδ hr hv hθ (hinit.trans hcal) hold

end QG.Scalar.Records
