import QG.Canonical.Stations
import QG.Scalar.Measurements.NullFaces.Flux.FaceAffine

/-! Uniform normalized marks by direct comparison of the canonical affine radii. -/

noncomputable section

open Set MeasureTheory
open scoped Classical NNReal

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Null QG.Canonical.Stations
open private faceAffine_image from QG.Scalar.Measurements.NullFaces.Flux.FaceAffine

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {z : Label} {P : Prior e χ b H}

private theorem affine_hasDerivAt (D : Diamond e b z) {r : ℝ} (hr : r ∈ Ioc 0 D.rim) :
    HasDerivAt D.affine (D.k (0, r)) r :=
  (D.chart.2.2.2 (0, r) (D.chart.2.1 hr)).2.2.2.1 rfl

/-- The lower clock slope gives a lower secant even when either radius
is an endpoint of the closed marked ray. -/
theorem affine_secant_lower (D : Diamond e b z) {k₀ : ℝ}
    (hLower : ∀ r ∈ Ioc 0 D.rim, k₀ ≤ D.k (0, r)) {r s : ℝ}
    (hr : r ∈ Icc 0 D.rim) (hs : s ∈ Icc 0 D.rim) (hrs : r ≤ s) :
    k₀ * (s - r) ≤ D.affine s - D.affine r := by
  have hInterior : interior (Icc 0 D.rim : Set ℝ) ⊆ Ioc 0 D.rim := by
    rw [interior_Icc]
    exact Ioo_subset_Ioc_self
  exact (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv D.affineClock.1
    (fun t ht => (affine_hasDerivAt D (hInterior ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(affine_hasDerivAt D (hInterior ht)).deriv]; exact hLower t (hInterior ht))
    r hr s hs hrs

/-- Valid parameter-radius pairs carry the product maximum metric. -/
def priorRadiusPairs (P : Prior e χ b H) : Set (Param × ℝ) :=
  {a | a.1 ∈ P.box ∧ a.2 ∈ Icc 0 (P.D a.1).rim}

private theorem affine_clock_integral (D : Diamond e b z) {K : ℝ≥0}
    (hK : ∀ t ∈ Ioc 0 D.rim, |D.k (0, t)| ≤ K) {r s : ℝ}
    (hr : r ∈ Icc 0 D.rim) (hs : s ∈ Icc 0 D.rim) (hrs : r ≤ s) :
    IntervalIntegrable (fun t => D.k (0, t)) volume r s ∧
      (∫ t in r..s, D.k (0, t)) = D.affine s - D.affine r := by
  have hIoc : Ioc r s ⊆ Ioc 0 D.rim :=
    fun _ ht => ⟨hr.1.trans_lt ht.1, ht.2.trans hs.2⟩
  have hCont : ContinuousOn (fun t : ℝ => D.k (0, t)) (Ioc r s) :=
    (D.chart.2.2.1 1).2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => D.chart.2.1 (hIoc ht))
  have hInt : IntervalIntegrable (fun t => D.k (0, t)) volume r s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrs]
    exact ⟨hCont.aestronglyMeasurable measurableSet_Ioc,
      .restrict_of_bounded (C := K) measure_Ioc_lt_top
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
          (Real.norm_eq_abs _).symm ▸ hK t (hIoc ht))⟩
  refine ⟨hInt, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrs
    (D.affineClock.1.mono (Icc_subset_Icc hr.1 hs.2)) (fun t ht => ?_) hInt⟩
  exact affine_hasDerivAt D (hIoc (Ioo_subset_Ioc_self ht))

/-- Upper clock bounds and parameter variation at a common radius supply
joint affine Lipschitz control on the moving closed radius intervals. -/
theorem affine_lipschitz_of_clock_bounds {R K Kθ : ℝ≥0}
    (hR : ∀ θ : P.box, (P.D θ.val).rim ≤ R)
    (hUpper : ∀ θ : P.box, ∀ t ∈ Ioc 0 (P.D θ.val).rim, |(P.D θ.val).k (0, t)| ≤ K)
    (hParameter : ∀ (β y : P.box) (t : ℝ),
      t ∈ Ioc 0 (P.D β.val).rim → t ∈ Ioc 0 (P.D y.val).rim →
      |(P.D y.val).k (0, t) - (P.D β.val).k (0, t)| ≤ Kθ * ‖y.val - β.val‖) :
    LipschitzOnWith (R * Kθ + K) (fun a : Param × ℝ => (P.D a.1).affine a.2)
      (priorRadiusPairs P) := by
  have hOrdered (p q : Param × ℝ) (hp : p ∈ priorRadiusPairs P) (hq : q ∈ priorRadiusPairs P)
      (hpq : p.2 ≤ q.2) :
      dist ((P.D p.1).affine p.2) ((P.D q.1).affine q.2) ≤
        ((R * Kθ + K : ℝ≥0) : ℝ) * dist p q := by
    let y : P.box := ⟨p.1, hp.1⟩
    let β : P.box := ⟨q.1, hq.1⟩
    have hr : p.2 ∈ Icc 0 (P.D β.val).rim := ⟨hp.2.1, hpq.trans hq.2.2⟩
    obtain ⟨hIy, hy⟩ := affine_clock_integral (P.D y.val) (hUpper y) ⟨le_rfl, hp.2.1.trans hp.2.2⟩
      hp.2 hp.2.1
    obtain ⟨hIβ, hβ⟩ := affine_clock_integral (P.D β.val) (hUpper β) ⟨le_rfl, hr.1.trans hr.2⟩
      hr hr.1
    have hSame : dist ((P.D y.val).affine p.2) ((P.D β.val).affine p.2) ≤
        p.2 * (Kθ * ‖p.1 - q.1‖) := by
      rw [(P.D y.val).ends.1, sub_zero] at hy
      rw [(P.D β.val).ends.1, sub_zero] at hβ
      rw [Real.dist_eq, ← hy, ← hβ, ← intervalIntegral.integral_sub hIy hIβ]
      have hInt := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := p.2) (C := (Kθ : ℝ) * ‖p.1 - q.1‖)
        (f := fun t => (P.D y.val).k (0, t) - (P.D β.val).k (0, t)) (by
          intro t ht
          rw [uIoc_of_le hp.2.1] at ht
          rw [Real.norm_eq_abs]
          exact hParameter β y t ⟨ht.1, ht.2.trans hr.2⟩ ⟨ht.1, ht.2.trans hp.2.2⟩)
      simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hp.2.1, mul_comm] using hInt
    have hRad : dist ((P.D β.val).affine p.2) ((P.D β.val).affine q.2) ≤ K * |p.2 - q.2| := by
      have hInt := (affine_clock_integral (P.D β.val) (hUpper β) hr hq.2 hpq).2
      rw [Real.dist_eq, abs_sub_comm ((P.D β.val).affine p.2), ← hInt]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := p.2) (b := q.2) (C := (K : ℝ)) (f := fun t => (P.D β.val).k (0, t)) (by
          intro t ht
          rw [uIoc_of_le hpq] at ht
          rw [Real.norm_eq_abs]
          exact hUpper β t ⟨hr.1.trans_lt ht.1, ht.2.trans hq.2.2⟩)
      simpa only [Real.norm_eq_abs, abs_sub_comm q.2 p.2, mul_comm] using h
    have hParamDist : ‖p.1 - q.1‖ ≤ dist p q := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
    have hRadiusDist : |p.2 - q.2| ≤ dist p q := by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
    have hpR : p.2 ≤ R := hp.2.2.trans (hR y)
    calc
      _ ≤ dist ((P.D y.val).affine p.2) ((P.D β.val).affine p.2) +
          dist ((P.D β.val).affine p.2) ((P.D β.val).affine q.2) := dist_triangle _ _ _
      _ ≤ p.2 * (Kθ * ‖p.1 - q.1‖) + K * |p.2 - q.2| := add_le_add hSame hRad
      _ ≤ R * (Kθ * dist p q) + K * dist p q :=
        add_le_add (mul_le_mul hpR (mul_le_mul_of_nonneg_left hParamDist Kθ.coe_nonneg)
          (mul_nonneg Kθ.coe_nonneg (norm_nonneg _)) R.coe_nonneg)
          (mul_le_mul_of_nonneg_left hRadiusDist K.coe_nonneg)
      _ = _ := by push_cast; ring
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  rcases le_total p.2 q.2 with hpq | hqp
  · exact hOrdered p q hp hq hpq
  · rw [dist_comm ((P.D p.1).affine p.2), dist_comm p q]
    exact hOrdered q p hq hp hqp

private def markedRadius (P : Prior e χ b H) (θ : P.box) (v : ℝ) : ℝ :=
  let D := P.D θ.val
  Function.invFunOn D.affine (Icc 0 D.rim) (v * D.B)

private theorem markedRadius_spec (θ : P.box) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    markedRadius P θ v ∈ Icc 0 (P.D θ.val).rim ∧
      (P.D θ.val).affine (markedRadius P θ v) = v * (P.D θ.val).B := by
  let D := P.D θ.val
  have hB := D.regular.2.2.2.2.2.2.1.le
  have ht : v * D.B ∈ Icc 0 D.B := ⟨mul_nonneg hv.1 hB, by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hv.2 hB⟩
  obtain ⟨r, hr, hrVal⟩ := (faceAffine_image D).symm ▸ ht
  change Function.invFunOn D.affine (Icc 0 D.rim) (v * D.B) ∈ Icc 0 D.rim ∧ _
  unfold markedRadius
  dsimp only
  change Function.invFunOn D.affine (Icc 0 D.rim) (v * D.B) ∈ Icc 0 D.rim ∧
    D.affine (Function.invFunOn D.affine (Icc 0 D.rim) (v * D.B)) = v * D.B
  rw [← hrVal, D.affineClock.2.1.injOn.leftInvOn_invFunOn hr]
  exact ⟨hr, rfl⟩

private theorem affine_at_common_radius {Lₐ : ℝ≥0}
    (hAffine : LipschitzOnWith Lₐ (fun a : Param × ℝ => (P.D a.1).affine a.2) (priorRadiusPairs P))
    (β y : P.box) {r : ℝ} (hβ : r ∈ Icc 0 (P.D β.val).rim) (hy : r ∈ Icc 0 (P.D y.val).rim) :
    |(P.D y.val).affine r - (P.D β.val).affine r| ≤ Lₐ * ‖y.val - β.val‖ := by
  have hPair : dist (y.val, r) (β.val, r) = ‖y.val - β.val‖ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
  have hClose := hAffine.dist_le_mul (y.val, r) ⟨y.property, hy⟩ (β.val, r) ⟨β.property, hβ⟩
  rwa [hPair, Real.dist_eq] at hClose

private theorem markedRadius_ordered {k₀ L_B : ℝ} {Lₐ : ℝ≥0} (hk₀ : 0 < k₀)
    (hLower : ∀ θ : P.box, ∀ r ∈ Ioc 0 (P.D θ.val).rim, k₀ ≤ (P.D θ.val).k (0, r))
    (hAffine : LipschitzOnWith Lₐ (fun a : Param × ℝ => (P.D a.1).affine a.2) (priorRadiusPairs P))
    {β y : P.box} {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (hB : |(P.D y.val).B - (P.D β.val).B| ≤ L_B * ‖y.val - β.val‖)
    (hOrder : markedRadius P β v ≤ markedRadius P y v) :
    markedRadius P y v - markedRadius P β v ≤
      ((L_B + Lₐ) / k₀) * ‖y.val - β.val‖ := by
  let r := markedRadius P β v
  let s := markedRadius P y v
  obtain ⟨hr, hrVal⟩ := markedRadius_spec β hv
  obtain ⟨hs, hsVal⟩ := markedRadius_spec y hv
  have hCommon : r ∈ Icc 0 (P.D y.val).rim := ⟨hr.1, hOrder.trans hs.2⟩
  have hSec := affine_secant_lower (P.D y.val) (hLower y) hCommon hs hOrder
  have hClose := affine_at_common_radius hAffine β y hr hCommon
  have hTime :
      v * ((P.D y.val).B - (P.D β.val).B) ≤ L_B * ‖y.val - β.val‖ := by
    calc
      _ ≤ v * |(P.D y.val).B - (P.D β.val).B| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hv.1
      _ ≤ |(P.D y.val).B - (P.D β.val).B| := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hv.2
          (abs_nonneg ((P.D y.val).B - (P.D β.val).B))
      _ ≤ _ := hB
  have hSlope : k₀ * (s - r) ≤ (L_B + Lₐ) * ‖y.val - β.val‖ := by
    calc
      _ ≤ (P.D y.val).affine s - (P.D y.val).affine r := hSec
      _ = v * ((P.D y.val).B - (P.D β.val).B) +
          ((P.D β.val).affine r - (P.D y.val).affine r) := by
        change (P.D y.val).affine (markedRadius P y v) - _ = _
        have hrVal' : (P.D β.val).affine r = v * (P.D β.val).B := hrVal
        rw [hsVal, hrVal']
        ring
      _ ≤ L_B * ‖y.val - β.val‖ + Lₐ * ‖y.val - β.val‖ := by
        refine add_le_add hTime ((le_abs_self _).trans ?_)
        rwa [abs_sub_comm]
      _ = _ := by ring
  change s - r ≤ ((L_B + (Lₐ : ℝ)) / k₀) * ‖y.val - β.val‖
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hk₀).2 (by simpa only [mul_comm (s - r) k₀] using hSlope)

/-- The affine length, marked radius, area and chart mark are uniformly
Lipschitz in the prior parameter at every normalized observation time. -/
theorem exists_marks_lipschitz {R k₀ : ℝ} {Lᵣ Lₐ L_q : ℝ≥0}
    (hR : ∀ θ : P.box, (P.D θ.val).rim ≤ R)
    (hRim : LipschitzOnWith Lᵣ (fun θ => (P.D θ).rim) P.box)
    (hk₀ : 0 < k₀)
    (hLower : ∀ θ : P.box, ∀ r ∈ Ioc 0 (P.D θ.val).rim, k₀ ≤ (P.D θ.val).k (0, r))
    (hAffine : LipschitzOnWith Lₐ (fun a : Param × ℝ => (P.D a.1).affine a.2) (priorRadiusPairs P))
    (hChart : LipschitzOnWith L_q (fun a : Param × ℝ => (P.D a.1).q (0, a.2)) (priorRadiusPairs P)) :
    ∃ A ≥ (0 : ℝ), ∀ (β y : P.box), ∀ v ∈ Icc (0 : ℝ) 1,
      ‖marks P y v - marks P β v‖ ≤ A * ‖y.val - β.val‖ := by
  have hR₀ : 0 ≤ R := ((P.D P.center).regular.2.2.2.2.2.1.le).trans
    (hR ⟨P.center, Metric.mem_closedBall_self P.positive.1.le⟩)
  let B := (Lₐ : ℝ) * (1 + Lᵣ)
  let D := (B + Lₐ) / k₀
  let Q := (L_q : ℝ) * (1 + D)
  let A := 8 * Real.pi * R * D
  have hB₀ : 0 ≤ B := by dsimp [B]; positivity
  have hD₀ : 0 ≤ D := div_nonneg (add_nonneg hB₀ Lₐ.coe_nonneg) hk₀.le
  have hQ₀ : 0 ≤ Q := by dsimp [Q]; positivity
  have hA₀ : 0 ≤ A := by dsimp [A]; positivity
  have hB (β y : P.box) : |(P.D y.val).B - (P.D β.val).B| ≤ B * ‖y.val - β.val‖ := by
    have hy : (y.val, (P.D y.val).rim) ∈ priorRadiusPairs P :=
      ⟨y.property, (P.D y.val).regular.2.2.2.2.2.1.le, le_rfl⟩
    have hβ : (β.val, (P.D β.val).rim) ∈ priorRadiusPairs P :=
      ⟨β.property, (P.D β.val).regular.2.2.2.2.2.1.le, le_rfl⟩
    have ha := hAffine.dist_le_mul _ hy _ hβ
    change dist ((P.D y.val).affine (P.D y.val).rim) ((P.D β.val).affine (P.D β.val).rim) ≤ _ at ha
    rw [show (P.D y.val).affine (P.D y.val).rim = (P.D y.val).B from (P.D y.val).ends.2.1,
      show (P.D β.val).affine (P.D β.val).rim = (P.D β.val).B from (P.D β.val).ends.2.1] at ha
    rw [Real.dist_eq, Prod.dist_eq, dist_eq_norm y.val β.val, Real.dist_eq] at ha
    refine ha.trans ?_
    dsimp only [B]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ Lₐ.coe_nonneg
    apply max_le
    · exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Lᵣ.coe_nonneg])
    · exact (by simpa only [dist_eq_norm, Real.norm_eq_abs] using
        hRim.dist_le_mul y.val y.property β.val β.property :
        |(P.D y.val).rim - (P.D β.val).rim| ≤ Lᵣ * ‖y.val - β.val‖).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  refine ⟨max B (max D (max A Q)), hB₀.trans (le_max_left _ _), fun β y v hv => ?_⟩
  let r := markedRadius P β v
  let s := markedRadius P y v
  have hr := (markedRadius_spec β hv).1
  have hs := (markedRadius_spec y hv).1
  have hDist : |s - r| ≤ D * ‖y.val - β.val‖ := by
    rcases le_total r s with hrs | hsr
    · rw [abs_of_nonneg (sub_nonneg.mpr hrs)]
      exact markedRadius_ordered hk₀ hLower hAffine hv (hB β y) hrs
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsr)]
      simpa only [norm_sub_rev β.val y.val] using
        markedRadius_ordered hk₀ hLower hAffine hv (hB y β) hsr
  have hArea : |4 * Real.pi * s^2 - 4 * Real.pi * r^2| ≤ A * ‖y.val - β.val‖ := by
    rw [show 4 * Real.pi * s^2 - 4 * Real.pi * r^2 = (4 * Real.pi * (s + r)) * (s - r) by ring,
      abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (add_nonneg hs.1 hr.1))]
    have hSum : s + r ≤ 2 * R := by linarith [hs.2.trans (hR y), hr.2.trans (hR β)]
    calc
      _ ≤ (4 * Real.pi * (2 * R)) * (D * ‖y.val - β.val‖) := by
        gcongr
      _ = _ := by dsimp [A]; ring
  have hCoord : ‖(P.D y.val).q (0, s) - (P.D β.val).q (0, r)‖ ≤ Q * ‖y.val - β.val‖ := by
    have hq : ‖(P.D y.val).q (0, s) - (P.D β.val).q (0, r)‖ ≤
        L_q * max ‖y.val - β.val‖ |s - r| := by
      simpa only [dist_eq_norm, Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs] using
        hChart.dist_le_mul (y.val, s) ⟨y.property, hs⟩ (β.val, r) ⟨β.property, hr⟩
    refine hq.trans ?_
    dsimp only [Q]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ L_q.coe_nonneg
    apply max_le
    · exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    · exact hDist.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  change max ‖(P.D y.val).B - (P.D β.val).B‖
    (max ‖s - r‖ (max ‖4 * Real.pi * s^2 - 4 * Real.pi * r^2‖
      ‖(P.D y.val).q (0, s) - (P.D β.val).q (0, r)‖)) ≤ _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  have hNorm : 0 ≤ ‖y.val - β.val‖ := norm_nonneg _
  refine max_le ((hB β y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hNorm)) ?_
  refine max_le (hDist.trans (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) hNorm)) ?_
  exact max_le
    (hArea.trans (mul_le_mul_of_nonneg_right
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hNorm))
    (hCoord.trans (mul_le_mul_of_nonneg_right
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hNorm))

end QG.Scalar.Measurements.Stations
