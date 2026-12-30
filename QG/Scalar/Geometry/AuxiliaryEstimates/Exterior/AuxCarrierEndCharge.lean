import QG.Canonical.Slab
import QG.Canonical.EnergyFlux
import QG.Geometry.Constraints.FluxLimit
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpacetimeThree

/-! A rate criterion for conservation of the canonical ADM charges on the harmonic carrier. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Geometry
open scoped Topology

namespace QG.Canonical.Lab

/-- Reciprocal spatial radius including the compact part of the slice. -/
def endRateWeight (x : Space3) : ℝ := (1 + ‖x‖)⁻¹

private theorem endRateWeight_nonneg (x : Space3) : 0 ≤ endRateWeight x := by
  unfold endRateWeight
  positivity

private theorem endRateWeight_le_one (x : Space3) : endRateWeight x ≤ 1 :=
  inv_le_one_of_one_le₀ (by simp)

/-- A cubic decay bound makes the actual coordinate sphere integral vanish.
The proof uses the Euclidean angular measure appearing in `EndCharge`. -/
theorem surfaceFlux_tendsto_zero_of_cubic {v : Vector3} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ i x, ‖v i x‖ ≤ C * endRateWeight x ^ 3) :
    Tendsto (surfaceFlux v) atTop (𝓝 0) := by
  have hInv : Tendsto (fun r : ℝ => (1 + r)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop tendsto_id)
  have hLim := (hInv.const_mul (3 * C)).mul_const (angular.real univ)
  rw [mul_zero, zero_mul] at hLim
  refine squeeze_zero_norm' ?_ hLim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  rw [surfaceFlux, ← integral_const_mul]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with n
  have hn : ‖n.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using n.property
  have hx : ‖r • n.val‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr, hn, mul_one]
  have hNormal : ‖normalComponent v r n‖ ≤ 3 * (C * (1 + r)⁻¹ ^ 3) := by
    unfold normalComponent
    calc
      _ ≤ ∑ i : Axis, ‖n.val i * v i (r • n.val)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Axis, C * (1 + r)⁻¹ ^ 3 := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul]
        have hni := (PiLp.norm_apply_le n.val i).trans hn.le
        refine (mul_le_of_le_one_left (norm_nonneg _) hni).trans ?_
        simpa only [endRateWeight, hx] using hv i (r • n.val)
      _ = _ := by simp [Axis]
  have hScale : r ^ 2 * ((1 + r)⁻¹ ^ 3) ≤ (1 + r)⁻¹ := by
    have hR : 0 < 1 + r := by linarith
    have hR2 : r ^ 2 ≤ (1 + r) ^ 2 := by nlinarith
    calc
      _ ≤ (1 + r) ^ 2 * ((1 + r)⁻¹ ^ 3) :=
        mul_le_mul_of_nonneg_right hR2 (by positivity)
      _ = _ := by field_simp
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg r)]
  calc
    _ ≤ r ^ 2 * (3 * (C * (1 + r)⁻¹ ^ 3)) := mul_le_mul_of_nonneg_left hNormal (sq_nonneg r)
    _ = 3 * C * (r ^ 2 * (1 + r)⁻¹ ^ 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hScale (by positivity)

/-- Rates in the physical time coordinate, uniform on a closed date
interval. Configuration gradients and the densitized momentum have the
extra inverse radius that makes the finite-time flux change vanish. -/
structure CarrierEndRates (c : Constants) (Z : Development) (I : Set ℝ) (C : ℝ) : Prop where
  metric_regular : ∀ t ∈ I, MatSmooth 2 (sliceMetric Z t)
  momentum_regular : ∀ t ∈ I, MatSmooth 1 (sliceMomentum c Z t)
  metric_bound : ∀ t ∈ I, ∀ i j x, ‖sliceMetric Z t x i j‖ ≤ C
  momentum_bound : ∀ t ∈ I, ∀ i j x, ‖sliceMomentum c Z t x i j‖ ≤ C * endRateWeight x ^ 2
  metric_rate : ∀ t ∈ I, ∀ i j x, ∃ w,
    HasDerivAt (fun s => sliceMetric Z s x i j) w t ∧ ‖w‖ ≤ C * endRateWeight x ^ 2
  metric_gradient_rate : ∀ t ∈ I, ∀ i j k x, ∃ w,
    HasDerivAt (fun s => partialD (fun y => sliceMetric Z s y i j) k x) w t ∧
      ‖w‖ ≤ C * endRateWeight x ^ 3
  momentum_rate : ∀ t ∈ I, ∀ i j x, ∃ w,
    HasDerivAt (fun s => sliceMomentum c Z s x i j) w t ∧ ‖w‖ ≤ C * endRateWeight x ^ 3

private theorem finite_date_difference {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (h : ∀ s ∈ Icc a b, ∃ w, HasDerivAt f w s ∧ ‖w‖ ≤ C) :
    ‖f b - f a‖ ≤ C * (b - a) := by
  choose w hw hbound using h
  let rate (s : ℝ) := if hs : s ∈ Icc a b then w s hs else 0
  have hWithin (s : ℝ) (hs : s ∈ Icc a b) : HasDerivWithinAt f (rate s) (Icc a b) s := by
    simpa only [rate, dite_eq_left hs] using (hw s hs).hasDerivWithinAt
  have hRate (s : ℝ) (hs : s ∈ Ico a b) : ‖rate s‖ ≤ C := by
    have hs' := Ico_subset_Icc_self hs
    simpa only [rate, dite_eq_left hs'] using hbound s hs'
  exact norm_image_sub_le_of_norm_deriv_le_segment' hWithin hRate b ⟨hab, le_rfl⟩

private theorem admVector_current_of_metric {h : Metric3} (hh : MatSmooth 2 h) :
    Current (admVector h) := by
  intro i
  exact (ContDiff.sum fun j _ => partialD_smooth (m := 1) (hh i j) j).sub
    (partialD_smooth (m := 1) (ContDiff.sum fun j _ => hh j j) i)

private theorem CarrierEndRates.admVector_difference {c : Constants} {Z : Development}
    {a b C : ℝ} (h : CarrierEndRates c Z (Icc a b) C) (hab : a ≤ b)
    (i : Axis) (x : Space3) :
    ‖(admVector (sliceMetric Z b) - admVector (sliceMetric Z a)) i x‖ ≤
      (6 * C * (b - a)) * endRateWeight x ^ 3 := by
  let A := C * endRateWeight x ^ 3 * (b - a)
  have hRate (i j k : Axis) :
      ‖partialD (fun y => sliceMetric Z b y i j) k x -
        partialD (fun y => sliceMetric Z a y i j) k x‖ ≤ A :=
    finite_date_difference hab (fun s hs => h.metric_gradient_rate s hs i j k x)
  have hTrace (t : ℝ) (ht : t ∈ Icc a b) :
      partialD (fun y => ∑ j, sliceMetric Z t y j j) i x =
        ∑ j, partialD (fun y => sliceMetric Z t y j j) i x :=
    partialD_sum _ (fun j _ => (h.metric_regular t ht j j).differentiable (by decide) x) i
  simp only [Pi.sub_apply, admVector, hTrace b ⟨hab,le_rfl⟩, hTrace a ⟨le_rfl,hab⟩]
  rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hsum (f : Axis → ℝ) (hf : ∀ j, ‖f j‖ ≤ A) : ‖∑ j, f j‖ ≤ 3 * A := by
    refine (norm_sum_le _ _).trans ?_
    simpa [Axis] using (Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hf j))
  calc
    _ ≤ 3 * A + 3 * A := (norm_sub_le _ _).trans
      (add_le_add (hsum _ fun j => hRate i j j) (hsum _ fun j => hRate j j i))
    _ = _ := by dsimp [A]; ring

private theorem CarrierEndRates.momentumVector_difference {c : Constants} {Z : Development}
    {a b C : ℝ} (h : CarrierEndRates c Z (Icc a b) C) (hC : 0 ≤ C) (hab : a ≤ b)
    (i k : Axis) (x : Space3) :
    ‖(momentumVector (sliceMetric Z b) (sliceMomentum c Z b) i -
      momentumVector (sliceMetric Z a) (sliceMomentum c Z a) i) k x‖ ≤
      (6 * C ^ 2 * (b - a)) * endRateWeight x ^ 3 := by
  let w := endRateWeight x
  let A := C ^ 2 * (b - a) * w ^ 3
  have hw := endRateWeight_nonneg x
  have h4 : w ^ 4 ≤ w ^ 3 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (endRateWeight_le_one x)
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hb : b ∈ Icc a b := ⟨hab,le_rfl⟩
  simp only [Pi.sub_apply, momentumVector, ← Finset.sum_sub_distrib]
  have hProd (j : Axis) :
      ‖sliceMetric Z b x i j * sliceMomentum c Z b x j k -
        sliceMetric Z a x i j * sliceMomentum c Z a x j k‖ ≤ 2 * A := by
    have hΔg := finite_date_difference hab (fun s hs => h.metric_rate s hs i j x)
    have hΔP := finite_date_difference hab (fun s hs => h.momentum_rate s hs j k x)
    rw [show sliceMetric Z b x i j * sliceMomentum c Z b x j k -
        sliceMetric Z a x i j * sliceMomentum c Z a x j k =
        (sliceMetric Z b x i j - sliceMetric Z a x i j) * sliceMomentum c Z b x j k +
        sliceMetric Z a x i j * (sliceMomentum c Z b x j k - sliceMomentum c Z a x j k) by ring]
    calc
      _ ≤ ‖(sliceMetric Z b x i j - sliceMetric Z a x i j) * sliceMomentum c Z b x j k‖ +
          ‖sliceMetric Z a x i j * (sliceMomentum c Z b x j k - sliceMomentum c Z a x j k)‖ :=
        norm_add_le _ _
      _ ≤ (C * w ^ 2 * (b-a)) * (C * w ^ 2) + C * (C * w ^ 3 * (b-a)) := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul hΔg (h.momentum_bound b hb j k x) (norm_nonneg _) (by positivity))
          (mul_le_mul (h.metric_bound a ha i j x) hΔP (norm_nonneg _) hC)
      _ = C ^ 2 * (b-a) * w ^ 4 + A := by dsimp [A]; ring
      _ ≤ A + A := add_le_add (mul_le_mul_of_nonneg_left h4 (by positivity)) le_rfl
      _ = _ := by ring
  calc
    _ ≤ ∑ j : Axis, ‖sliceMetric Z b x i j * sliceMomentum c Z b x j k -
          sliceMetric Z a x i j * sliceMomentum c Z a x j k‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Axis, 2 * A := Finset.sum_le_sum fun j _ => hProd j
    _ = _ := by simp [Axis, A, w]; ring

/-- The finite signed date interval carries the same actual ADM energy and
all three covariant momenta. The two endpoints use the same coordinate
spheres and the normalization of `Lab.EndCharge`. -/
theorem endCharge_iff_of_carrierEndRates {c : Constants} {Z : Development} {a b C : ℝ}
    {p : QG.ScalarModel.Four} (hab : a ≤ b) (hC : 0 ≤ C) (h : CarrierEndRates c Z (Icc a b) C) :
    EndCharge c Z a p ↔ EndCharge c Z b p := by
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hb : b ∈ Icc a b := ⟨hab,le_rfl⟩
  let A (t : ℝ) := surfaceFlux (admVector (sliceMetric Z t))
  let P (t : ℝ) (i : Axis) := surfaceFlux (momentumVector (sliceMetric Z t) (sliceMomentum c Z t) i)
  have hA : Tendsto (fun r => A b r - A a r) atTop (𝓝 0) := by
    refine (surfaceFlux_tendsto_zero_of_cubic (by positivity) (h.admVector_difference hab)).congr ?_
    intro r
    exact surfaceFlux_sub (admVector_current_of_metric (h.metric_regular b hb))
      (admVector_current_of_metric (h.metric_regular a ha)) r
  have hP (i : Axis) : Tendsto (fun r => P b i r - P a i r) atTop (𝓝 0) := by
    refine (surfaceFlux_tendsto_zero_of_cubic (by positivity) (h.momentumVector_difference hC hab i)).congr ?_
    intro r
    exact surfaceFlux_sub
      (Energy.momentumVector_current (fun j k => (h.metric_regular b hb j k).of_le (by decide))
        (h.momentum_regular b hb) i)
      (Energy.momentumVector_current (fun j k => (h.metric_regular a ha j k).of_le (by decide))
        (h.momentum_regular a ha) i) r
  have hAd : Tendsto (fun r => A b r / c.gamma - A a r / c.gamma) atTop (𝓝 0) := by
    simpa only [sub_div, zero_div] using hA.div_const c.gamma
  have hPd (i : Axis) : Tendsto (fun r => -2 * P b i r - -2 * P a i r) atTop (𝓝 0) := by
    simpa only [mul_sub, mul_zero] using (hP i).const_mul (-2 : ℝ)
  change (Tendsto (fun r => A a r / c.gamma) atTop (𝓝 p.1) ∧
      ∀ i, Tendsto (fun r => -2 * P a i r) atTop (𝓝 (p.2 i))) ↔
    (Tendsto (fun r => A b r / c.gamma) atTop (𝓝 p.1) ∧
      ∀ i, Tendsto (fun r => -2 * P b i r) atTop (𝓝 (p.2 i)))
  constructor
  · intro hp
    exact ⟨by simpa only [sub_add_cancel, zero_add] using hAd.add hp.1,
      fun i => by simpa only [sub_add_cancel, zero_add] using (hPd i).add (hp.2 i)⟩
  · intro hp
    exact ⟨by simpa only [sub_sub_cancel, sub_zero] using hp.1.sub hAd,
      fun i => by simpa only [sub_sub_cancel, sub_zero] using (hp.2 i).sub (hPd i)⟩

end QG.Canonical.Lab

namespace QG.Scalar.Geometry.AuxiliaryPrice

open QG.Canonical QG.Canonical.Lab
open scoped Matrix.Norms.Frobenius

open private reducedField reducedInverse_time_ne from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxReducedCoefficients
open private carrier_timeDeriv_of_d4 from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpacetimeThree

private theorem norm_reducedAcceleration_le {c : Constants} {z : ReducedComponent → ℝ}
    {j : ReducedComponent} {w : ReducedRate → ℝ} {m : Axis → Index → ℝ} {K A B : ℝ}
    (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hP : ∀ a b, ‖reducedPrincipal z a b‖ ≤ K)
    (hQ : ∀ i k, ‖reducedQuadratic c z j i k‖ ≤ K)
    (hm : ∀ a b, ‖m a b‖ ≤ A) (hw : ∀ i, ‖w i‖ ≤ B) :
    ‖reducedAcceleration c z j w m‖ ≤
      (Fintype.card Axis : ℝ) * Fintype.card Index * K * A +
      (Fintype.card ReducedRate : ℝ) ^ 2 * K * B ^ 2 := by
  unfold reducedAcceleration
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc
      _ ≤ ∑ a : Axis, ∑ b : Index, ‖reducedPrincipal z a b * m a b‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _ : Axis, ∑ _ : Index, K * A := by
        exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          rw [norm_mul]
          exact mul_le_mul (hP a b) (hm a b) (norm_nonneg _) hK
      _ = _ := by simp; ring
  · calc
      _ ≤ ∑ i : ReducedRate, ∑ k : ReducedRate, ‖reducedQuadratic c z j i k * (w i * w k)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _ : ReducedRate, ∑ _ : ReducedRate, K * (B * B) := by
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
          simp only [norm_mul]
          exact mul_le_mul (hQ i k) (mul_le_mul (hw i) (hw k) (norm_nonneg _) hB) (by positivity) hK
      _ = _ := by simp; ring

/-- There is one coefficient bound on a fixed near-flat chart, before any
date, exterior point or phase of the harmonic carrier is chosen. -/
theorem exists_carrierExterior_coefficients (c : Constants) :
    ∃ ε > 0, ∃ K ≥ 0, ∀ z : ReducedComponent → ℝ, ‖z‖ < ε →
      reducedInverse z 0 0 ≠ 0 ∧
      (∀ a b, ‖reducedPrincipal z a b‖ ≤ K) ∧
      ∀ j i k, ‖reducedQuadratic c z j i k‖ ≤ K := by
  let P := ∑ a : Axis, ∑ b : Index, (‖reducedPrincipal 0 a b‖ + 1)
  let Q := ∑ j : ReducedComponent, ∑ i : ReducedRate, ∑ k : ReducedRate,
    (‖reducedQuadratic c 0 j i k‖ + 1)
  have hP (a : Axis) (b : Index) : ‖reducedPrincipal 0 a b‖ + 1 ≤ P :=
    (Finset.single_le_sum (f := fun b' => ‖reducedPrincipal 0 a b'‖ + 1)
      (fun _ _ => by positivity) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a' => ∑ b' : Index, (‖reducedPrincipal 0 a' b'‖ + 1))
        (fun _ _ => by positivity) (Finset.mem_univ a))
  have hQ (j : ReducedComponent) (i k : ReducedRate) : ‖reducedQuadratic c 0 j i k‖ + 1 ≤ Q :=
    (Finset.single_le_sum (f := fun k' => ‖reducedQuadratic c 0 j i k'‖ + 1)
      (fun _ _ => by positivity) (Finset.mem_univ k)).trans
    ((Finset.single_le_sum (f := fun i' => ∑ k' : ReducedRate, (‖reducedQuadratic c 0 j i' k'‖ + 1))
      (fun _ _ => by positivity) (Finset.mem_univ i)).trans
      (Finset.single_le_sum
        (f := fun j' => ∑ i' : ReducedRate, ∑ k' : ReducedRate, (‖reducedQuadratic c 0 j' i' k'‖ + 1))
        (fun _ _ => by positivity) (Finset.mem_univ j)))
  have hInv : ∀ᶠ z in 𝓝 (0 : ReducedComponent → ℝ), reducedInverse z 0 0 ≠ 0 :=
    (analyticAt_reducedInverse 0 0).continuousAt.eventually_ne reducedInverse_time_ne
  have hp : ∀ᶠ z in 𝓝 (0 : ReducedComponent → ℝ), ∀ a b, ‖reducedPrincipal z a b‖ ≤ P := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    exact ((analyticAt_reducedPrincipal a b).continuousAt.norm.eventually
      (gt_mem_nhds (lt_add_one ‖reducedPrincipal 0 a b‖))).mono fun z hz => hz.le.trans (hP a b)
  have hq : ∀ᶠ z in 𝓝 (0 : ReducedComponent → ℝ), ∀ j i k, ‖reducedQuadratic c z j i k‖ ≤ Q := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    exact ((analyticAt_reducedQuadratic c j i k).continuousAt.norm.eventually
      (gt_mem_nhds (lt_add_one ‖reducedQuadratic c 0 j i k‖))).mono fun z hz => hz.le.trans (hQ j i k)
  obtain ⟨ε,hε,hεB⟩ := Metric.mem_nhds_iff.mp (hInv.and (hp.and hq))
  refine ⟨ε,hε,max P Q, le_trans (show 0 ≤ P by dsimp [P]; positivity) (le_max_left _ _),?_⟩
  intro z hz
  have hz' : z ∈ ball 0 ε := by simpa using hz
  obtain ⟨hI,hPr,hQu⟩ := hεB hz'
  exact ⟨hI,fun a b => (hPr a b).trans (le_max_left _ _),
    fun j i k => (hQu j i k).trans (le_max_right _ _)⟩

set_option maxHeartbeats 4500000 in
/-- From the actual reduced wave equation and the spatial Hessian and
mixed-jet bound, recover the sharper time rate from its entrance rate.
A second use of the wave equation gains the third power for the pure
time acceleration. All constants are uniform on the closed signed dates. -/
theorem carrierExterior_temporal_rates_of_wave {c : Constants} {Z : Development}
    {a b t₀ ε K C : ℝ} (ht₀ : t₀ ∈ Icc a b) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hCoeff : ∀ z : ReducedComponent → ℝ, ‖z‖ < ε →
      reducedInverse z 0 0 ≠ 0 ∧ (∀ i k, ‖reducedPrincipal z i k‖ ≤ K) ∧
      ∀ j i k, ‖reducedQuadratic c z j i k‖ ≤ K)
    (hChart : ∀ t ∈ Icc a b, ∀ x, ‖fun j => carrierField Z j (t,x)‖ < ε)
    (hMetric : ∀ t ∈ Icc a b, ∀ x, ContDiffAt ℝ 2 Z.1 (t,x))
    (hScalar : ∀ t ∈ Icc a b, ∀ x, ContDiffAt ℝ 2 Z.2 (t,x))
    (hReduced : ∀ t ∈ Icc a b, ∀ x, Gauge.ReducedEinsteinScalar c Z.1 Z.2 (t,x))
    (hFirst : ∀ t ∈ Icc a b, ∀ j k x, ‖d4 (carrierField Z j) k (t,x)‖ ≤ C * endRateWeight x)
    (hSpatial : ∀ t ∈ Icc a b, ∀ j (i : Axis) x,
      ‖d4 (carrierField Z j) i.succ (t,x)‖ ≤ C * endRateWeight x ^ 2)
    (hMixed : ∀ t ∈ Icc a b, ∀ j (i : Axis) k x,
      ‖d4 (d4 (carrierField Z j) k) i.succ (t,x)‖ ≤ C * endRateWeight x ^ 3)
    (hEntrance : ∀ j x, ‖d4 (carrierField Z j) 0 (t₀,x)‖ ≤ C * endRateWeight x ^ 2) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ t ∈ Icc a b, ∀ j x,
      ‖d4 (carrierField Z j) 0 (t,x)‖ ≤ C₁ * endRateWeight x ^ 2 ∧
      ‖d4 (d4 (carrierField Z j) 0) 0 (t,x)‖ ≤ C₂ * endRateWeight x ^ 3 := by
  let M : ℝ := (Fintype.card Axis : ℝ) * Fintype.card Index * K * C
  let N : ℝ := (Fintype.card ReducedRate : ℝ) ^ 2 * K
  let D := M + N * C ^ 2
  let C₁ := C + D * (b - a)
  let C₂ := M + N * C₁ ^ 2
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hSpeed (j : ReducedComponent) (k : Index) :
      d4 (reducedField Z.1 Z.2 j) k = d4 (carrierField Z j) k := by
    funext p
    cases j <;> simp only [reducedField, carrierField, Sum.elim_inl, Sum.elim_inr, d4, fderiv_sub_const]
  have hTemporal (t : ℝ) (ht : t ∈ Icc a b) (j : ReducedComponent) (x : Space3)
      {B : ℝ} (hB : 0 ≤ B) (hJet : ∀ k l, ‖d4 (carrierField Z k) l (t,x)‖ ≤ B) :
      ‖d4 (d4 (carrierField Z j) 0) 0 (t,x)‖ ≤ M * endRateWeight x ^ 3 + N * B ^ 2 := by
    let p : QG.ScalarModel.Four := (t,x)
    let z := fun j => carrierField Z j p
    have hz : reducedMetric z = Z.1 p := by
      ext i k
      change flat4 i k + (Z.1 p i k - flat4 i k) = Z.1 p i k
      ring
    obtain ⟨hInv,hP,hQ⟩ := hCoeff z (hChart t ht x)
    have hInv' : (Z.1 p)⁻¹ 0 0 ≠ 0 := by simpa only [reducedInverse,hz] using hInv
    have hEq := (reducedEinsteinScalar_iff_acceleration c z Z.1 Z.2 p hz hInv'
      (hMetric t ht x) (hScalar t ht x)).mp (hReduced t ht x) j
    simp_rw [hSpeed] at hEq
    rw [hEq]
    refine (norm_reducedAcceleration_le hK hB
      hP (hQ j) (hMixed t ht j · · x) (fun k => hJet k.2 k.1)).trans_eq ?_
    dsimp [M,N]
    ring
  have hLow (t : ℝ) (ht : t ∈ Icc a b) (j : ReducedComponent) (x : Space3) :
      ‖d4 (d4 (carrierField Z j) 0) 0 (t,x)‖ ≤ D * endRateWeight x ^ 2 := by
    let w := endRateWeight x
    have hw := endRateWeight_nonneg x
    have h3 : w ^ 3 ≤ w ^ 2 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) (endRateWeight_le_one x)
    calc
      _ ≤ M * w ^ 3 + N * (C * w) ^ 2 :=
        hTemporal t ht j x (mul_nonneg hC hw) (fun k l => hFirst t ht k l x)
      _ ≤ M * w ^ 2 + N * (C * w) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left h3 hM) le_rfl
      _ = _ := by dsimp [D,w]; ring
  have hHigh (t : ℝ) (ht : t ∈ Icc a b) (j : ReducedComponent) (x : Space3) :
      ‖d4 (carrierField Z j) 0 (t,x)‖ ≤ C₁ * endRateWeight x ^ 2 := by
    let f := fun s => d4 (carrierField Z j) 0 (s,x)
    let B := D * endRateWeight x ^ 2
    have hx := endRateWeight_nonneg x
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hRate (s : ℝ) (hs : s ∈ Icc a b) :
        ∃ v, HasDerivAt f v s ∧ ‖v‖ ≤ B := by
      have hj : ContDiffAt ℝ 2 (carrierField Z j) (s,x) := by
        rcases j with ij | u
        · exact ((ADM.contDiffAt_metric_iff.mp (hMetric s hs x) ij.1 ij.2).sub contDiffAt_const)
        · exact hScalar s hs x
      exact ⟨_,carrier_timeDeriv_of_d4 ((ADM.d4_smooth_at hj 0).differentiableAt one_ne_zero),
        hLow s hs j x⟩
    have hDiff : ‖f t - f t₀‖ ≤ B * |t - t₀| := by
      rcases le_total t₀ t with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        exact finite_date_difference h (fun s hs => hRate s ⟨ht₀.1.trans hs.1,hs.2.trans ht.2⟩)
      · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
        exact finite_date_difference h (fun s hs => hRate s ⟨ht.1.trans hs.1,hs.2.trans ht₀.2⟩)
    have hdate : |t - t₀| ≤ b - a := abs_le.mpr ⟨by linarith [ht.1,ht₀.2], by linarith [ht.2,ht₀.1]⟩
    change ‖f t‖ ≤ _
    calc
      _ ≤ ‖f t - f t₀‖ + ‖f t₀‖ := by simpa only [sub_add_cancel] using norm_add_le (f t - f t₀) (f t₀)
      _ ≤ B * (b-a) + C * endRateWeight x ^ 2 :=
        add_le_add (hDiff.trans (mul_le_mul_of_nonneg_left hdate hB)) (hEntrance j x)
      _ = _ := by dsimp [B,C₁]; ring
  refine ⟨C₁,C₂,hC₁,hC₂,fun t ht j x => ⟨hHigh t ht j x,?_⟩⟩
  let w := endRateWeight x
  have hw := endRateWeight_nonneg x
  have hJet (k : ReducedComponent) (l : Index) :
      ‖d4 (carrierField Z k) l (t,x)‖ ≤ C₁ * w ^ 2 := by
    refine Fin.cases ?_ (fun l => ?_) l
    · exact hHigh t ht k x
    · exact (hSpatial t ht k l x).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg hD (sub_nonneg.mpr hab))) (by positivity))
  have h4 : w ^ 4 ≤ w ^ 3 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (endRateWeight_le_one x)
  calc
    _ ≤ M * w ^ 3 + N * (C₁ * w ^ 2) ^ 2 :=
      hTemporal t ht j x (by positivity) hJet
    _ = M * w ^ 3 + (N * C₁ ^ 2) * w ^ 4 := by ring
    _ ≤ M * w ^ 3 + (N * C₁ ^ 2) * w ^ 3 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by positivity))
    _ = _ := by dsimp [C₂,w]; ring

end QG.Scalar.Geometry.AuxiliaryPrice

namespace QG.Scalar.Geometry.AuxiliaryPrice

open QG.Canonical QG.Canonical.Lab
open scoped Matrix.Norms.Frobenius

private abbrev EndConfig := ReducedComponent → ℝ
private abbrev EndJet := ReducedRate → ℝ

private def endJetColumn (a : Index) : EndJet →L[ℝ] EndConfig :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (a,j)

private def endSpatial (z : EndConfig) : Mat3 := spatialBlock (reducedMetric z)

private def endShift (k : Axis) (z : EndConfig) : ℝ := shiftOf (reducedMetric z) k

private def endLapse (z : EndConfig) : ℝ := lapseOf (reducedMetric z)

private def endSecondForm (z : EndConfig) (i j : Axis) : EndJet →L[ℝ] ℝ :=
  let shiftRate (a : Axis) (k : Axis) :=
    (fderiv ℝ (endShift k) z).comp (endJetColumn a.succ)
  (2 * endLapse z)⁻¹ • (ContinuousLinearMap.proj (0, .inl (i.succ,j.succ)) -
    ∑ k : Axis, (endShift k z • ContinuousLinearMap.proj (k.succ, .inl (i.succ,j.succ)) +
      endSpatial z k j • shiftRate i k + endSpatial z i k • shiftRate j k))

private def endMomentum (c : Constants) (z : EndConfig) (i j : Axis) : EndJet →L[ℝ] ℝ :=
  let B := (endSpatial z)⁻¹
  (Real.sqrt (endSpatial z).det / c.gamma) •
    (∑ l : Axis, B l j • (∑ k : Axis, B i k • endSecondForm z k l) -
      B i j • (∑ k : Axis, ∑ l : Axis, B k l • endSecondForm z k l))

open private reducedMetric_zero from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxReducedCoefficients

private theorem endMetric_entry_smooth {n : WithTop ℕ∞} (i j : Index) :
    ContDiffAt ℝ n (fun z => reducedMetric z i j) (0 : EndConfig) :=
  contDiffAt_const.add
    ((ContinuousLinearMap.proj (.inl (i,j)) : EndConfig →L[ℝ] ℝ).contDiff.contDiffAt)

private theorem endSpatial_zero : endSpatial 0 = 1 := by
  simp [endSpatial, reducedMetric_zero, Energy.spatialBlock_assemble]

private theorem endSpatial_det_smooth {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun z => (endSpatial z).det) (0 : EndConfig) := by
  simp only [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  have hp (s : Finset Axis) : ContDiffAt ℝ n (fun z => ∏ i ∈ s, endSpatial z (σ i) i) 0 := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contDiffAt_const (c := (1 : ℝ)))
    | @insert i s hi h =>
      rw [show (fun z : EndConfig => ∏ j ∈ insert i s, endSpatial z (σ j) j) =
        (fun z => endSpatial z (σ i) i * ∏ j ∈ s, endSpatial z (σ j) j) from
        funext fun _ => Finset.prod_insert hi]
      exact (endMetric_entry_smooth (σ i).succ i.succ).mul h
  exact hp Finset.univ

private theorem endSpatial_inv_entry_smooth {n : WithTop ℕ∞} (i j : Axis) :
    ContDiffAt ℝ n (fun z => (endSpatial z)⁻¹ i j) (0 : EndConfig) := by
  have hs : ContDiffAt ℝ n endSpatial (0 : EndConfig) := by
    let e : Mat3 ≃L[ℝ] (Axis → Axis → ℝ) := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
    apply e.comp_contDiffAt_iff.mp
    exact contDiffAt_pi.mpr fun k => contDiffAt_pi.mpr fun l => endMetric_entry_smooth k.succ l.succ
  have hInv : ContDiffAt ℝ n (fun z => (endSpatial z)⁻¹) (0 : EndConfig) := by
    have h := contDiffAt_ringInverse (𝕜 := ℝ) (n := n) (1 : Mat3ˣ)
    have h' : ContDiffAt ℝ n (Ring.inverse : Mat3 → Mat3) (endSpatial 0) := by
      simpa only [endSpatial_zero, Units.val_one] using h
    simpa only [Matrix.nonsing_inv_eq_ringInverse] using h'.fun_comp 0 hs
  let e : Mat3 ≃L[ℝ] (Axis → Axis → ℝ) := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  exact contDiffAt_pi.mp (contDiffAt_pi.mp (e.comp_contDiffAt_iff.mpr hInv) i) j

private theorem endShift_smooth (k : Axis) : ContDiffAt ℝ 2 (endShift k) 0 := by
  change ContDiffAt ℝ 2 (fun z => ∑ l : Axis, (endSpatial z)⁻¹ k l * reducedMetric z 0 l.succ) 0
  exact ContDiffAt.sum fun l _ => (endSpatial_inv_entry_smooth k l).mul (endMetric_entry_smooth 0 l.succ)

private theorem endLapse_smooth : ContDiffAt ℝ 1 endLapse 0 := by
  have h0 : reducedInverse 0 0 0 = -1 := by rw [reducedInverse_zero]; simp
  have h := (analyticAt_reducedInverse 0 0).contDiffAt (n := 1)
  have hi := (h.inv (show reducedInverse 0 0 0 ≠ 0 by rw [h0]; norm_num)).neg
  exact hi.sqrt (by change -(reducedInverse 0 0 0)⁻¹ ≠ 0; rw [h0]; norm_num)

private theorem endLapse_zero : endLapse 0 = 1 := by
  change Real.sqrt (-(reducedInverse 0 0 0)⁻¹) = 1
  rw [reducedInverse_zero]
  norm_num

private theorem endSecondForm_smooth (i j : Axis) :
    ContDiffAt ℝ 1 (fun z => endSecondForm z i j) 0 := by
  have hDen := (contDiffAt_const.mul endLapse_smooth).inv
    (show 2 * endLapse 0 ≠ 0 by rw [endLapse_zero]; norm_num)
  have hShiftRate (a k : Axis) : ContDiffAt ℝ 1
      (fun z => (fderiv ℝ (endShift k) z).comp (endJetColumn a.succ)) 0 :=
    ((endShift_smooth k).fderiv_right (by norm_num)).clm_comp contDiffAt_const
  exact hDen.smul (contDiffAt_const.sub (ContDiffAt.sum fun k _ =>
    ((((endShift_smooth k).of_le (by norm_num)).smul contDiffAt_const).add
      ((endMetric_entry_smooth k.succ j.succ).smul (hShiftRate i k))).add
      ((endMetric_entry_smooth i.succ k.succ).smul (hShiftRate j k))))

private theorem endMomentum_smooth (c : Constants) (i j : Axis) :
    ContDiffAt ℝ 1 (fun z => endMomentum c z i j) 0 := by
  have hv := ((endSpatial_det_smooth (n := 1)).sqrt
    (by rw [endSpatial_zero, Matrix.det_one]; exact one_ne_zero)).div_const c.gamma
  exact hv.smul ((ContDiffAt.sum fun l _ => (endSpatial_inv_entry_smooth l j).smul
    (ContDiffAt.sum fun k _ => (endSpatial_inv_entry_smooth i k).smul (endSecondForm_smooth k l))).sub
    ((endSpatial_inv_entry_smooth i j).smul (ContDiffAt.sum fun k _ =>
      ContDiffAt.sum fun l _ => (endSpatial_inv_entry_smooth k l).smul (endSecondForm_smooth k l))))

private def endConfig (Z : Development) (p : QG.ScalarModel.Four) : EndConfig := fun j => carrierField Z j p

private def endJet (Z : Development) (p : QG.ScalarModel.Four) : EndJet := fun k => d4 (carrierField Z k.2) k.1 p

private theorem reducedMetric_endConfig (Z : Development) (p : QG.ScalarModel.Four) :
    reducedMetric (endConfig Z p) = Z.1 p := by
  ext i j
  change flat4 i j + (Z.1 p i j - flat4 i j) = Z.1 p i j
  ring

private theorem endConfig_entry_smooth {Z : Development} {p : QG.ScalarModel.Four}
    (hMetric : ContDiffAt ℝ 2 Z.1 p) (hScalar : ContDiffAt ℝ 2 Z.2 p) (j : ReducedComponent) :
    ContDiffAt ℝ 2 (carrierField Z j) p := by
  rcases j with ij | u
  · exact ((ADM.contDiffAt_metric_iff.mp hMetric ij.1 ij.2).sub contDiffAt_const)
  · exact hScalar

set_option maxHeartbeats 2000000 in
private theorem endMomentum_eq (c : Constants) {Z : Development} {p : QG.ScalarModel.Four}
    (hMetric : ContDiffAt ℝ 2 Z.1 p) (hScalar : ContDiffAt ℝ 2 Z.2 p)
    (hShift : ∀ k, DifferentiableAt ℝ (endShift k) (endConfig Z p)) (i j : Axis) :
    endMomentum c (endConfig Z p) i j (endJet Z p) = densitized c Z.1 p i j := by
  have hConfig : DifferentiableAt ℝ (endConfig Z) p :=
    differentiableAt_pi.mpr fun k => (endConfig_entry_smooth hMetric hScalar k).differentiableAt (by norm_num)
  have hRate (a : Index) :
      fderiv ℝ (endConfig Z) p (unit4 a) = endJetColumn a (endJet Z p) := by
    funext k
    let P : EndConfig →L[ℝ] ℝ := ContinuousLinearMap.proj k
    have h := fderiv_comp p P.differentiableAt hConfig
    rw [P.fderiv] at h
    exact congrArg (fun L : QG.ScalarModel.Four →L[ℝ] ℝ => L (unit4 a)) h.symm
  have hShiftRate (a k : Axis) :
      (fderiv ℝ (endShift k) (endConfig Z p)) (endJetColumn a.succ (endJet Z p)) =
        d4 (fun q => shiftOf (Z.1 q) k) a.succ p := by
    have he : endShift k ∘ endConfig Z = fun q => shiftOf (Z.1 q) k := by
      funext q
      simp only [Function.comp_apply, endShift, reducedMetric_endConfig]
    rw [← hRate, ← he, d4, fderiv_comp p (hShift k) hConfig]
    rfl
  have hK (a b : Axis) : endSecondForm (endConfig Z p) a b (endJet Z p) = Kslice Z.1 p a b := by
    simp only [endSecondForm, smul_apply, smul_eq_mul,
      sub_apply, ContinuousLinearMap.proj_apply, sum_apply,
      add_apply, ContinuousLinearMap.comp_apply, hShiftRate, endJet,
      endSpatial, endShift, endLapse, reducedMetric_endConfig, Kslice, Matrix.of_apply]
    simp only [carrierField, Sum.elim_inl, d4, fderiv_sub_const, div_eq_mul_inv]
    ring
  simp only [endMomentum, smul_apply, smul_eq_mul,
    sub_apply, sum_apply, hK,
    endSpatial, reducedMetric_endConfig, densitized, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.mul_apply, dot3]
  simp only [mul_comm]

end QG.Scalar.Geometry.AuxiliaryPrice

namespace QG.Scalar.Geometry.AuxiliaryPrice

open QG.Canonical QG.Canonical.Lab
open scoped Matrix.Norms.Frobenius

private theorem endChart_bounds (c : Constants) :
    ∃ ε > 0, ∃ K ≥ 0, ∀ z : EndConfig, ‖z‖ < ε →
      (∀ k, DifferentiableAt ℝ (endShift k) z) ∧
      ∀ i j, ContDiffAt ℝ 1 (fun q => endMomentum c q i j) z ∧
        ‖endMomentum c z i j‖ ≤ K ∧ ‖fderiv ℝ (fun q => endMomentum c q i j) z‖ ≤ K := by
  let B (ij : Axis × Axis) := ‖endMomentum c 0 ij.1 ij.2‖ +
    ‖fderiv ℝ (fun q => endMomentum c q ij.1 ij.2) 0‖ + 1
  obtain ⟨K,hK⟩ := Finite.bddAbove_range B
  have hKb (i j : Axis) : B (i,j) ≤ K := hK ⟨(i,j),rfl⟩
  have hK₀ : 0 ≤ K := (show 0 ≤ B (0,0) by dsimp [B]; positivity).trans (hKb 0 0)
  have hS : ∀ᶠ z in 𝓝 (0 : EndConfig), ∀ k, DifferentiableAt ℝ (endShift k) z := by
    refine eventually_all.mpr fun k => ((endShift_smooth k).eventually (by decide)).mono fun z hz => ?_
    exact hz.differentiableAt (by norm_num)
  have hP : ∀ᶠ z in 𝓝 (0 : EndConfig), ∀ i j, ContDiffAt ℝ 1 (fun q => endMomentum c q i j) z ∧
      ‖endMomentum c z i j‖ ≤ K ∧ ‖fderiv ℝ (fun q => endMomentum c q i j) z‖ ≤ K := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hP := endMomentum_smooth c i j
    have hD := (hP.fderiv_right (m := 0) (by norm_num)).continuousAt
    have hV₀ : ‖endMomentum c 0 i j‖ < K := by
      have h := hKb i j
      dsimp [B] at h
      linarith [norm_nonneg (fderiv ℝ (fun q => endMomentum c q i j) 0)]
    have hD₀ : ‖fderiv ℝ (fun q => endMomentum c q i j) 0‖ < K := by
      have h := hKb i j
      dsimp [B] at h
      linarith [norm_nonneg (endMomentum c 0 i j)]
    filter_upwards [hP.eventually (by decide), hP.continuousAt.norm.eventually (gt_mem_nhds hV₀),
      hD.norm.eventually (gt_mem_nhds hD₀)] with z hz hv hd
    exact ⟨hz,hv.le,hd.le⟩
  obtain ⟨ε,hε,hεB⟩ := Metric.mem_nhds_iff.mp (hS.and hP)
  exact ⟨ε,hε,K,hK₀,fun z hz => hεB (by simpa using hz)⟩

open private carrier_timeDeriv_of_d4 from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpacetimeThree

set_option maxHeartbeats 3000000 in
/-- A fixed near-flat chart transfers the weighted first and mixed-time
spacetime jets to the actual canonical slice-metric and momentum readouts.
All rates are measured in physical time on the full closed interval. -/
theorem exists_carrierEndRates_of_jets (c : Constants) :
    ∃ ε > 0, ∀ {Z : Development} {a b C : ℝ}, 0 ≤ C →
      (∀ t ∈ Icc a b, ∀ x, ‖fun j => carrierField Z j (t,x)‖ < ε) →
      (∀ t ∈ Icc a b, ∀ x, ContDiffAt ℝ 2 Z.1 (t,x)) →
      (∀ t ∈ Icc a b, ∀ x, ContDiffAt ℝ 2 Z.2 (t,x)) →
      (∀ t ∈ Icc a b, ∀ j k x, ‖d4 (carrierField Z j) k (t,x)‖ ≤ C * endRateWeight x ^ 2) →
      (∀ t ∈ Icc a b, ∀ j k x,
        ‖d4 (d4 (carrierField Z j) k) 0 (t,x)‖ ≤ C * endRateWeight x ^ 3) →
      ∃ A ≥ 0, CarrierEndRates c Z (Icc a b) A := by
  obtain ⟨ε,hε,K,hK,hChart⟩ := endChart_bounds c
  refine ⟨ε,hε,?_⟩
  intro Z a b C hC hNear hM hS h1 h2
  obtain ⟨F,hF⟩ := Finite.bddAbove_range (fun ij : Axis × Axis => ‖flat4 ij.1.succ ij.2.succ‖)
  have hFlat (i j : Axis) : ‖flat4 i.succ j.succ‖ ≤ F := hF ⟨(i,j),rfl⟩
  have hF₀ : 0 ≤ F := (norm_nonneg _).trans (hFlat 0 0)
  let A := F + ε + C + K * C + K * C ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAC : C ≤ A := by dsimp [A]; nlinarith only [hF₀,hε,mul_nonneg hK hC,mul_nonneg hK (sq_nonneg C)]
  have hAP : K * C ≤ A := by dsimp [A]; nlinarith only [hF₀,hε,hC,mul_nonneg hK (sq_nonneg C)]
  have hAP' : K * C ^ 2 + K * C ≤ A := by dsimp [A]; linarith
  have hConfig {t : ℝ} (ht : t ∈ Icc a b) (x : Space3) : ContDiffAt ℝ 2 (endConfig Z) (t,x) :=
    contDiffAt_pi.mpr (endConfig_entry_smooth (hM t ht x) (hS t ht x))
  have hJet {t : ℝ} (ht : t ∈ Icc a b) (x : Space3) : ContDiffAt ℝ 1 (endJet Z) (t,x) :=
    contDiffAt_pi.mpr fun k => ADM.d4_smooth_at (endConfig_entry_smooth (hM t ht x) (hS t ht x) k.2) k.1
  have hRead (t : ℝ) (ht : t ∈ Icc a b) (x : Space3) (i j : Axis) :
      (fun p => endMomentum c (endConfig Z p) i j (endJet Z p)) =ᶠ[𝓝 (t,x)]
        fun p => densitized c Z.1 p i j := by
    have hClose : ∀ᶠ p in 𝓝 (t,x), ‖endConfig Z p‖ < ε :=
      (hConfig ht x).continuousAt.norm.eventually (gt_mem_nhds (hNear t ht x))
    filter_upwards [hClose,(hM t ht x).eventually (by decide),(hS t ht x).eventually (by decide)]
      with p hp hm hs
    exact endMomentum_eq c hm hs (hChart _ hp).1 i j
  have hShifted (t : ℝ) (ht : t ∈ Icc a b) (x : Space3) (i j : Axis) :
      ContDiffAt ℝ 1 (fun p => endMomentum c (endConfig Z p) i j) (t,x) :=
    ((hChart _ (hNear t ht x)).2 i j).1.comp (t,x) ((hConfig ht x).of_le (by norm_num))
  have hJ₁ (t : ℝ) (ht : t ∈ Icc a b) (x : Space3) :
      ‖endJet Z (t,x)‖ ≤ C * endRateWeight x ^ 2 :=
    (pi_norm_le_iff_of_nonempty _).mpr fun k => h1 t ht k.2 k.1 x
  have hConfigTime (t : ℝ) (ht : t ∈ Icc a b) (x : Space3) :
      HasDerivAt (fun s => endConfig Z (s,x)) (endJetColumn 0 (endJet Z (t,x))) t :=
    hasDerivAt_pi.mpr fun j => carrier_timeDeriv_of_d4
      ((endConfig_entry_smooth (hM t ht x) (hS t ht x) j).differentiableAt (by norm_num))
  let J₂ (p : QG.ScalarModel.Four) : EndJet := fun k => d4 (d4 (carrierField Z k.2) k.1) 0 p
  have hJetTime (t : ℝ) (ht : t ∈ Icc a b) (x : Space3) :
      HasDerivAt (fun s => endJet Z (s,x)) (J₂ (t,x)) t :=
    hasDerivAt_pi.mpr fun k => carrier_timeDeriv_of_d4
      ((ADM.d4_smooth_at (endConfig_entry_smooth (hM t ht x) (hS t ht x) k.2) k.1).differentiableAt one_ne_zero)
  refine ⟨A,hA,?_⟩
  constructor
  · intro t ht i j
    exact contDiff_iff_contDiffAt.mpr fun x =>
      (ADM.contDiffAt_metric_iff.mp (hM t ht x) i.succ j.succ).comp x (contDiffAt_const.prodMk contDiffAt_id)
  · intro t ht i j
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact ((hShifted t ht x i j).clm_apply (hJet ht x) |>.congr_of_eventuallyEq
      (hRead t ht x i j).symm).comp x (contDiffAt_const.prodMk contDiffAt_id)
  · intro t ht i j x
    have h := norm_le_pi_norm (endConfig Z (t,x)) (.inl (i.succ,j.succ))
    change ‖Z.1 (t,x) i.succ j.succ - flat4 i.succ j.succ‖ ≤ _ at h
    change ‖Z.1 (t,x) i.succ j.succ‖ ≤ A
    calc
      _ ≤ ‖Z.1 (t,x) i.succ j.succ - flat4 i.succ j.succ‖ + ‖flat4 i.succ j.succ‖ := norm_le_norm_sub_add _ _
      _ ≤ ε + F := add_le_add (h.trans (hNear t ht x).le) (hFlat i j)
      _ ≤ A := by dsimp [A]; nlinarith only [hC,mul_nonneg hK hC,mul_nonneg hK (sq_nonneg C)]
  · intro t ht i j x
    rw [show sliceMomentum c Z t x i j = endMomentum c (endConfig Z (t,x)) i j (endJet Z (t,x)) from
      endMomentum_eq c (hM t ht x) (hS t ht x) (hChart _ (hNear t ht x)).1 i j |>.symm]
    calc
      _ ≤ _ := (endMomentum c (endConfig Z (t,x)) i j).le_opNorm _
      _ ≤ K * (C * endRateWeight x ^ 2) :=
        mul_le_mul ((hChart _ (hNear t ht x)).2 i j).2.1 (hJ₁ t ht x) (norm_nonneg _) hK
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hAP (by positivity)
  · intro t ht i j x
    have hd := carrier_timeDeriv_of_d4 ((ADM.contDiffAt_metric_iff.mp (hM t ht x) i.succ j.succ).differentiableAt (by norm_num))
    refine ⟨_, hd, ?_⟩
    have h := h1 t ht (.inl (i.succ,j.succ)) 0 x
    simp only [carrierField, Sum.elim_inl, d4, fderiv_sub_const] at h
    exact h.trans (mul_le_mul_of_nonneg_right hAC (pow_nonneg (endRateWeight_nonneg x) _))
  · intro t ht i j k x
    let f : QG.ScalarModel.Four → ℝ := fun p => Z.1 p i.succ j.succ
    have hF (y : Space3) : ContDiffAt ℝ 2 f (t,y) := ADM.contDiffAt_metric_iff.mp (hM t ht y) i.succ j.succ
    have hD : HasDerivAt (fun s => d4 f k.succ (s,x)) (d4 (d4 f k.succ) 0 (t,x)) t :=
      carrier_timeDeriv_of_d4 ((ADM.d4_smooth_at (hF x) k.succ).differentiableAt one_ne_zero)
    have hSame : (fun s => partialD (fun y => sliceMetric Z s y i j) k x) =ᶠ[𝓝 t]
        fun s => d4 f k.succ (s,x) := by
      have hmem : ∀ᶠ p in 𝓝 (t,x), ContDiffAt ℝ 2 f p := (hF x).eventually (by decide)
      have hLine : ContinuousAt (fun s : ℝ => (s,x)) t := continuousAt_id.prodMk continuousAt_const
      filter_upwards [hLine.tendsto.eventually hmem] with s hs
      exact (ADM.d4_space (hs.differentiableAt (by norm_num)) k).symm
    refine ⟨_,hD.congr_of_eventuallyEq hSame,?_⟩
    have hflat : d4 (carrierField Z (.inl (i.succ,j.succ))) k.succ = d4 f k.succ := by
      funext p
      change d4 (fun q => f q - flat4 i.succ j.succ) k.succ p = _
      simp only [d4, fderiv_sub_const]
    have h := h2 t ht (.inl (i.succ,j.succ)) k.succ x
    rw [hflat] at h
    exact h.trans (mul_le_mul_of_nonneg_right hAC (pow_nonneg (endRateWeight_nonneg x) _))
  · intro t ht i j x
    let L := fun q => endMomentum c q i j
    let z := endConfig Z (t,x)
    let u := endJet Z (t,x)
    let v := endJetColumn 0 u
    let e := J₂ (t,x)
    let D := fderiv ℝ L z
    let w := endRateWeight x
    have hz : ‖z‖ < ε := hNear t ht x
    obtain ⟨hL,hB,hD⟩ := (hChart _ hz).2 i j
    have htL : HasDerivAt (fun s => L (endConfig Z (s,x))) (D v) t := by
      have hd : HasFDerivAt L D (endConfig Z (t,x)) := (hL.differentiableAt one_ne_zero).hasFDerivAt
      exact hd.comp_hasDerivAt t (hConfigTime t ht x)
    have hLine : ContinuousAt (fun s : ℝ => (s,x)) t := continuousAt_id.prodMk continuousAt_const
    have hEq : (fun s => sliceMomentum c Z s x i j) =ᶠ[𝓝 t]
        fun s => L (endConfig Z (s,x)) (endJet Z (s,x)) :=
      hLine.tendsto.eventually (hRead t ht x i j).symm
    refine ⟨_,(htL.clm_apply (hJetTime t ht x)).congr_of_eventuallyEq hEq,?_⟩
    have hu : ‖u‖ ≤ C * w ^ 2 := hJ₁ t ht x
    have hv : ‖v‖ ≤ C * w ^ 2 := (pi_norm_le_iff_of_nonempty _).mpr fun k => h1 t ht k 0 x
    have he : ‖e‖ ≤ C * w ^ 3 := (pi_norm_le_iff_of_nonempty _).mpr fun k => h2 t ht k.2 k.1 x
    have hw := endRateWeight_nonneg x
    have h4 : w ^ 4 ≤ w ^ 3 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) (endRateWeight_le_one x)
    calc
      _ ≤ ‖D v u‖ + ‖L z e‖ := norm_add_le _ _
      _ ≤ (K * (C * w ^ 2)) * (C * w ^ 2) + K * (C * w ^ 3) :=
        add_le_add (((D v).le_opNorm u).trans (mul_le_mul
          ((D.le_opNorm v).trans (mul_le_mul hD hv (norm_nonneg _) hK)) hu (norm_nonneg _) (by positivity)))
          (((L z).le_opNorm e).trans (mul_le_mul hB he (norm_nonneg _) hK))
      _ = K * C ^ 2 * w ^ 4 + K * C * w ^ 3 := by ring
      _ ≤ K * C ^ 2 * w ^ 3 + K * C * w ^ 3 :=
        add_le_add (mul_le_mul_of_nonneg_left h4 (by positivity)) le_rfl
      _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hAP' (by positivity)

end QG.Scalar.Geometry.AuxiliaryPrice

namespace QG.Canonical.Lab

private theorem CarrierEndRates.restrict {c : Constants} {Z : Development} {I J : Set ℝ} {C : ℝ}
    (h : CarrierEndRates c Z I C) (hJI : J ⊆ I) : CarrierEndRates c Z J C :=
  ⟨fun t ht => h.metric_regular t (hJI ht), fun t ht => h.momentum_regular t (hJI ht),
    fun t ht => h.metric_bound t (hJI ht), fun t ht => h.momentum_bound t (hJI ht),
    fun t ht => h.metric_rate t (hJI ht), fun t ht => h.metric_gradient_rate t (hJI ht),
    fun t ht => h.momentum_rate t (hJI ht)⟩

end QG.Canonical.Lab

namespace QG.Scalar.Geometry.AuxiliaryPrice

open QG.Canonical QG.Canonical.Lab
open scoped Matrix.Norms.Frobenius

set_option maxHeartbeats 3000000 in
/-- An end charge on the entrance slice propagates to every date of a
bounded signed interval for the harmonic Einstein–scalar carrier. The
exterior spatial and mixed rate estimates are uniform on the interval.
The existing canonical end-charge limit is the entrance input. -/
theorem exists_carrierEndCharge_of_wave (c : Constants) :
    ∃ ε > 0, ∀ {Z : Development} {a b t₀ C : ℝ} {p : QG.ScalarModel.Four},
      t₀ ∈ Icc a b → 0 ≤ C →
      (∀ t ∈ Icc a b, ∀ x, ‖fun j => carrierField Z j (t,x)‖ < ε) →
      (∀ t ∈ Icc a b, ∀ x, ContDiffAt ℝ 2 Z.1 (t,x)) →
      (∀ t ∈ Icc a b, ∀ x, ContDiffAt ℝ 2 Z.2 (t,x)) →
      (∀ t ∈ Icc a b, ∀ x, Gauge.ReducedEinsteinScalar c Z.1 Z.2 (t,x)) →
      (∀ t ∈ Icc a b, ∀ j k x, ‖d4 (carrierField Z j) k (t,x)‖ ≤ C * endRateWeight x) →
      (∀ t ∈ Icc a b, ∀ j (i : Axis) x,
        ‖d4 (carrierField Z j) i.succ (t,x)‖ ≤ C * endRateWeight x ^ 2) →
      (∀ t ∈ Icc a b, ∀ j (i : Axis) k x,
        ‖d4 (d4 (carrierField Z j) k) i.succ (t,x)‖ ≤ C * endRateWeight x ^ 3) →
      (∀ j x, ‖d4 (carrierField Z j) 0 (t₀,x)‖ ≤ C * endRateWeight x ^ 2) →
      EndCharge c Z t₀ p → ∀ t ∈ Icc a b, EndCharge c Z t p := by
  obtain ⟨ε₁,hε₁,K,hK,hCoeff⟩ := exists_carrierExterior_coefficients c
  obtain ⟨ε₂,hε₂,hRates⟩ := exists_carrierEndRates_of_jets c
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro Z a b t₀ C p ht₀ hC hNear hM hS hEq h1 hSpatial hMixed hEntrance hCharge
  obtain ⟨C₁,C₂,hC₁,hC₂,hTime⟩ := carrierExterior_temporal_rates_of_wave ht₀ hK hC hCoeff
    (fun t ht x => (hNear t ht x).trans_le (min_le_left _ _)) hM hS hEq h1 hSpatial hMixed hEntrance
  let B := max C (max C₁ C₂)
  have hB : 0 ≤ B := hC.trans (le_max_left _ _)
  have hBC₁ : C₁ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBC₂ : C₂ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hJet₁ (t : ℝ) (ht : t ∈ Icc a b) (j : ReducedComponent) (k : Index) (x : Space3) :
      ‖d4 (carrierField Z j) k (t,x)‖ ≤ B * endRateWeight x ^ 2 := by
    refine Fin.cases ?_ (fun i => ?_) k
    · exact (hTime t ht j x).1.trans (mul_le_mul_of_nonneg_right hBC₁ (by positivity))
    · exact (hSpatial t ht j i x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hJet₂ (t : ℝ) (ht : t ∈ Icc a b) (j : ReducedComponent) (k : Index) (x : Space3) :
      ‖d4 (d4 (carrierField Z j) k) 0 (t,x)‖ ≤ B * endRateWeight x ^ 3 := by
    have hw := endRateWeight_nonneg x
    refine Fin.cases ?_ (fun i => ?_) k
    · exact (hTime t ht j x).2.trans (mul_le_mul_of_nonneg_right hBC₂ (by positivity))
    · rw [ADM.d4_comm_at (endConfig_entry_smooth (hM t ht x) (hS t ht x) j)]
      exact (hMixed t ht j i 0 x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨A,hA,hRates'⟩ := hRates hB (fun t ht x => (hNear t ht x).trans_le (min_le_right _ _))
    hM hS hJet₁ hJet₂
  intro t ht
  rcases le_total t₀ t with h | h
  · exact (endCharge_iff_of_carrierEndRates h hA (hRates'.restrict
      (fun _ hs => ⟨ht₀.1.trans hs.1,hs.2.trans ht.2⟩))).mp hCharge
  · exact (endCharge_iff_of_carrierEndRates h hA (hRates'.restrict
      (fun _ hs => ⟨ht.1.trans hs.1,hs.2.trans ht₀.2⟩))).mpr hCharge

end QG.Scalar.Geometry.AuxiliaryPrice
