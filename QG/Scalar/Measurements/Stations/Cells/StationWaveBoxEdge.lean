import QG.Scalar.Measurements.Stations.Variation.StationLiftAffine
import QG.Scalar.Measurements.Stations.Variation.StationLiftFinite
import QG.Scalar.Measurements.Stations.Waves.StationWaveBase

/-! A unit spacetime test gives a uniform bound on the derivative
energy before the affine change of variable. Only a bound for the
whole family of unit tests is needed here. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem stationWaveBoxHeight {b E : ℝ} (hb : 0 < b) {k : ℝ → ℝ}
    (hk : StationWaveEdge b k) (he : (∫ x in (0:ℝ)..b, (deriv k x)^2) ≤ E) :
    (∫ x in (0:ℝ)..b, (deriv k x)^2 + 1^2 * (k x)^2) ≤ E + b*(E+b)^2 := by
  have hc : ContinuousOn (deriv k) (Icc (0:ℝ) b) := fun x hx =>
    ((hk.regular x hx).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hs : ContinuousOn k (Icc (0:ℝ) b) := fun x hx =>
    (hk.regular x hx).continuousAt.continuousWithinAt
  have hI : IntervalIntegrable (fun s => (deriv k s)^2) volume 0 b :=
    (hc.pow 2).intervalIntegrable_of_Icc hb.le
  have hJ : IntervalIntegrable (fun s => (k s)^2) volume 0 b :=
    (hs.pow 2).intervalIntegrable_of_Icc hb.le
  have hHeight (x : ℝ) (hx : x ∈ Icc 0 b) : |k x| ≤ E + b := by
    have hSub : Icc (0:ℝ) x ⊆ Icc 0 b := Icc_subset_Icc_right hx.2
    have hX := hc.mono hSub
    have hD : (∫ s in (0:ℝ)..x, deriv k s) = k x := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := k) ?_
        (hX.intervalIntegrable_of_Icc (μ := volume) hx.1)).trans (by rw [hk.left,sub_zero])
      rw [uIcc_of_le hx.1]
      exact fun s hs => (hk.regular s (hSub hs)).differentiableAt_one.hasDerivAt
    rw [← hD,← Real.norm_eq_abs]
    have hSq : IntervalIntegrable (fun s => (deriv k s)^2) volume 0 x :=
      (hX.pow 2).intervalIntegrable_of_Icc hx.1
    have hsq : (∫ s in (0:ℝ)..x, (deriv k s)^2) ≤ E := by
      exact (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (.of_forall fun _ => sq_nonneg _) hI).trans he
    refine (intervalIntegral.norm_integral_le_of_norm_le hx.1 (.of_forall ?_)
      (hSq.add (intervalIntegrable_const (c := (1:ℝ))))).trans ?_
    · intro s _
      rw [Real.norm_eq_abs]
      nlinarith only [sq_nonneg (|deriv k s|-1),sq_abs (deriv k s),sq_nonneg (deriv k s)]
    · rw [intervalIntegral.integral_add hSq intervalIntegrable_const,
        intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
      exact add_le_add hsq hx.2
  simp only [one_pow,one_mul]
  rw [intervalIntegral.integral_add hI hJ]
  refine add_le_add he ?_
  have hBound (x : ℝ) (hx : x ∈ Icc 0 b) : (k x)^2 ≤ (E+b)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hHeight x hx) _
  refine (intervalIntegral.integral_mono_on hb.le hJ
    (intervalIntegrable_const (c := (E+b)^2)) hBound).trans_eq ?_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

/-- The affine estimate depends only on the common inverse price,
Jacobian, cone height and pre-affine derivative bound. -/
theorem stationWaveBoxEdge {b C E K : ℝ} (hb : 0 < b) (hE : 0 ≤ E) (hK : 0 < K) :
    ∃ M ≥ (0:ℝ), ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {D : Canonical.Null.Diamond e b z} {H : Harmonics}
    (V : Canonical.Null.Inverse H D true C)
    {X : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}, StationWaveCone 0 b D.B X u v →
    (∀ s ∈ Ioo 0 D.B, K⁻¹ ≤ deriv X s ∧ deriv X s ≤ K) →
    ∀ {k : ℝ → ℝ}, StationWaveEdge b k → (∫ x in (0:ℝ)..b, (deriv k x)^2) ≤ E →
    ∀ m : ModeIndex, ∀ w : Label,
      2 * (pairAmp (amplitude c.hbar w) (V.f (stationWaveSingle m D.B (k ∘ X)))).im ≤
        M * normAmp (amplitude c.hbar w) := by
  let P := E + b*(E+b)^2
  let A := K*(1*(P/1^2)+1⁻¹*P)
  have hA : 0 ≤ A := by unfold A P; positivity
  refine ⟨2 * |C| * Real.sqrt A,by positivity,?_⟩
  intro c x e z D H V X u v cone jac k hk cost m w
  obtain ⟨hX,hHalf⟩ := StationWaveEdge.affine_half hb cone.length hK zero_lt_one zero_lt_one
    cone.coord cone.smooth cone.tip (cone.rim.trans (sub_zero _)) jac hk
    (stationWaveBoxHeight hb hk cost)
  have hB := stationLift_finite V {m} (fun _ => k ∘ X) (fun _ _ => hX)
    (fun _ => A) (fun _ _ => hA) (fun _ _ => hHalf) w
  rw [Finset.sum_singleton,Finset.sum_singleton] at hB
  rw [abs_of_nonneg (zero_le_one.trans V.strict.1)]
  exact (le_abs_self _).trans hB

end QG.Scalar.Measurements.Stations
