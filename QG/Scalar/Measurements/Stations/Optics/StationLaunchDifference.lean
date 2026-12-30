import QG.Scalar.Measurements.Stations.AngularModes.StationAngularColumn
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Harmonics
import QG.Boson.Products
import QG.Boson.Labels
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The optical reads minus the closed flux give the series for the launch difference. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem launchDifference_rectangle_sum {ι : Type} [Fintype ι] {b l : ℝ}
    (hl : 0 ≤ l) (hb : 0 ≤ b) (F : ι → ℝ × ℝ → ℝ)
    (hF : ∀ i, Continuous (F i)) :
    (∫ s in (0 : ℝ)..l, ∫ x in (0 : ℝ)..b, ∑ i, F i (s,x)) =
      ∑ i, ∫ s in (0 : ℝ)..l, ∫ x in (0 : ℝ)..b, F i (s,x) := by
  have hRow (s : ℝ) :
      (∫ x in (0 : ℝ)..b, ∑ i, F i (s,x)) = ∑ i, ∫ x in (0 : ℝ)..b, F i (s,x) := by
    apply intervalIntegral.integral_finsetSum
    intro i _
    exact ((hF i).comp (continuous_const.prodMk continuous_id)).continuousOn.intervalIntegrable_of_Icc hb
  simp_rw [hRow]
  apply intervalIntegral.integral_finsetSum
  intro i _
  have hOuter : Continuous (fun s => ∫ x in (0 : ℝ)..b, F i (s,x)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s x => F i (s,x)) (hF i) 0 b
  exact hOuter.continuousOn.intervalIntegrable_of_Icc hl

theorem stationLaunchDifference {ι : Type} [Fintype ι] {c : Constants} {b l : ℝ}
    (hl : 0 < l) (hb : 0 < b) {W : Label → ModeIndex → (ℝ × ℝ) → ℝ}
    (hW : ∀ w m, m.type = .odd → ∀ a : ℝ × ℝ, 0 < a.1 → 0 < a.2 →
      a.1 + a.2 ≤ b → ContinuousAt (W w m) a)
    {Y : ι → Function3} {f g : ι → (ℝ × ℝ) → ℝ} (hg : ∀ i, Continuous (g i))
    (hs : ∀ i, ∀ a ∈ tsupport (g i), 0 < a.1 ∧ a.1 < l ∧ 0 < a.2 ∧ a.1 + a.2 ≤ b)
    {P : Label → ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    {U : ι → ℝ → Lp ℝ 2 (volume : Measure ℝ)} {q p : Amp}
    (hq : Amplitude q) (hp : Amplitude p) (A : Label → ModeIndex → ℝ)
    (hQ : ∀ w : Label,
      HasSum (fun m => ∑ i, ∫ z, f i z * (stationOddColumn Barriers.modes (Y i) m * W w m z))
        (2 * (pairAmp (amplitude c.hbar w) q).im))
    (hP : ∀ w : Label, HasSum (A w) (2 * (pairAmp (amplitude c.hbar w) p).im))
    (hA : ∀ w m, m.type = .odd →
      A w m = ∫ s in (0 : ℝ)..l, ∫ x in (0 : ℝ)..b,
        W w m (s,x) * ∑ i, stationOddColumn Barriers.modes (Y i) m * g i (s,x))
    (hOdd : ∀ w m, m.type ≠ .odd → A w m = 0)
    (hSlice : ∀ i w m, m.type = .odd →
      (∫ s in (0 : ℝ)..l, ⟪P w m s, U i s⟫_ℝ) =
        (∫ a, f i a * W w m a) - ∫ s in (0 : ℝ)..l, ∫ x in (0 : ℝ)..b, W w m (s,x) * g i (s,x)) :
    ∀ w : Label,
      HasSum (fun m => ∑ i, stationOddColumn Barriers.modes (Y i) m *
        (∫ s in (0 : ℝ)..l, ⟪P w m s, U i s⟫_ℝ))
        (2 * (pairAmp (amplitude c.hbar w) (q - p)).im) := by
  classical
  intro w
  have hPair : pairAmp (amplitude c.hbar w) (q - p) =
      pairAmp (amplitude c.hbar w) q - pairAmp (amplitude c.hbar w) p := by
    rw [sub_eq_add_neg, pair_add_right hq (amplitude_neg hp) (amplitude_valid c.quantum w),
      ← neg_one_smul ℂ p, pair_smul_right, neg_one_mul, ← sub_eq_add_neg]
  rw [hPair, Complex.sub_im, mul_sub]
  refine ((hQ w).sub (hP w)).congr_fun fun m => ?_
  by_cases hm : m.type = .odd
  · let C (i : ι) := stationOddColumn Barriers.modes (Y i) m
    let F (i : ι) (a : ℝ × ℝ) := C i * (W w m a * g i a)
    have hF (i : ι) : Continuous (F i) := by
      refine continuous_const.mul (continuous_iff_continuousAt.mpr fun a => ?_)
      by_cases ha : a ∈ tsupport (g i)
      · obtain ⟨hs₀, _, hx₀, hbx⟩ := hs i a ha
        exact (hW w m hm a hs₀ hx₀ hbx).mul (hg i).continuousAt
      · apply (continuousAt_const (y := (0 : ℝ))).congr
        filter_upwards [(isClosed_tsupport (g i)).isOpen_compl.mem_nhds ha] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    have hFlux : A w m = ∑ i, C i *
        (∫ s in (0 : ℝ)..l, ∫ x in (0 : ℝ)..b, W w m (s,x) * g i (s,x)) := by
      rw [hA w m hm]
      calc
        _ = ∫ s in (0 : ℝ)..l, ∫ x in (0 : ℝ)..b, ∑ i, F i (s,x) := by
          apply intervalIntegral.integral_congr
          intro s _
          apply intervalIntegral.integral_congr
          intro x _
          change W w m (s,x) * (∑ i, C i * g i (s,x)) = ∑ i, F i (s,x)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by
            dsimp only [F]
            ring
        _ = ∑ i, ∫ s in (0 : ℝ)..l, ∫ x in (0 : ℝ)..b, F i (s,x) :=
          launchDifference_rectangle_sum hl.le hb.le F hF
        _ = _ := by simp only [F, intervalIntegral.integral_const_mul]
    change (∑ i, C i * (∫ s in (0 : ℝ)..l, ⟪P w m s, U i s⟫_ℝ)) =
      (∑ i, ∫ a, f i a * (C i * W w m a)) - A w m
    rw [hFlux, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hSlice i w m hm, mul_sub]
    congr 1
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a => by ring)
  · simp [stationOddColumn, hm, hOdd w m hm]

end QG.Scalar.Measurements.Stations
