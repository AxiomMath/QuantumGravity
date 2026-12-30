import QG.Scalar.Measurements.Stations.Variation.StationChangeMixed
import QG.Scalar.Measurements.Stations.Variation.StationChangeSplit

/-! Splitting the initial odd momentum product into tensor and coefficient changes. -/

noncomputable section

open MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

open private QG.Scalar.Laboratory.oddEnergy_weight_smooth from QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy

set_option autoImplicit false

def stationMomentumValue (H : Harmonics) (m : ModeIndex) (K : ℝ → ℝ) (P : Metric3) (r : ℝ) : ℝ :=
  r^2 * K r * Real.sqrt (angular m/(angular m-2)) * stationChangeMixed H m P r

private theorem stationChangeMixed_sub (H : Harmonics) (m : ModeIndex) (hm : m.type = .odd)
    (P G : Metric3) (hP : ∀ i j, Continuous (fun x => P x i j))
    (hG : ∀ i j, Continuous (fun x => G x i j)) (r : ℝ) :
    stationChangeMixed H m (P-G) r = stationChangeMixed H m P r - stationChangeMixed H m G r := by
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let F (T : Metric3) (n : Angle) :=
    ∑ j : Axis, (∑ i : Axis, T (r • n.val) i j * n.val i) * oddCurl (H.atMode m) n.val j
  have hSite : Continuous (fun n : Angle => r • n.val) :=
    (continuous_const : Continuous (fun _ : Angle => r)).smul continuous_subtype_val
  have hCurl (j : Axis) : Continuous (fun n : Angle => oddCurl (H.atMode m) n.val j) :=
    continuous_iff_continuousAt.mpr fun n =>
      (QG.Scalar.Laboratory.oddEnergy_weight_smooth H hm n j).continuousAt.comp
        continuous_subtype_val.continuousAt
  have hInt (T : Metric3) (hT : ∀ i j, Continuous (fun x => T x i j)) : Integrable (F T) solid := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact continuous_finsetSum Finset.univ fun j _ =>
      (continuous_finsetSum Finset.univ fun i _ => ((hT i j).comp hSite).mul
        ((PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i).comp continuous_subtype_val)).mul (hCurl j)
  have hSub : F (P-G) = fun n => F P n - F G n := by
    funext n
    simp only [F, Pi.sub_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  change (∫ n, F (P-G) n ∂solid) / angular m =
    (∫ n, F P n ∂solid) / angular m - (∫ n, F G n ∂solid) / angular m
  rw [hSub, integral_sub (hInt P hP) (hInt G hG), sub_div]

theorem stationMomentum_split {b C : ℝ} (hb : 0 < b)
    (H : Harmonics) (S : Finset ModeIndex) (hS : ∀ m ∈ S, m.type = .odd)
    (K L : ℝ → ℝ) (hK : ContinuousOn K (Icc 0 b)) (hL : ContinuousOn L (Icc 0 b))
    (P G : Metric3) (hP : ∀ i j, Continuous (fun x => P x i j))
    (hG : ∀ i j, Continuous (fun x => G x i j))
    {J : ModeIndex → QuotientPoint → ℝ} (hJ : StationVarySlice b J)
    (W V : ModeIndex → ℝ → ℝ)
    (hW : ∀ m ∈ S, ∀ r ∈ Ioo 0 b, W m r = C * stationMomentumValue H m K P r)
    (hV : ∀ m ∈ S, ∀ r ∈ Ioo 0 b, V m r = C * stationMomentumValue H m L G r) :
    (∑ m ∈ S, ∫ r in (0:ℝ)..b, (W m r - V m r) * stationWaveTime (J m) 1 (0,r)) =
      C * ((∑ m ∈ S, ∫ r in (0:ℝ)..b, stationMomentumValue H m K (P-G) r *
        stationWaveTime (J m) 1 (0,r)) +
        ∑ m ∈ S, ∫ r in (0:ℝ)..b, stationMomentumValue H m (K-L) G r *
          stationWaveTime (J m) 1 (0,r)) := by
  let A (m : ModeIndex) (r : ℝ) :=
    stationMomentumValue H m K (P-G) r * stationWaveTime (J m) 1 (0,r)
  let B (m : ModeIndex) (r : ℝ) :=
    stationMomentumValue H m (K-L) G r * stationWaveTime (J m) 1 (0,r)
  have hMixed {T : Metric3} (hT : ∀ i j, Continuous (fun x => T x i j)) (m : ModeIndex)
      (hm : m ∈ S) : Continuous (stationChangeMixed H m T) :=
    (stationChange_mixed H S hS T hT).1 m hm
  have hTime (m : ModeIndex) : ContinuousOn (fun r => stationWaveTime (J m) 1 (0,r)) (Icc 0 b) := by
    intro r hr
    exact (((hJ m 1 le_rfl).1 r hr).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hIntegrable {D : ℝ → ℝ} {T : Metric3}
      (hD : ContinuousOn D (Icc 0 b)) (hT : ∀ i j, Continuous (fun x => T x i j))
      (m : ModeIndex) (hm : m ∈ S) :
      IntervalIntegrable (fun r => stationMomentumValue H m D T r *
        stationWaveTime (J m) 1 (0,r)) volume 0 b := by
    have hValue : ContinuousOn (stationMomentumValue H m D T) (Icc 0 b) :=
      ((((continuous_id.pow 2).continuousOn.mul hD).mul continuousOn_const).mul
        (hMixed hT m hm).continuousOn)
    exact (hValue.mul (hTime m)).intervalIntegrable_of_Icc hb.le
  have hEntry (m : ModeIndex) (hm : m ∈ S) :
      (∫ r in (0:ℝ)..b, (W m r - V m r) * stationWaveTime (J m) 1 (0,r)) =
        C * ((∫ r in (0:ℝ)..b, A m r) + ∫ r in (0:ℝ)..b, B m r) := by
    calc
      _ = ∫ r in (0:ℝ)..b, C * (A m r + B m r) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hb.le
        intro r hr
        change (W m r - V m r) * stationWaveTime (J m) 1 (0,r) = C * (A m r + B m r)
        rw [hW m hm r hr, hV m hm r hr]
        simp only [A, B, stationMomentumValue, Pi.sub_apply, stationChangeMixed_sub H m (hS m hm) P G hP hG]
        ring
      _ = _ := by
        have hA : IntervalIntegrable (A m) volume 0 b :=
          hIntegrable hK (fun i j => (hP i j).sub (hG i j)) m hm
        have hB : IntervalIntegrable (B m) volume 0 b := hIntegrable (hK.sub hL) hG m hm
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hA hB]
  change _ = C * ((∑ m ∈ S, ∫ r in (0:ℝ)..b, A m r) + ∑ m ∈ S, ∫ r in (0:ℝ)..b, B m r)
  calc
    _ = ∑ m ∈ S, C * ((∫ r in (0:ℝ)..b, A m r) + ∫ r in (0:ℝ)..b, B m r) :=
      Finset.sum_congr rfl hEntry
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]

end QG.Scalar.Measurements.Stations
