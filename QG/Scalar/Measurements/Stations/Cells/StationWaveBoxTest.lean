import QG.Scalar.Fields.Flight.Optics.FlightWaveBase
import QG.Scalar.Fields.Flight.Optics.FlightRetardedEnergy
import QG.Scalar.Measurements.Stations.Waves.StationWaveRetarded
import QG.Scalar.Measurements.Stations.Waves.StationWaveAdvancedFlux
import QG.Scalar.Measurements.Stations.Waves.StationWaveWard

/-! Box-supported wave tests with derivative energy before the affine change. -/

noncomputable section

open MeasureTheory QG.Scalar.Fields
open Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

theorem stationWaveBoxTest {R : ℝ} (hR : 1 ≤ R) :
    ∃ M ≥ (0:ℝ), ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b C : ℝ} {z : Label} {D : Canonical.Null.Diamond e b z} {H : Harmonics}
    (V : Canonical.Null.Inverse H D true C)
    {l d : ℝ}, 0 < l → 0 < d → l+d ≤ b →
    ∀ {X : ℝ → ℝ} {u v : ℝ × ℝ → ℝ} {W : Label → ModeIndex → ℝ × ℝ → ℝ},
    StationWaveCone 0 b D.B X u v → StationWaveControl b 0 R 0 u v →
    StationWaveWard b 0 u v W → StationWaveReading V (stationWaveFace b X W) →
    ∀ {m : ModeIndex}, m.type = .odd → ∀ {f : ℝ × ℝ → ℝ},
    ContDiff ℝ ∞ f → tsupport f ⊆ Ioo (0:ℝ) l ×ˢ Ioo (0:ℝ) d → (∀ p, |f p| ≤ 1) →
    ∃ k, StationWaveEdge b k ∧ (∫ r in (0:ℝ)..b, (deriv k r)^2) ≤ M*b^2 ∧
      ∀ w : Label, (∫ t in (0:ℝ)..l, ∫ r in (0:ℝ)..d, W w m (t,r) * f (t,r)) =
        2 * (pairAmp (amplitude c.hbar w) (V.f (stationWaveSingle m D.B (k ∘ X)))).im := by
  obtain ⟨M, hM, energy⟩ := flight_retarded_energy hR
  refine ⟨M, hM.le, ?_⟩
  intro c x e b C z D H V l d hl hd hld X u v W hCone hControl hWard hRead m hm f hf hs hBound
  have hlb : l < b := (lt_add_of_pos_right l hd).trans_le hld
  have hdb : d < b := (lt_add_of_pos_left d hl).trans_le hld
  have hb : 0 < b := hl.trans hlb
  have hCompact : HasCompactSupport f := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_tsupport f) (hs.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  have hBelow (p : ℝ × ℝ) (hp : p ∈ tsupport f) : p.1 + p.2 < b :=
    (add_lt_add (hs hp).1.2 (hs hp).2.2).trans_le hld
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
  obtain ⟨Ω, ho, hΩ, hu, hv⟩ := hCone.patch
  obtain ⟨Y, hY⟩ := stationWaveAdvancedField hb ho hΩ hu hv m f hf₂ hCompact
    (fun p hp => image_eq_zero_of_notMem_tsupport fun h => hp.not_gt (hs h).2.1)
    (fun p hp => image_eq_zero_of_notMem_tsupport fun h => hp.not_gt (hBelow p h))
  obtain ⟨P, hP, hAxis, hInitial⟩ := stationWaveRetarded hb ho hΩ hu hv m f hf₂ hCompact
    (fun p hp => ⟨(hs hp).1.1, (hs hp).2.1, hBelow p hp⟩)
  let k := fun r => P (b-r,r)
  have hBase := flight_wave_base hY hP hAxis hInitial
  obtain ⟨hk, hLeft, hRight, hEnergy⟩ := energy hb hControl m P f hP hAxis
    (by simpa only [sub_zero] using hInitial) hf₁
  have hCost : (∫ t in (0:ℝ)..b, ∫ r in (0:ℝ)..b, (f (t,r))^2) ≤ b^2 := by
    have hPower : Continuous (fun p : ℝ × ℝ => (f p)^2) := hf.continuous.pow 2
    have hContinuous : Continuous (fun t => ∫ r in (0:ℝ)..b, (f (t,r))^2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun t r => (f (t,r))^2) hPower 0 b
    calc
      _ ≤ ∫ _ in (0:ℝ)..b, b := by
        refine intervalIntegral.integral_mono_on hb.le (hContinuous.intervalIntegrable _ _)
          intervalIntegrable_const (fun t _ => ?_)
        have hSlice : Continuous (fun r => (f (t,r))^2) :=
          (hf.continuous.comp (continuous_const.prodMk continuous_id)).pow 2
        calc
          _ ≤ ∫ _ in (0:ℝ)..b, (1:ℝ) := by
            refine intervalIntegral.integral_mono_on hb.le (hSlice.intervalIntegrable _ _)
              intervalIntegrable_const (fun r _ => ?_)
            obtain ⟨hLower, hUpper⟩ := abs_le.mp (hBound (t,r))
            simpa only [one_pow] using sq_le_sq' hLower hUpper
          _ = b := by simp [intervalIntegral.integral_const, smul_eq_mul]
      _ = b^2 := by simp [intervalIntegral.integral_const, smul_eq_mul, pow_two]
  have hMaps : MapsTo X (Icc 0 D.B) (Icc 0 b) := by simpa only [sub_zero] using hCone.maps
  have hAffine : StationWaveEdge D.B (k ∘ X) := by
    refine ⟨fun s hs' => (hk _ (hMaps hs')).comp s (hCone.smooth s hs'), ?_, ?_⟩
    · rw [Function.comp_apply, hCone.tip]
      exact hLeft
    · rw [Function.comp_apply, hCone.rim, sub_zero]
      exact hRight
  refine ⟨k, ⟨hk, hLeft, hRight⟩, hEnergy.trans (mul_le_mul_of_nonneg_left hCost hM.le), ?_⟩
  intro w
  have hW := hWard w m hm
  have hEq (p : ℝ × ℝ) (ht : 0 ≤ p.1) (htx : p.1 + p.2 ≤ b) (hr : 0 < p.2) :
      ContDiffAt ℝ 2 (W w m) p ∧ stationWaveResidual (stationWavePotential id u v m) (W w m) p = 0 :=
    ⟨by simpa using hW.regular p ht htx hr,
      by simpa only [stationWaveTime_zero] using hW.equation p ht htx hr 0 le_rfl⟩
  have hBoundary (t : ℝ) (ht : t ∈ Icc 0 b) :
      ContDiffAt ℝ 1 (W w m) (t,0) ∧ W w m (t,0) = 0 := by
    simpa only [stationWaveTime_zero] using hW.axis t ht 0 le_rfl
  have hFluxSupport (p : ℝ × ℝ) (hp : p ∈ tsupport f ∪ tsupport (0 : ℝ × ℝ → ℝ)) :
      0 < p.1 ∧ p.1 < l ∧ 0 < p.2 ∧ p.1 + p.2 < b := by
    have hp' : p ∈ tsupport f := by simpa using hp
    exact ⟨(hs hp').1.1, (hs hp').1.2, (hs hp').2.1, hBelow p hp'⟩
  have hFlux := stationWaveMixedFlux (g := (0 : ℝ × ℝ → ℝ)) hl hlb hY hEq hBoundary hf₁
    contDiff_const hFluxSupport
  have hCut (t : ℝ) : (∫ r in (0:ℝ)..d, W w m (t,r) * f (t,r)) =
      ∫ r in (0:ℝ)..b, W w m (t,r) * f (t,r) := by
    rw [intervalIntegral.integral_of_le hd.le, intervalIntegral.integral_of_le hb.le]
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (Ioc_subset_Ioc_right hdb.le)
    intro r hr
    have hOff : (t,r) ∉ tsupport f := fun h => hr.2 (Ioo_subset_Ioc_self (hs h).2)
    rw [image_eq_zero_of_notMem_tsupport hOff, mul_zero]
  calc
    _ = -stationWaveAdvancedForm 0 b Y (W w m) := by
      rw [hFlux, ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t _
      simpa only [Pi.zero_apply, mul_zero, zero_sub, intervalIntegral.integral_neg, neg_neg,
        sub_zero] using hCut t
    _ = _ := (hBase.mixed hCone hb hW (G := stationWaveFace b X W w m) (fun _ _ => rfl)).trans
      (hRead.edge w hm (hCone.trace hW) hAffine).symm

end QG.Scalar.Measurements.Stations
