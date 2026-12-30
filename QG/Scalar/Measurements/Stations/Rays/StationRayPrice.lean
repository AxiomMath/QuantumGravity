import QG.Scalar.Measurements.Stations.Rays.StationRaySum
import QG.Scalar.Measurements.Stations.Rays.StationRayL2
import QG.Scalar.Measurements.Stations.Rays.StationCutAnnular
import QG.Scalar.Measurements.Stations.Rays.StationRayEnergyStep
import QG.Scalar.Measurements.Stations.Rays.StationRayLink

/-! The finite angular energy bound for line waves obtained from annular amplitudes. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff Interval Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Area.Cone

open private stationCut_memLp_of_continuousOn from QG.Scalar.Measurements.Stations.Rays.StationCutMode

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000


variable {ι : Type} [Fintype ι] {t d : ℝ}

private theorem rayWindow {a b : ℝ} (hb : a < b) (g : ι → ℝ → ℝ)
    (hc : ∀ i, Continuous (g i)) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ v : ι → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (v i) ∧ HasCompactSupport (v i)) →
      |∑ i, ∫ r, g i r * v i r| ≤ A * Real.sqrt (∑ i, ∫ r, (v i r)^2)) :
    (∑ i, ∫ r in a..b, (g i r)^2) ≤ A^2 := by
  have ht := sub_pos.mpr hb
  let f (i : ι) (x : ℝ) := g i (x+a)
  have he (i : ι) : (∫ x in (0:ℝ)..(b-a), (f i x)^2) = ∫ x in a..b, (g i x)^2 := by
    simpa only [zero_add,sub_add_cancel] using
      intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := b-a) (fun x => (g i x)^2) a
  simp_rw [← he]
  apply stationRayL2 ht f (fun i =>
    stationCut_memLp_of_continuousOn ht ((hc i).comp (continuous_id.add continuous_const)).continuousOn) hA
  intro v hv
  let w (i : ι) (x : ℝ) := v i (x-a)
  have hw (i : ι) : ContDiff ℝ ∞ (w i) ∧ HasCompactSupport (w i) := by
    refine ⟨(hv i).1.comp (contDiff_id.sub contDiff_const),?_⟩
    apply HasCompactSupport.intro (isCompact_Icc (a := a) (b := b))
    intro x hx
    change v i (x-a) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro h₀
    have hm := (hv i).2 h₀
    exact hx ⟨(sub_pos.mp hm.1).le,by linarith only [hm.2]⟩
  have read (i : ι) :
      (∫ r, g i r * w i r) = ∫ r in (0:ℝ)..(b-a), f i r * v i r := by
    rw [← integral_add_right_eq_self (fun r => g i r * w i r) a]
    simp only [w,add_sub_cancel_right]
    symm
    apply intervalIntegral.integral_eq_integral_of_support_subset
    exact (Function.support_mul_subset_right ..).trans
      ((subset_tsupport _).trans ((hv i).2.trans Ioo_subset_Ioc_self))
  have price (i : ι) :
      (∫ r, (w i r)^2) = ∫ r in (0:ℝ)..(b-a), (v i r)^2 := by
    rw [← integral_add_right_eq_self (fun r => (w i r)^2) a]
    simp only [w,add_sub_cancel_right]
    symm
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro r hr
    apply Ioo_subset_Ioc_self
    apply (hv i).2
    apply subset_tsupport
    exact fun hn => hr (by simp [hn])
  simpa only [read,price] using h w hw

theorem stationRayPrice (c : Constants) (I : Band) {J : ι → ModeIndex}
    (hJ : Function.Injective J) {z : Amp} (hz : Annular z)
    (h : ι → ℝ → ℝ) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (read : ∀ i, ∀ g : ℝ → ℝ, GramData g → HasCompactSupport g →
      (∫ x, deriv (h i) x * g x) = (pairAmp z (stationRayMode c I (J i) g)).im)
    (ht : 0 < t) (d : ℝ) :
    (∑ i, ∫ r in (d-t)/2..(d+t)/2, (deriv (h i) r)^2) ≤
      (normAmp (toEnergy c z) * Real.sqrt (2/c.hbar))^2 := by
  have hE : 0 ≤ normAmp (toEnergy c z) := Real.sqrt_nonneg _
  apply rayWindow (by linarith only [ht] : (d-t)/2 < (d+t)/2) (fun i => deriv (h i))
    (fun i => (hh i).continuous_deriv (by simp)) (mul_nonneg hE (Real.sqrt_nonneg _))
  intro v hv
  let u := ∑ i, stationRayMode c I (J i) (v i)
  obtain ⟨hu,_,ha,_,he⟩ := stationRaySum_weights c I hJ hv
  have price : normAmp (toAmp c u) = Real.sqrt (2/c.hbar) * Real.sqrt (∑ i, ∫ x, (v i x)^2) := by
    rw [← Real.sqrt_mul (div_nonneg zero_le_two c.quantum.le),← he]
    exact (Real.sqrt_sq (show 0 ≤ normAmp (toAmp c u) from Real.sqrt_nonneg _)).symm
  have eq : (∑ i, ∫ x, deriv (h i) x * v i x) = (pairAmp z u).im := by
    rw [stationRaySum_read c I J v hz.1]
    exact Finset.sum_congr rfl fun i _ =>
      read i (v i) (gramData_of_smooth_compact (hv i).1 (hv i).2) (hv i).2
  rw [eq,← stationCutPair c hz hu,mul_assoc,← price]
  exact (Complex.abs_im_le_norm _).trans (pair_bound (stationAnnularEnergy c hz).1 ha)

/-- Raising a regular wave only loses the two nonnegative rim squares. -/
theorem StationRayLink.energy {h q p : ℝ → ℝ} {n : ℕ} (ht : 0 < t)
    (hh : ContDiff ℝ ∞ h) (hq : StationCutRegular t q p) (l : StationRayLink t d h n q p) :
    stationCapData t n q p ≤ ∫ r in (d-t)/2..(d+t)/2, (deriv h r)^2 := by
  induction n generalizing q p with
  | zero =>
    rw [← stationRayBaseEnergy ht d hh]
    apply le_of_eq
    apply intervalIntegral.integral_congr_Ioo_of_le ht.le
    intro r hr
    have he : q =ᶠ[𝓝 r] stationRayQ d h := by
      filter_upwards [Ioi_mem_nhds hr.1] with x hx
      exact (l x hx).1
    simp only [Area.Cone.degreeDensity,he.deriv_eq,he.eq_of_nhds,(l r hr.1).2]
  | succ n ih =>
    obtain ⟨Q,P,hQ,H,k⟩ := l
    refine le_trans ?_ (ih hQ H)
    rw [stationRayEnergyStep ht n hQ hq k]
    exact le_add_of_nonneg_right (by positivity)

end QG.Scalar.Measurements.Stations
