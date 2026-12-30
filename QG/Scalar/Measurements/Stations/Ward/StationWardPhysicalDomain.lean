import QG.Scalar.Measurements.Stations.Waves.StationWaveStrongWeight
import QG.Scalar.Measurements.Stations.Ward.StationWardHalf
import QG.Scalar.Measurements.Stations.Waves.StationWaveGraphAxes
import QG.Scalar.Geometry.Normalization.Vacuum

/-! The physical quadrature sum lies in the half-weight domain. -/

open MeasureTheory QG.ScalarModel QG.Boson QG.Scalar.Geometry

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWardPhysicalDomain {b A : ℝ} (hb : 0 < b)
    {F : Tangent} (frame : StationWaveFrame b A (tangentInv F))
    {a u : Amp} (ha : Amplitude a) (hu : Amplitude u)
    (hsa : SmoothEnergy a) (hsu : SmoothEnergy u) :
    StationWardDomain (ampLp (F.direct a) + Complex.I • ampLp (F.direct u)) := by
  let w (p : Space3) := Real.sqrt (1+‖p‖)
  have hw : Measurable w := (continuous_const.add continuous_norm).sqrt.measurable
  have hBound (p : Space3) : |w p| ≤ 2 * bracket p ^ (1 : ℕ) := by
    have h₁ : 1 ≤ bracket p :=
      Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg ‖p‖))
    have h₂ : ‖p‖ ≤ bracket p :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
    rw [abs_of_nonneg (Real.sqrt_nonneg _), pow_one, two_mul]
    exact (Real.sqrt_le_self_iff.mpr (Or.inr (le_add_of_nonneg_right (norm_nonneg p)))).trans
      (add_le_add h₁ h₂)
  have hDomain {f : Amp} (hf : Amplitude f) (hs : SmoothEnergy f) :
      MemLp (fun p : Space3 => w p • ampLp (F.direct f) p) 2 volume := by
    have hGraph := (frame.inverse 8 (by decide) (by decide) hf
      ((stationWaveStrongWeight hb f).mp (hs 8))).1
    have h₈ : X 8 (F.direct f) := (stationWaveStrongWeight hb _).mpr hGraph
    have h₁ := (lower_X (n := 1) (by decide) h₈).1
    have hValid := (weighted_amplitude_of_X h₁ hw hBound).1
    have hfDirect := Geometry.DifferenceProof.mapValid F.continuous.1 hf
    apply MemLp.ae_eq _ (packFrame_memLp _ hValid)
    filter_upwards [frameRep_ampLp hfDirect] with p hp
    apply PiLp.ext
    intro i
    change w p • (F.direct f p i) = w p • (ampLp (F.direct f) p i)
    exact congrArg (w p • ·) (congrFun hp i).symm
  change MemLp (fun p : Space3 =>
    w p • (ampLp (F.direct a) + Complex.I • ampLp (F.direct u)) p) 2 volume
  apply MemLp.ae_eq _ ((hDomain ha hsa).add ((hDomain hu hsu).const_smul Complex.I))
  filter_upwards [Lp.coeFn_add (ampLp (F.direct a)) (Complex.I • ampLp (F.direct u)),
    Lp.coeFn_smul Complex.I (ampLp (F.direct u))] with p hAdd hSmul
  simp only [hAdd, hSmul, Pi.add_apply, Pi.smul_apply, smul_add, smul_comm Complex.I (w p)]

end QG.Scalar.Measurements.Stations
