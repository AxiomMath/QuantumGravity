import QG.Scalar.Measurements.Stations.Rays.StationCutFlat
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatTest
import QG.Scalar.Measurements.Stations.Rays.StationCapSkewScalar

/-! The flat equatorial cut pairs with the annular probe of a compact cap test. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Classical ContDiff

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Area.Cone
open Barriers (modes)
open private flatCore_data from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCore

set_option autoImplicit false

theorem StationFlatCap.cut_reading {c : Constants} {d : ℝ} (hd : 0 < d) {I : Band}
    {f : Amp} (hf : Annular f) {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I f U)
    {W : Profile} (Y : StationFlatCap d W)
    (hY : ∀ j, ∀ r ∈ Ioo (0:ℝ) d,
      Real.sqrt c.hbar * deriv (W j) r = deriv (Canonical.FlatCone.profile c modes f U j) r)
    {G : Profile} (T : StationFlatCap d G) (s : Finset ModeIndex)
    (hG : smoothList G (Ioo 0 d)) (hs : Function.support G ⊆ ↑s)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (hSplit : ∀ g : ModeIndex → ℝ, Function.support g ⊆ ↑s →
      ∑ j ∈ s, g j = (∑ j ∈ S, g j) +
        ∑ m ∈ P, ∑ i, g (seedMasterHighPair m.1.property m.2 i)) :
    (Y.cut S P).form (T.cut S P) = -2 * (pairAmp f (stationFlatSum c I s G)).im := by
  have one (j : ModeIndex) : Real.sqrt c.hbar * stationCapSkew d (G j) (W j) =
      -2 * ∫ r in Ioc 0 d, deriv (Canonical.FlatCone.profile c modes f U j) r * G j r := by
    obtain ⟨_, _, hSupp⟩ := flatCore_data hG j
    have hZero (r : ℝ) (hr : r ∉ Ioo 0 d) : G j r = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hr (hSupp h)
    have hParts := stationCapSkew_parts hd (g := G j) (w := fun r => Y.field j (d-r,r))
      (fun _ _ => (hG.2.1 j 1).contDiffAt)
      ((Y.wave j).capRegular hd) (hZero 0 (fun h => lt_irrefl _ h.1))
      (hZero d (fun h => lt_irrefl _ h.2)) (fun _ _ => rfl) (Y.trace j)
    rw [hParts, ← mul_assoc, mul_comm (Real.sqrt c.hbar) (-2), mul_assoc,
      intervalIntegral.integral_of_le hd.le, ← integral_const_mul]
    apply congrArg (-2 * ·)
    simp only [integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    calc
      Real.sqrt c.hbar * (G j r * deriv (W j) r) =
          (Real.sqrt c.hbar * deriv (W j) r) * G j r := by ring
      _ = _ := by rw [hY j r hr]
  have hSupport : Function.support (fun j => stationCapSkew d (G j) (W j)) ⊆ ↑s := by
    intro j hj
    by_contra hjs
    have hZero : G j = 0 := Function.notMem_support.mp fun h => hjs (hs h)
    apply hj
    simp [hZero, stationCapSkew]
  rw [Y.cut_form hd T S P, Y.skew hd T S P, stationCapForm, ← hSplit _ hSupport]
  apply mul_left_cancel₀ (Real.sqrt_pos.mpr c.quantum).ne'
  rw [Finset.mul_sum]
  simp_rw [one]
  rw [← Finset.mul_sum, stationFlat_core_flux hf hU s hG]
  ring


end QG.Scalar.Measurements.Stations
