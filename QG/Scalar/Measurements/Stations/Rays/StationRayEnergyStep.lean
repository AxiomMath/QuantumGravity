import QG.Scalar.Measurements.Stations.Rays.StationRaySquare
import QG.Scalar.Measurements.Stations.Rays.StationCutMode
import QG.Scalar.Measurements.Stations.Rays.StationCapOrders
import QG.Scalar.Measurements.Stations.Rays.StationCapCanonical

/-! The angular lowering map changes the ball energy by two rim terms. -/

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace QG.Scalar.Measurements.Stations

open private stationCap_hardy from QG.Scalar.Measurements.Stations.Rays.StationCapOrders

set_option autoImplicit false

theorem stationRayEnergyStep {t : ℝ} (ht : 0 < t) (n : ℕ) {Q P q p : ℝ → ℝ}
    (hQ : StationCutRegular t Q P) (hq : StationCutRegular t q p)
    (h : ∀ r > (0:ℝ), -deriv Q r + ((n:ℝ)+1)*(Q r/r) = p r ∧
        P r = -deriv q r - ((n:ℝ)+1)*(q r/r)) :
    stationCapData t n Q P = stationCapData t (n+1) q p +
      ((n:ℝ)+1)*((q t)^2 + (Q t)^2)/t := by
  let k : ℝ := (n:ℝ)+1
  let plus (f : ℝ → ℝ) (r : ℝ) := deriv f r + k*(f r/r)
  have hDensity {f a : ℝ → ℝ} (hf : StationCutRegular t f a) (m : ℕ) :
      IntervalIntegrable (Area.Cone.degreeDensity m f) volume 0 t := by
    obtain ⟨hDeriv, hQuotient, _⟩ := stationCap_hardy ht hf.1 hf.2.1
    exact hDeriv.add (hQuotient.const_mul _)
  have hMomentum {f a : ℝ → ℝ} (hf : StationCutRegular t f a) :
      IntervalIntegrable (fun r => (a r)^2) volume 0 t :=
    (hf.2.2.pow 2).intervalIntegrable_of_Icc ht.le
  have hData {f a : ℝ → ℝ} (hf : StationCutRegular t f a) (m : ℕ) :
      stationCapData t m f a = (∫ r in (0:ℝ)..t, (a r)^2) + stationCapMode t m f :=
    intervalIntegral.integral_add (hMomentum hf) (hDensity hf m)
  have hSquare {f a : ℝ → ℝ} (hf : StationCutRegular t f a) :
      IntervalIntegrable (fun r => (plus f r)^2) volume 0 t ∧
      (∫ r in (0:ℝ)..t, (plus f r)^2) = stationCapMode t (n+1) f + k*(f t)^2/t := by
    simpa only [plus, k, Nat.cast_add, Nat.cast_one] using stationRaySquare ht (n+1) hf.1 hf.2.1
  obtain ⟨hPlusQ, hSquareQ⟩ := hSquare hQ
  have hP : (∫ r in (0:ℝ)..t, (P r)^2) = ∫ r in (0:ℝ)..t, (plus q r)^2 := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht.le
    intro r hr
    change (P r)^2 = (plus q r)^2
    rw [(h r hr.1).2]
    dsimp only [plus, k]
    ring
  have hPair : (∫ r in (0:ℝ)..t, (p r)^2) + (∫ r in (0:ℝ)..t, (plus Q r)^2) =
      stationCapMode t n Q + stationCapMode t (n+1) Q := by
    rw [← intervalIntegral.integral_add (hMomentum hq) hPlusQ]
    change _ = (∫ r in (0:ℝ)..t, Area.Cone.degreeDensity n Q r) +
      (∫ r in (0:ℝ)..t, Area.Cone.degreeDensity (n+1) Q r)
    rw [← intervalIntegral.integral_add (hDensity hQ n) (hDensity hQ (n+1))]
    apply intervalIntegral.integral_congr_Ioo_of_le ht.le
    intro r hr
    change (p r)^2 + (plus Q r)^2 =
      Area.Cone.degreeDensity n Q r + Area.Cone.degreeDensity (n+1) Q r
    rw [← (h r hr.1).1]
    simp only [plus, k, Area.Cone.degreeDensity, Nat.cast_add, Nat.cast_one]
    ring
  rw [hData hQ n, hData hq (n+1), hP, (hSquare hq).2]
  rw [hSquareQ] at hPair
  dsimp only [k] at hPair ⊢
  linear_combination -hPair

end QG.Scalar.Measurements.Stations
