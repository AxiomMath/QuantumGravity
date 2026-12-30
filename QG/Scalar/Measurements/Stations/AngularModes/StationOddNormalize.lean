import QG.Scalar.Measurements.Stations.AngularModes.StationAngularJoint
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularMix
import QG.Scalar.Measurements.Stations.AngularModes.StationOddMenu

/-! One normalized angular menu for the five independent tiles. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open scoped ContDiff Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 650000

theorem stationAngularGram_symmetric {ι : Type} (g : ι → Function3) :
    (stationAngularGram g)ᵀ = stationAngularGram g := by
  ext i j
  exact tsum_congr fun _ => mul_comm _ _

/-- Both real axes use the same potential. Each disk uses one real
matrix for all bands, all radial rows, and every order of tail decay.
The formula on the columns also retains the original harmonic reads. -/
theorem stationOddMenu_normalize {N : ℕ} {k : Scale N} {O : Fin 5 → Disk}
    (g : Fin 5 → Fin k.cols × Fin k.s → Function3)
    (hg : ∀ d i, ContDiff ℝ ∞ (g d i) ∧ HasCompactSupport (g d i) ∧
      tsupport (g d i) ⊆ (O d).region)
    {c ε : ℝ} (hc : 0 < c) (he : 0 ≤ ε)
    (h : ∀ d a, c * (∑ i, (a i)^2) ≤ ∑ i, a i * (stationAngularGram (g d)).mulVec a i)
    (hE : ∀ d i j, i.2 ≠ j.2 → |stationAngularGram (g d) i j| ≤ ε)
    (hSmall : ((Real.sqrt c)⁻¹)^2 * (((k.cols:ℝ)*k.s)^2 * ε) ≤ 1/16) :
    ∃ (M : StationOddMenu k O) (R : Fin 5 → Matrix (Fin k.cols × Fin k.s)
        (Fin k.cols × Fin k.s) ℝ), ∀ d,
      M.test d = stationAngularMix (g d) (R d) ∧
      (∀ j m, M.column (j.1,j.2,d) m =
        ∑ i, R d i j * stationOddColumn Barriers.modes (g d i) m) ∧
      ‖R d‖ ≤ 2 * (Real.sqrt c)⁻¹ ∧
      ∀ δ ≥ (0:ℝ), (∀ i j, i.2 ≠ j.2 → |stationAngularGram (g d) i j| ≤ δ) →
        ∀ i j, i.2 ≠ j.2 → |R d i j| ≤
          2 * ((Real.sqrt c)⁻¹)^3 * (((k.cols:ℝ)*k.s)^2 * δ) := by
  have hCard : (Fintype.card (Fin k.cols × Fin k.s) : ℝ) = (k.cols:ℝ)*k.s := by simp
  choose R hR hNorm hTail using fun d =>
    stationAngularJoint _ (stationAngularGram_symmetric (g d)) hc he (h d) (hE d)
      (hCard.symm ▸ hSmall)
  have hSmooth (d i) := (hg d i).1
  have hGram (d : Fin 5) : stationAngularGram (stationAngularMix (g d) (R d)) = 1 :=
    (stationAngularGram_mix _ _ (hSmooth d)).trans (hR d)
  let M : StationOddMenu k O :=
    ⟨fun d => stationAngularMix (g d) (R d),
      fun d => stationAngularMix_support _ _ (hg d),
      fun d i j => by
        change stationAngularGram (stationAngularMix (g d) (R d)) i j = _
        rw [hGram,Matrix.one_apply]⟩
  refine ⟨M,R,fun d => ⟨rfl,?_,hNorm d,?_⟩⟩
  · intro j m
    exact stationAngularMix_read _ _ _ (fun i => (hSmooth d i).continuous) j m
  · simpa only [hCard] using hTail d

end QG.Scalar.Measurements.Stations
