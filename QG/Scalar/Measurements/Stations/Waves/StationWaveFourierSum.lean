import QG.Scalar.Measurements.Stations.Waves.StationWaveFourierJets
import QG.Scalar.Measurements.Stations.Waves.StationWaveComplex
import Mathlib.MeasureTheory.Function.L2Space

/-! Fourier moments summed over a family of real radial L² paths. -/

open Set MeasureTheory

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A weighted bound on time-derivative energies also bounds the total
normalized Fourier moment after complexification. -/
theorem stationWaveFourierSum {a b : ℝ} (hab : a < b) {d : ℕ} {ι : Type*}
    (f : ι → ℝ → Lp ℝ 2 (volume : Measure ℝ)) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, ContDiff ℝ (↑d : WithTop ℕ∞) (f i))
    (hs : ∀ i, ∀ j ≤ d, tsupport (iteratedDeriv j (f i)) ⊆ Ioo a b)
    (j : ℕ) (hj : j ≤ d) {B : ℝ}
    (h : let F := fun i => (∫ t : ℝ, ‖iteratedDeriv j (f i) t‖^2) / w i
         Summable F ∧ (∑' i, F i) ≤ B) :
    let c := fun p : ι × ℤ => Records.clockColumnCoeffOn hab (stationWaveComplex ∘ f p.1) p.2
    let g := fun p : ι × ℤ => (Records.dialCenteredFreq (b-a) p.2)^(2*j) * ‖c p‖^2 / w p.1
    Summable g ∧ (∑' p, g p) ≤ B := by
  intro c g
  have hRows (i : ι) : HasSum (fun n => g (i,n))
      ((∫ t : ℝ, ‖iteratedDeriv j (f i) t‖^2) / w i) := by
    obtain ⟨hcomplex, hjets⟩ := stationWaveComplex_jets (hf i)
    have hsupport (k : ℕ) (hk : k ≤ d) :
        tsupport (iteratedDeriv k (stationWaveComplex ∘ f i)) ⊆ Ioo a b := by
      rw [hjets k hk]
      exact (tsupport_comp_subset stationWaveComplex.map_zero _).trans (hs i k hk)
    have hnorm (t : ℝ) :
        ‖iteratedDeriv j (stationWaveComplex ∘ f i) t‖ = ‖iteratedDeriv j (f i) t‖ := by
      rw [hjets j hj]
      exact stationWaveComplex.norm_map _
    have hintegral :
        (∫ t : ℝ, ‖iteratedDeriv j (stationWaveComplex ∘ f i) t‖^2) =
          ∫ t : ℝ, ‖iteratedDeriv j (f i) t‖^2 :=
      integral_congr_ae (ae_of_all _ fun t => congrArg (fun x : ℝ => x^2) (hnorm t))
    have hmoment : HasSum (fun n => g (i,n))
        ((∫ t : ℝ, ‖iteratedDeriv j (stationWaveComplex ∘ f i) t‖^2) / w i) :=
      (stationWaveFourierJets hab hcomplex hsupport j hj).div_const (w i)
    rwa [hintegral] at hmoment
  have hrow (i : ι) : (∑' n, g (i,n)) = (∫ t : ℝ, ‖iteratedDeriv j (f i) t‖^2) / w i :=
    (hRows i).tsum_eq
  have hnonneg (p : ι × ℤ) : 0 ≤ g p := by
    have hpower : 0 ≤ (Records.dialCenteredFreq (b-a) p.2)^(2*j) := by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) _
    exact div_nonneg (mul_nonneg hpower (sq_nonneg _)) (hw p.1)
  have hsum : Summable g := (summable_prod_of_nonneg hnonneg).mpr
    ⟨fun i => (hRows i).summable, by simpa only [hrow] using h.1⟩
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod' (fun i => (hRows i).summable)]
  simpa only [hrow] using h.2

end QG.Scalar.Measurements.Stations
