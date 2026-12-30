import QG.Scalar.Measurements.Stations.Writing.StationCountDual
import QG.Scalar.Measurements.Stations.Writing.StationCountTest
import QG.Scalar.Measurements.Stations.Writing.StationMoveSplit
import QG.Scalar.Scattering.Collision.Generators.OrdinaryCountSum

/-! Number bounds on a split from rectangular sums of annihilation columns. -/

noncomputable section

open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open private splitSlice_hasSum from QG.Scalar.Measurements.Stations.Writing.StationMoveSplit
open private pairWith_left_adjoint from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
open private lp_hasSum_norm_sq from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedParsevalGraph
open private sectorNorm sectorNorm_sq_hasSum from QG.Scalar.Scattering.Collision.Generators.OrdinaryCountSum

set_option autoImplicit false

theorem stationCountRect {c : Constants} (x : Realized c) {H Y : Hilbert}
    (J : Split x.H H Y) {ι κ : Type} (B : HilbertBasis ι ℂ QG.Scalar.Laboratory.dialScreen)
    (E : HilbertBasis κ ℂ H.E)
    (L₀ : ∀ i, QG.Scalar.Laboratory.OneDateLadder (originalSectors x) (QG.Scalar.Laboratory.oneDateCappedScreenProbe 0 1 (B i)))
    (v : Y.E) (a b : ι → κ → x.H.E) {K : ℝ} (hK : 0 ≤ K)
    (hv : ∀ i j, (L₀ i).graph ((pairWith J (E j)).adjoint v) (a i j) (b i j))
    (ha : ∀ (s : Finset ι) (t : Finset κ), (∑ i ∈ s, ∑ j ∈ t, ‖a i j‖^2) ≤ K^2) :
    StationSplitNumberBound x J v (‖v‖ + K) := by
  let u (w : Y.E) (j : κ) := (pairWith J (E j)).adjoint w
  let N (n : ℕ) : Op x.H := x.F.number.P {(n : ℝ)}
  have hColumn (j : κ) : Summable (fun i => ‖a i j‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) fun s => by
      simpa only [Finset.sum_singleton] using ha s {j}
  let A (j : κ) : lp (fun _ : ι => x.H.E) 2 :=
    ⟨fun i => a i j, memℓp_gen (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hColumn j)⟩
  have hA (j : κ) : HasSum (fun i => ‖a i j‖ ^ 2) (‖A j‖ ^ 2) :=
    lp_hasSum_norm_sq (A j)
  have hRect (t : Finset κ) : (∑ j ∈ t, ‖A j‖ ^ 2) ≤ K ^ 2 := by
    refine le_of_tendsto' (hasSum_sum (s := t) fun j _ => hA j) fun s => ?_
    exact ha s t
  have hNumber (s : Finset ℕ) (j : κ) :
      (∑ n ∈ s, (n : ℝ) * ‖N n (u v j)‖ ^ 2) ≤ ‖A j‖ ^ 2 := by
    obtain ⟨hGraph, hEval, hMixed⟩ := stationCountTest x (u v j) s
    have hDual := stationCountDual (originalSectors x) B L₀
      (a := A j) (b := fun i => b i j) (fun i => hv i j) hGraph hMixed
    exact hEval.symm.le.trans hDual
  have hUnweighted (s : Finset ℕ) (j : κ) :
      (∑ n ∈ s, ‖N n (u v j)‖ ^ 2) ≤ ‖u v j‖ ^ 2 := by
    have hs : HasSum (fun n => ‖N n (u v j)‖ ^ 2) (‖u v j‖ ^ 2) := by
      simpa only [N, sectorNorm] using sectorNorm_sq_hasSum (x := x) (u v j)
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)
  have hSlice (t : Finset κ) : (∑ j ∈ t, ‖u v j‖ ^ 2) ≤ ‖v‖ ^ 2 := by
    have hs : HasSum (fun j => ‖u v j‖ ^ 2) (‖v‖ ^ 2) := splitSlice_hasSum J E v
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum t (fun _ _ => sq_nonneg _)
  refine ⟨add_nonneg (norm_nonneg _) hK, fun s => ?_⟩
  change (∑ n ∈ s, (1 + (n : ℝ)) * ‖J.left.pull (N n) v‖ ^ 2) ≤ (‖v‖ + K) ^ 2
  have hSector (n : ℕ) : HasSum (fun j => (1 + (n : ℝ)) * ‖N n (u v j)‖ ^ 2)
      ((1 + (n : ℝ)) * ‖J.left.pull (N n) v‖ ^ 2) := by
    simpa only [u, pairWith_left_adjoint] using
      (splitSlice_hasSum J E (J.left.pull (N n) v)).mul_left (1 + (n : ℝ))
  refine le_of_tendsto' (hasSum_sum (s := s) fun n _ => hSector n) fun t => ?_
  change (∑ j ∈ t, ∑ n ∈ s, (1 + (n : ℝ)) * ‖N n (u v j)‖ ^ 2) ≤ (‖v‖ + K) ^ 2
  calc
    _ ≤ ∑ j ∈ t, (‖u v j‖ ^ 2 + ‖A j‖ ^ 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [add_mul, one_mul, Finset.sum_add_distrib]
      exact add_le_add (hUnweighted s j) (hNumber s j)
    _ ≤ ‖v‖ ^ 2 + K ^ 2 := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (hSlice t) (hRect t)
    _ ≤ _ := by
      nlinarith only [mul_nonneg (norm_nonneg v) hK]

end QG.Scalar.Measurements.Stations
