import QG.Scalar.Measurements.Stations.Writing.StationMoveNumber
import QG.Scalar.BlackHoles.Records.Memory.Algebra
import QG.Witness.Split

/-! Amplification of first-number estimates on an arbitrary physical split. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness
open QG.Scalar.Records (pairWith_adjoint)
open private pairWith_left_adjoint from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra

set_option autoImplicit false

def StationSplitNumberBound {c : Constants} (x : Realized c) {H L : Hilbert}
    (J : Split x.H H L) (v : L.E) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ s : Finset ℕ, (∑ n ∈ s, (1 + (n:ℝ)) *
    ‖J.left.pull (x.F.number.P {(n:ℝ)}) v‖^2) ≤ K^2

private theorem splitSlice_hasSum {G H L : Hilbert} {ι : Type} (J : Split G H L)
    (b : HilbertBasis ι ℂ H.E) (v : L.E) :
    HasSum (fun i => ‖(pairWith J (b i)).adjoint v‖ ^ 2) (‖v‖ ^ 2) := by
  obtain ⟨U, hU⟩ := totalEquiv (pairTotal J) (tensorTotal G b) (Matrix.ext fun p q => by
    rw [Matrix.gram_apply, Matrix.gram_apply]
    exact (J.inner p.1 p.2 q.1 q.2).trans (tensorInner b p.1 q.1 p.2 q.2).symm)
  have hCoord (i : ι) : (pairWith J (b i)).adjoint v = U v i := by
    let P := lp.evalCLM ℂ (E := fun _ : ι => G.E) (p := 2) i
    have he : (pairWith J (b i)).adjoint = P.comp U.toLinearIsometry.toContinuousLinearMap := by
      apply onTotal (pairTotal J)
      rintro ⟨u, w⟩
      rw [pairWith_adjoint]
      change ⟪b i, w⟫_ℂ • u = U (J.pair u w) i
      rw [show U (J.pair u w) = tensorVector b u w from hU (u,w)]
      rfl
    exact DFunLike.congr_fun he v
  simpa only [hCoord, U.norm_map] using idleSquare (U v)

theorem stationMoveSplit {c : Constants} (x : Realized c) {H L : Hilbert}
    (J : Split x.H H L) (A : Op x.H) {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : ∀ u K, StationNumberBound x u K → ‖A u‖ ≤ δ*K)
    (v : L.E) {K : ℝ} (hv : StationSplitNumberBound x J v K) :
    ‖J.left.pull A v‖ ≤ δ*K := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H.E
  let slice (w : L.E) (i : ι) := (pairWith J (b i)).adjoint w
  let energy (n : ℕ) (i : ι) := (1 + (n : ℝ)) * ‖x.F.number.P {(n : ℝ)} (slice v i)‖ ^ 2
  let total (i : ι) := ∑' n, energy n i
  have hNonneg (n : ℕ) (i : ι) : 0 ≤ energy n i := by
    dsimp [energy]
    positivity
  have hSector (n : ℕ) : HasSum (energy n)
      ((1 + (n : ℝ)) * ‖J.left.pull (x.F.number.P {(n : ℝ)}) v‖ ^ 2) := by
    simpa only [energy, slice, pairWith_left_adjoint] using
      (splitSlice_hasSum J b (J.left.pull (x.F.number.P {(n : ℝ)}) v)).mul_left (1 + (n : ℝ))
  have hFinite (s : Finset ℕ) (t : Finset ι) :
      (∑ i ∈ t, ∑ n ∈ s, energy n i) ≤ K ^ 2 := calc
    _ = ∑ n ∈ s, ∑ i ∈ t, energy n i := Finset.sum_comm
    _ ≤ ∑ n ∈ s, (1 + (n : ℝ)) * ‖J.left.pull (x.F.number.P {(n : ℝ)}) v‖ ^ 2 := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [← (hSector n).tsum_eq]
      exact (hSector n).summable.sum_le_tsum t (fun i _ => hNonneg n i)
    _ ≤ _ := hv.2 s
  have hEnergy (i : ι) : HasSum (fun n => energy n i) (total i) :=
    (summable_of_sum_le (fun n => hNonneg n i) fun s => by
      simpa only [Finset.sum_singleton] using hFinite s {i}).hasSum
  have hTotal (t : Finset ι) : (∑ i ∈ t, total i) ≤ K ^ 2 := by
    refine le_of_tendsto' (hasSum_sum (s := t) fun i _ => hEnergy i) fun s => ?_
    rw [Finset.sum_comm]
    exact hFinite s t
  have hBound (i : ι) : StationNumberBound x (slice v i) (Real.sqrt (total i)) := by
    refine ⟨Real.sqrt_nonneg _, fun s => ?_⟩
    rw [Real.sq_sqrt (tsum_nonneg fun n => hNonneg n i)]
    exact (hEnergy i).summable.sum_le_tsum s (fun n _ => hNonneg n i)
  have hMove (i : ι) : ‖slice (J.left.pull A v) i‖ ^ 2 ≤ δ ^ 2 * total i := by
    have hSq := pow_le_pow_left₀ (norm_nonneg _) (hA _ _ (hBound i)) 2
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ total i from tsum_nonneg fun n => hNonneg n i)] at hSq
    simpa only [slice, pairWith_left_adjoint] using hSq
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hδ hv.1) ?_
  rw [mul_pow]
  refine le_of_tendsto' (splitSlice_hasSum J b (J.left.pull A v)) fun t => ?_
  calc
    _ ≤ ∑ i ∈ t, δ ^ 2 * total i := Finset.sum_le_sum fun i _ => hMove i
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hTotal t) (sq_nonneg δ)

end QG.Scalar.Measurements.Stations
