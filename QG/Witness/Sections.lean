import QG.Witness.Amplification
import QG.Registration.Complement

/-! Finite sections for normal readings. Joint evaluation of a weakly
measurable field of bounded operators on a field of densities is
measurable in the individual entries. -/

noncomputable section
open Filter MeasureTheory InnerProductSpace NormedSpace
open scoped Topology InnerProductSpace
namespace QG.Witness
open ScalarModel Recognition

variable {K : Hilbert} {ι X : Type} (b : HilbertBasis ι ℂ K.E)

def matrixUnit (i j : ι) : Op K := rankOne ℂ (b i) (b j)

def compress (s : Finset ι) (T : Op K) : Op K :=
  sandwich (truncate b s) T

theorem compressed (s : Finset ι) (T : Op K) :
    compress b s T = ∑ i ∈ s, ∑ j ∈ s, ⟪b i,T (b j)⟫_ℂ • matrixUnit b i j := by
  apply operatorDiag
  intro x
  rw [compress, sandwichEntry, truncateApply, map_sum, sum_inner]
  simp only [sum_apply, smul_apply, inner_sum, matrixUnit, rankOne_apply, map_smul,
    inner_smul_left, inner_smul_right, inner_conj_symm, mul_assoc, mul_comm, mul_left_comm]

theorem compressBound (s : Finset ι) (T : Op K) : ‖compress b s T‖ ≤ ‖T‖ := by
  change ‖(truncate b s).adjoint.comp (T.comp (truncate b s))‖ ≤ _
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (truncateBound b s))
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact truncateBound b s

theorem compressRead (ρ : Density K.E) (s : Finset ι) (T : Op K) :
    ρ.read (compress b s T) = ∑ i ∈ s, ∑ j ∈ s, ⟪b i,T (b j)⟫_ℂ * ρ.read (matrixUnit b i j) := by
  change readFunctional ρ _ = _
  rw [compressed]
  simp only [map_sum,map_smul]
  rfl

theorem compressLimit {α : Type} {v : α → K.E} (hv : Summable (fun n => ‖v n‖ ^ 2))
    (T : Op K) : Tendsto (fun s => ∑' n, ⟪v n,compress b s T (v n)⟫_ℂ)
    atTop (𝓝 (∑' n, ⟪v n,T (v n)⟫_ℂ)) := by
  apply tendsto_tsum_of_dominated_convergence (hv.mul_left ‖T‖)
  · intro n
    simp only [compress, sandwichEntry]
    exact (truncateStrong b (v n)).inner (𝕜 := ℂ)
      ((T.continuous.tendsto _).comp (truncateStrong b (v n)))
  exact Eventually.of_forall fun s n => diagonalBound (compressBound b s T) _

theorem densityLimit (ρ : Density K.E) (T : Op K) :
    Tendsto (fun s => ρ.read (compress b s T)) atTop (𝓝 (ρ.read T)) :=
  compressLimit b ρ.trace_one.summable T

variable [MeasurableSpace X] {σ : X → Density K.E} {A : X → Op K}

theorem measurableAtBasis (hσ : ∀ i j, Measurable fun x => (σ x).read (matrixUnit b i j))
    (hA : ∀ i j, Measurable fun x => ⟪b i,A x (b j)⟫_ℂ) :
    Measurable fun x => (σ x).read (A x) := by
  let _ := Registration.countableBasisIndex b
  apply measurable_of_tendsto_metrizable' atTop _
    (tendsto_pi_nhds.mpr fun x => densityLimit b (σ x) (A x))
  intro s
  simp only [compressRead]
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    (hA i j).mul (hσ i j)

theorem measurableRead (hσ : ∀ B, Measurable fun x => (σ x).read B)
    (hA : ∀ u v, Measurable fun x => ⟪u,A x v⟫_ℂ) :
    Measurable fun x => (σ x).read (A x) := by
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ K.E
  exact measurableAtBasis b (fun _ _ => hσ _) (fun _ _ => hA _ _)

/-- The diagonal sum recovers the trace, before any division. -/
theorem traceAtBasis {α : Type} {v : α → K.E} {m : ℝ} (hs : HasSum (fun n => ‖v n‖ ^ 2) m) :
    HasSum (fun i => (∑' n, ⟪v n,matrixUnit b i i (v n)⟫_ℂ).re) m := by
  simpa only [matrixUnit, diagonalSquares, ← Complex.ofReal_tsum, Complex.ofReal_re] using
    swapSquares (f := fun n j => ‖⟪b j,v n⟫_ℂ‖ ^ 2) (fun _ _ => sq_nonneg _)
      (fun n => basisSquares b (v n)) (fun j => (rowSquares hs.summable (b j)).hasSum) hs

end QG.Witness
