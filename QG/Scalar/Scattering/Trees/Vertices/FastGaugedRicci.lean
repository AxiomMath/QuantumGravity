import QG.Scalar.Scattering.Trees.Vertices.FastPairEstimate
import QG.Scalar.Scattering.Trees.Vertices.FastRicciScreen
import QG.Scalar.Scattering.Trees.Vertices.FastNullContraction
import QG.Scalar.Scattering.Trees.Vertices.TreePairCurvatureIdentities

/-! A bounded gauge representative for the Ricci numerator at a signed pair. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel

private theorem fastTemporalPair_eq_gauge (r : Index → ℂ) (R : CTensor)
    (hr : r 0 ≠ 0) (hR : ∀ i j, R i j = R j i) (i j : Index) :
    let w := fun i => -R 0 i / r 0 + r i * R 0 0 / (2 * (r 0)^2)
    fastTemporalPair r R i j = (R + flatGauge r w) i j := by
  simp only [fastTemporalPair, Matrix.of_apply, Matrix.add_apply, flatGauge, hR i 0]
  field_simp [hr]
  ring

private theorem quadraticRicci_eq_zero_of_tensor (p q : Index → ℂ) (H K : CTensor)
    (hz : H = 0 ∨ K = 0) : quadraticRicci p q H K = 0 := by
  rcases hz with h | h <;>
    ext i j <;> simp [h, quadraticRicci, quadraticConnection, pairConnection]

/-- On the fast five-leg inputs the scalar contraction and a representative
of the Ricci tensor have the same uniform price in the absolute pair square. -/
theorem exists_fastPairEstimate (ι : Type) [Fintype ι] [DecidableEq ι]
    (c : Constants) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (k : ι → Four) (u : ι → Mode),
      FastFiveInputs δ k u → FastPairEstimate c L k u := by
  let M := max 1 (‖(c.vertex : ℂ)‖ * 6)
  have hM : 1 ≤ M := le_max_left _ _
  obtain ⟨B, hMB, hContraction⟩ := fastNullContraction_bounds hδ M hM
  obtain ⟨C, hC, hRicci⟩ := fastTemporalRicci_bound B (hM.trans hMB)
  let L := max B C
  refine ⟨L, hC.trans (le_max_right _ _), ?_⟩
  intro k u data
  let U (a : ι) : CTensor := (c.vertex : ℂ) • (u a).1
  have hSym (a : ι) (i j : Index) : U a i j = U a j i := by
    simp only [U, Matrix.smul_apply, (data.screen a).1 i j]
  have hTrace (a : ι) : flatTrace (U a) = 0 := by
    dsimp only [U]
    rw [flatTrace_smul, show flatTrace (u a).1 = 0 from (data.screen a).2.1, mul_zero]
  have hDiv (a : ι) (i : Index) : flatDivergence (derivativeMultiplier k {a}) (U a) i = 0 := by
    dsimp only [U]
    rw [flatDivergence_smul, data.divergence a i, mul_zero]
  have hTime (a : ι) (i : Index) : U a 0 i = 0 := by
    simp only [U, Matrix.smul_apply, data.time a i, smul_zero]
  have hMetric (a : ι) (i j : Index) : ‖U a i j‖ ≤ M := by
    simp only [U, Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (data.metric a i j) (norm_nonneg _)).trans (le_max_right _ _)
  have hPast (a : ι) (ha : U a ≠ 0) : (k a).1 ≤ -δ :=
    data.past a (fun hn => ha (by simp [U, hn]))
  intro a b hab p q H K t
  let r : Index → ℂ := fun i => p i + q i
  let h := Real.sqrt |minkowski (k a + k b) (k a + k b)|
  have hh : 0 ≤ h := Real.sqrt_nonneg _
  have hh2 : h^2 = |squareMass k {a,b}| := by
    dsimp only [h]
    rw [Real.sq_sqrt (abs_nonneg _), squareMass, Finset.sum_pair hab]
  have hScale {D : ℝ} (hD : D ≤ L) : D * h^2 ≤ t := by
    simpa only [t, hh2] using mul_le_mul_of_nonneg_right hD (sq_nonneg h)
  have hp (i : Index) : Complex.I * momentumCovector (k a) i = p i := by
    simp only [p, derivativeMultiplier_momentumCovector, Finset.sum_singleton]
  have hq (i : Index) : Complex.I * momentumCovector (k b) i = q i := by
    simp only [q, derivativeMultiplier_momentumCovector, Finset.sum_singleton]
  have hForward := hContraction (k a) (k b) (data.null a) (data.null b)
    (data.energy a) (data.energy b)
  have hBackward := hContraction (k b) (k a) (data.null b) (data.null a)
    (data.energy b) (data.energy a)
  simp only [hp, hq] at hForward
  have hSwap (i : Index) : q i + p i = r i := add_comm _ _
  simp only [hp, hq, add_comm (k b) (k a), hSwap] at hBackward
  obtain ⟨hpq, hProjectP, hContractH⟩ := hForward
  obtain ⟨hqp, hProjectQ, hContractK⟩ := hBackward
  obtain ⟨hDH, hDq, hScalar⟩ := hContractH H (hSym a) (hMetric a) (hDiv a)
  obtain ⟨hDK, hDp, _⟩ := hContractK K (hSym b) (hMetric b) (hDiv b)
  refine ⟨hScalar.trans (hScale (le_max_left _ _)), ?_⟩
  by_cases hz : H = 0 ∨ K = 0
  · refine ⟨0, fun i j => ?_⟩
    rw [quadraticRicci_eq_zero_of_tensor p q H K hz]
    simpa [flatGauge] using (show 0 ≤ t by dsimp only [t]; positivity)
  obtain ⟨hH, hK⟩ := not_or.mp hz
  obtain ⟨hr, hp'⟩ := hProjectP (hPast a hH) (hPast b hK)
  obtain ⟨_, hq'⟩ := hProjectQ (hPast b hK) (hPast a hH)
  have hBound := hRicci p q H K h hh (hSym a) (hSym b) (hTrace a) (hTrace b)
    (hDiv a) (hDiv b) (hTime a) (hTime b)
    (fun i j => (hMetric a i j).trans hMB) (fun i j => (hMetric b i j).trans hMB)
    hr (fun i => ⟨hp' i, hq' i, hDH i, hDK i⟩) ⟨hDq, hDp, hpq, hqp⟩
  have hPairMultiplier : derivativeMultiplier k {a,b} = r :=
    funext (wardPair_multiplier_add k hab)
  let R := quadraticRicci p q H K
  refine ⟨fun i => -R 0 i / r 0 + r i * R 0 0 / (2 * (r 0)^2), fun i j => ?_⟩
  rw [hPairMultiplier]
  have hGauge := fastTemporalPair_eq_gauge r R hr
    (quadraticRicci_symm p q H K (hSym a) (hSym b)) i j
  calc
    _ = ‖fastTemporalPair r R i j‖ := congrArg norm hGauge.symm
    _ ≤ C * h^2 := hBound i j
    _ ≤ t := hScale (le_max_right _ _)

end QG.Scalar.Scattering
