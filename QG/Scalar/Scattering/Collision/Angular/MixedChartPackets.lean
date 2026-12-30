import QG.Scalar.Scattering.Collision.Mixed.MixedRestChart
import QG.Scalar.Scattering.Collision.Mixed.MixedTestValidity
import QG.Scalar.Scattering.PhaseSpace.PairConservation

/-! The canonical narrowing packet in the scalar-first pair chart. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering
open ScalarModel

/-- The coefficient of an angular polarization after screening at the
laboratory tensor momentum in the boosted pair chart. -/
def mixedChartSpin (u : Angular) (P : Four) (n : Angle) (a : Hel) : ℂ :=
  mixedSpinEntry (boostedRestPair P n 1) u n a

theorem boostedRestPair_at_rest {m : ℝ} (hm : 0 < m) (n : Angle) :
    boostedRestPair (m, 0) n = opposite m n.val := by
  funext j
  rw [boostedRestPair, boostTo_at_rest hm, invariantMass_rest m hm.le]
  rfl

theorem screen_smul_direction (k : Space3) (s : ℝ) (u : Hel → ℂ)
    (hu : Screen k (Sum.elim u 0)) : Screen (s • k) (Sum.elim u 0) := by
  refine ⟨hu.1, hu.2.1, fun j => ?_⟩
  change (∑ i, ((s * k i : ℝ) : ℂ) * Sum.elim u 0 (tt i j)) = 0
  simp only [Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (hu.2.2 j)

theorem mixedChartSpin_at_rest {m : ℝ} (hm : 0 < m) {u : Angular}
    (hu : AngularTest u) (n : Angle) (a : Hel) :
    mixedChartSpin u (m, 0) n a = u n a := by
  rw [mixedChartSpin, boostedRestPair_at_rest hm n]
  exact ttBasisCoeff_screen_identity _ _ (screen_smul_direction _ (-m / 2) _ (hu.2 n)) a.1 a.2

theorem mixedTest_boostedRestPair_slot {P : Four} (hP : P ∈ futureCone)
    (m δ : ℝ) (u : Angular) (n : Angle) (a : Hel) :
    mixedTest m δ u (boostedRestPair P n) ![sc, Sum.inl a] =
      (Real.sqrt 2 * restWeight m δ P : ℝ) * mixedChartSpin u P n a := by
  have hangle := mixedTest_angle_boostedRestPair P hP n
  change angleOf (rest (total (boostedRestPair P n)) (nullVec (boostedRestPair P n 0))).2 = n at hangle
  rw [total_boostedRestPair P hP n] at hangle
  simp only [mixedTest, sc, Matrix.cons_val_zero, Matrix.cons_val_one, mixedChartSpin,
    mixedSpinEntry, hangle, total_boostedRestPair P hP n]
  simp_rw [show Matrix.of (fun b d => (kr a.1 b * kr a.2 d + kr a.1 d * kr a.2 b) / 2) =
    symmetricBasis a.1 a.2 from rfl, ttBasis_apply]

theorem continuousOn_mixedChartSpin {u : Angular} (hu : Continuous u) (a : Hel) :
    ContinuousOn (fun z : Four × Angle => mixedChartSpin u z.1 z.2 a)
      (Prod.fst ⁻¹' futureCone) := by
  let S : Set (Four × Angle) := Prod.fst ⁻¹' futureCone
  have hpair : ContinuousOn (fun z : Four × Angle => boostedRestPair z.1 z.2) S := by
    intro z hz
    exact (continuousAt_boostedRestPair (z := z) (show z.1 ∈ futureCone from hz)).continuousWithinAt
  have he : Continuous (fun p : Shell 2 => p 1) := continuous_apply 1
  have hmom : ContinuousOn (fun z : Four × Angle => boostedRestPair z.1 z.2 1) S :=
    he.comp_continuousOn hpair
  have hg : ContinuousOn (fun z : Four × Angle => (boostedRestPair z.1 z.2 1, z.2)) S :=
    hmom.prodMk continuous_snd.continuousOn
  change ContinuousOn ((fun z : Space3 × Angle => mixedSpinEntry z.1 u z.2 a) ∘
    (fun z : Four × Angle => (boostedRestPair z.1 z.2 1, z.2))) S
  refine (continuousOn_mixedSpinEntry u hu a).comp hg ?_
  intro z hz
  exact (massShell_boostedRestPair z.1 hz z.2).1 1

end QG.Scalar.Scattering
