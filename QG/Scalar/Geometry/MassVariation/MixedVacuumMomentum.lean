import QG.Scalar.Geometry.MassVariation.NonnegativeVacuum
import QG.Scalar.Geometry.MassVariation.MassRayScalarTranslationLimit
import QG.Scalar.Geometry.Dirichlet.StationaryConstraints

/-! The mixed canonical momentum constraint has a polynomial jet limit.
No uniform metric lower bound is needed for this multiplier equation. -/

noncomputable section
open Filter MeasureTheory
open scoped ContDiff Topology
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Canonical

def mixedMomentumSource (h P : Metric3) (π φd : Function3) (i : Axis) (x : Space3) : ℝ :=
  π x * φd x + ∑ k, ∑ l, P x k l * entryD h i k l x

/-- Pointwise shift constraint for the actual mixed canonical stationary
action. The compact test does not vary the physical lapse or shift. -/
theorem mixed_stationary_momentum_equation {c : Constants} {y : Amp} {a : Aux}
    (hs : Energy.Stationary c y 0 a)
    (hh : MatSmooth 2 (spatialMetric c y a)) (hP : MatSmooth 1 (spatialMomentum c y a))
    (hπ : Continuous (velocity y sc)) (hφ : ContDiff ℝ 1 (position y sc))
    (i : Axis) (x : Space3) :
    let h := spatialMetric c y a
    let P := spatialMomentum c y a
    2 * divergence (momentumVector h P i) x =
      mixedMomentumSource h P (velocity y sc) (partialD (position y sc) i) i x := by
  let h := spatialMetric c y a
  let P := spatialMomentum c y a
  let V := momentumVector h P i
  let B := mixedMomentumSource h P (velocity y sc) (partialD (position y sc) i) i
  have hV : Current V := fun j => ContDiff.sum fun k _ => (hh i k).of_le (by decide)
    |>.mul (hP k j)
  have hB : Continuous B := (hπ.mul (partialD_continuous hφ i)).add
    (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
      (hP k l).continuous.mul (partialD_continuous ((hh k l).of_le (by decide)) i))
  have hD : Continuous (divergence V) := continuous_finsetSum _ fun j _ =>
    partialD_continuous (hV j) j
  have h₂D : Continuous (fun z => 2 * divergence V z) := continuous_const.mul hD
  have hEq : B =ᵐ[volume] fun z => 2 * divergence V z := by
    apply ae_eq_of_integral_contDiff_smul_eq hB.locallyIntegrable h₂D.locallyIntegrable
    intro g hg hgc
    obtain ⟨hI, hIBP⟩ := divergence_ibp hV (hg.of_le (by simp)) hgc
    have hBg : Integrable (fun x => g x * B x) :=
      (hg.continuous.mul hB).integrable_of_hasCompactSupport hgc.mul_right
    have hShift (z : Space3) : Energy.shift c (Energy.data y) (Energy.potentials a) i g z =
      g z * B z + 2 * ∑ j, partialD g j z * V j z := by
      unfold Energy.shift
      rw [Energy.metric_data, Energy.momentum_data]
      rfl
    have hS := (hBg.add (hI.const_mul 2)).congr (.of_forall fun z => (hShift z).symm)
    have hz := stationary_shift_compact hs i (fun n => hg.of_le (by simp)) hgc hS
    simp_rw [hShift] at hz
    rw [integral_add hBg (hI.const_mul 2), integral_const_mul] at hz
    change (∫ z, g z * B z) = ∫ z, g z * (2 * divergence V z)
    simp_rw [mul_left_comm (g _) (2 : ℝ)]
    rw [integral_const_mul]
    linarith only [hz, hIBP]
  exact congrFun (Measure.eq_of_ae_eq hEq hB h₂D) x |>.symm

private theorem momentumVector_partialD {h P : Metric3} (hh : MatSmooth 1 h) (hp : MatSmooth 1 P)
    (i j k : Axis) (x : Space3) :
    partialD (momentumVector h P i j) k x =
      ∑ l, (h x i l * entryD P k l j x + P x l j * entryD h k i l x) := by
  unfold momentumVector
  let f (l : Axis) (z : Space3) := h z i l * P z l j
  change partialD (fun z => ∑ l, f l z) k x = _
  rw [partialD_sum Finset.univ (fun l _ => ((hh i l).mul (hp l j)).differentiable one_ne_zero x) k]
  apply Finset.sum_congr rfl
  intro l _
  exact partialD_mul ((hh i l).differentiable one_ne_zero x) ((hp l j).differentiable one_ne_zero x) k

/-- The mixed shift equations pass to a conformal vacuum using the
order-zero and order-one jets of the actual metric and momentum. -/
theorem conformal_vacuum_momentum_of_mixed_jet_limit
    {N : Type*} {F : Filter N} [NeBot F]
    (H P : N → Metric3) (h : Function3) (Y : Vector3)
    (hh : ∀ n, MatSmooth 1 (H n)) (hp : ∀ n, MatSmooth 1 (P n))
    (hs : ContDiff ℝ 1 h) (hy : ∀ k, ContDiff ℝ 2 (Y k))
    (π : N → Function3) (φd : N → Vector3)
    (hH : ∀ i j x, Tendsto (fun n => H n x i j) F (𝓝 (h x * kr i j)))
    (hHd : ∀ i j k x, Tendsto (fun n => entryD (H n) k i j x) F
      (𝓝 (partialD h k x * kr i j)))
    (hP : ∀ i j x, Tendsto (fun n => P n x i j) F (𝓝 (radialLongitudinal Y x i j)))
    (hPd : ∀ i j k x, Tendsto (fun n => entryD (P n) k i j x) F
      (𝓝 (entryD (radialLongitudinal Y) k i j x)))
    (hπ : ∀ x, Tendsto (fun n => π n x) F (𝓝 0))
    (hφ : ∀ i x, Tendsto (fun n => φd n i x) F (𝓝 0))
    (hEq : ∀ n i x, 2 * divergence (momentumVector (H n) (P n) i) x =
      mixedMomentumSource (H n) (P n) (π n) (φd n i) i x) :
    ∀ i x, (∑ j, partialD (fun z => (h z • radialLongitudinal Y z) i j) j x) = 0 := by
  let M : Metric3 := fun x => h x • (1 : Mat3)
  let A : Metric3 := radialLongitudinal Y
  have hMs (i j : Axis) : ContDiff ℝ 1 (fun x => M x i j) := by
    simpa only [M, Matrix.smul_apply, smul_eq_mul] using hs.mul
      (contDiff_const (c := ((1 : Mat3) i j)))
  have hAs (i j : Axis) : ContDiff ℝ 1 (fun x => A x i j) := by
    simp only [A, radialLongitudinal, Matrix.of_apply]
    exact ((partialD_smooth (hy i) j).add (partialD_smooth (hy j) i)).sub
      (contDiff_const.mul (ContDiff.sum fun l _ => partialD_smooth (hy l) l))
  have hMEntry (i j : Axis) (x : Space3) : M x i j = h x * kr i j := by
    simp [M, kr, Matrix.one_apply, mul_ite]
  have hMD (i j k : Axis) (x : Space3) : entryD M k i j x = partialD h k x * kr i j := by
    unfold entryD
    simp_rw [hMEntry]
    rw [show (fun z => h z * kr i j) = fun z => kr i j * h z from funext fun z => mul_comm ..,
      partialD_scale, mul_comm]
  have hV (i j k : Axis) (x : Space3) : Tendsto
      (fun n => partialD (momentumVector (H n) (P n) i j) k x) F
      (𝓝 (partialD (momentumVector M A i j) k x)) := by
    simp_rw [momentumVector_partialD (hh _) (hp _), momentumVector_partialD hMs hAs,
      hMEntry, hMD]
    exact tendsto_finsetSum Finset.univ fun l _ =>
      ((hH i l x).mul (hPd l j k x)).add ((hP l j x).mul (hHd i l k x))
  intro i x
  have hLeft : Tendsto (fun n => 2 * divergence (momentumVector (H n) (P n) i) x) F
      (𝓝 (2 * divergence (momentumVector M A i) x)) :=
    (tendsto_finsetSum Finset.univ fun j _ => hV i j j x).const_mul 2
  have hRight : Tendsto (fun n => mixedMomentumSource (H n) (P n) (π n) (φd n i) i x) F
      (𝓝 (0 * 0 + ∑ k, ∑ l, A x k l * (partialD h i x * kr k l))) :=
    ((hπ x).mul (hφ i x)).add (tendsto_finsetSum Finset.univ fun k _ =>
      tendsto_finsetSum Finset.univ fun l _ => (hP k l x).mul (hHd k l i x))
  have hBZero : (0 : ℝ) * 0 + ∑ k, ∑ l, A x k l * (partialD h i x * kr k l) = 0 := by
    have hContract : (∑ k, ∑ l, A x k l * kr k l) = (A x).trace := by
      norm_num [kr, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
    calc
      _ = partialD h i x * (∑ k, ∑ l, A x k l * kr k l) := by
        simp only [zero_mul, zero_add, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := by rw [hContract, radialLongitudinal_trace, mul_zero]
  have he := tendsto_nhds_unique hLeft ((hBZero ▸ hRight).congr fun n => (hEq n i x).symm)
  have hEqM (j : Axis) : momentumVector M A i j = fun z => (h z • A z) i j := by
    funext z
    change (M z * A z) i j = _
    rw [show M z = h z • (1 : Mat3) from rfl, Matrix.smul_mul, Matrix.one_mul]
  simp only [divergence, hEqM] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

end QG.Scalar.Geometry
