import QG.Scalar.Geometry.Dirichlet.CompactHamiltonian
import QG.Geometry.Hamiltonian.Velocity
import QG.Geometry.Constraints.RateRegularity

/-! Compact potential tests extract the pointwise flat gauge equations
from the first variation of the actual stationary action. -/

noncomputable section
open MeasureTheory Matrix
open scoped ContDiff
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Canonical QG.Geometry.Hamiltonian

private theorem longitudinal_pair {B : Mat3} (hs : B.IsSymm) (ht : B.trace = 0)
    (Y : Vector3) (x : Space3) :
    dot3 B (longitudinalAt Y x) =
      2 * ∑ i, ∑ j, B i j * partialD (Y i) j x := by
  have swap : (∑ i, ∑ j, B i j * partialD (Y j) i x) =
      ∑ i, ∑ j, B i j * partialD (Y i) j x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs.apply i j]
  have cancel : (∑ i, ∑ j, B i j * (2 / 3 * kr i j * divergence Y x)) = 0 := by
    simp only [← mul_assoc, ← Finset.sum_mul]
    simp [kr, ← Finset.sum_mul, show (∑ i, B i i) = 0 from ht]
  simp only [dot3, longitudinalAt, Matrix.of_apply, longitudinal, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, cancel, sub_zero, swap, two_mul]

private theorem traceFree_zero (A : Mat3) : (traceFree A).trace = 0 := by
  simp [traceFree, Matrix.trace, kr, Axis, Finset.sum_sub_distrib]
  ring

private theorem longitudinal_trace (Y : Vector3) (x : Space3) :
    (longitudinalAt Y x).trace = 0 := by
  simp [longitudinalAt, Matrix.trace, longitudinal, divergence, kr, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Axis]
  ring

private theorem compact_longitudinal_ibp {B : Metric3} {Y : Vector3}
    (hB : MatSmooth 1 B) (hS : ∀ x, (B x).IsSymm)
    (hY : Current Y) (hK : ∀ i, HasCompactSupport (Y i)) :
    (∫ x, dot3 (B x) (longitudinalAt Y x)) =
      -2 * ∫ x, ∑ i, Y i x * ∑ j, partialD (fun r => traceFree (B r) i j) j x := by
  let A : Metric3 := fun x => traceFree (B x)
  have hA : MatSmooth 1 A := fun i j => (hB i j).sub
    ((contDiff_const.mul (ContDiff.sum fun k _ => hB k k)).div_const 3)
  have hAs (x : Space3) : (A x).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [A, traceFree, Matrix.of_apply, (hS x).apply i j, kr, eq_comm (a := j) (b := i)]
  have he (x : Space3) : dot3 (B x) (longitudinalAt Y x) =
      2 * ∑ i, ∑ j, A x i j * partialD (Y i) j x := by
    rw [← longitudinal_pair (hAs x) (traceFree_zero _)]
    exact (traceFree_pair (B x) _ (longitudinal_trace Y x)).symm
  have hc (i : Axis) : Current (fun j x => A x i j) := fun j => hA i j
  have hI (i : Axis) := divergence_ibp (hc i) (hY i) (hK i)
  have hD (i : Axis) : Continuous (fun x => ∑ j, partialD (fun r => A r i j) j x) :=
    continuous_finsetSum _ fun j _ => partialD_continuous (hA i j) j
  have hID (i : Axis) : Integrable (fun x => Y i x * ∑ j, partialD (fun r => A r i j) j x) :=
    ((hY i).continuous.mul (hD i)).integrable_of_hasCompactSupport (hK i).mul_right
  simp_rw [he, mul_comm (A _ _ _), integral_const_mul]
  rw [integral_finsetSum _ (fun i _ => (hI i).1), integral_finsetSum _ (fun i _ => hID i)]
  have hcomm (i : Axis) :
      (∫ x, ∑ j, partialD (Y i) j x * A x i j) =
        -(∫ x, Y i x * ∑ j, partialD (fun r => A r i j) j x) :=
    eq_neg_of_add_eq_zero_left (by
      have h := (hI i).2
      change (∫ x, Y i x * ∑ j, partialD (fun r => A r i j) j x) =
        -(∫ x, ∑ j, partialD (Y i) j x * A x i j) at h
      linarith only [h])
  simp_rw [hcomm, Finset.sum_neg_distrib]
  ring

/-- A smooth stationary state of the actual Dirichlet action has the
gauge-preserving lapse and shift. Each flat gauge coefficient vanishes
pointwise by an independent compact test in its conjugate potential. -/
theorem stationary_preserves_gauge {c : Constants} {y : Amp} {a : Aux}
    (hs : SmoothEnergy y) (ha : Energy.Stationary c y 0 a) :
    PreservesGauge c (Energy.data y) (Energy.potentials a) (Energy.multipliers a) := by
  let z := Energy.data y
  let p := Energy.potentials a
  let X := generator c z p (1+a.2.1) a.2.2
  let B : Metric3 := fun x => (X x).metric
  have hr := Energy.regularPoint_of_stationary ha hs
  have hN : ContDiff ℝ 1 (1 + a.2.1) :=
    contDiff_const.add ((ha.regular a.2.1 (auxiliarySlot_mem a (true,none))).1 1)
  have hV (i : Axis) : ContDiff ℝ 2 (a.2.2 i) :=
    (ha.regular (a.2.2 i) (auxiliarySlot_mem a (true,some i))).1 2
  have hB : MatSmooth 1 B := by
    intro i j
    simp only [B, X, metric_component]
    exact metricRate_smooth c z p (1+a.2.1) a.2.2 hr.metric
      (fun x => (hr.positive x).det_pos) hr.momentum hN hV i j
  have hS : ∀ x, (B x).IsSymm :=
    velocity_symmetric ⟨fun x => Matrix.isHermitian_iff_isSymm.mp (hr.positive x).1, hr.symmetric⟩ _ _
  have hD (v : Potentials) (hv : CompactPotential v) :
      (∫ x, dot3 (B x) (longitudinalAt v.Y x) - v.u x * (X x).momentum.trace) = 0 := by
    have h := stationary_potential_pair hs ha hv
    simp_rw [potential_direction hs ha hv.1.2 (fun i => (hv.2 i).2), potential_pairing_value] at h
    exact h
  have ht : (fun x => (X x).momentum.trace) = 0 := by
    apply zero_of_compact_pairings (momentum_trace_continuous hs ha)
    intro q hq hK
    have h := hD ⟨q,0⟩ ⟨⟨hK,contDiff_infty.mp hq⟩,CompactPotential.zero.2⟩
    simp only [longitudinal_zero, show ∀ M : Mat3, dot3 M 0 = 0 from fun M => by simp [dot3],
      zero_sub, integral_neg, neg_eq_zero] at h
    exact h
  have hd (i : Axis) : (fun x => ∑ j, partialD (fun r => traceFree (B r) i j) j x) = 0 := by
    have hA (i j : Axis) : ContDiff ℝ 1 (fun x => traceFree (B x) i j) :=
      (hB i j).sub ((contDiff_const.mul (ContDiff.sum fun k _ => hB k k)).div_const 3)
    apply zero_of_compact_pairings (continuous_finsetSum _ fun j _ => partialD_continuous (hA i j) j)
    intro q hq hqK
    let Y : Vector3 := fun j => if j = i then q else 0
    have hY : CompactPotential ⟨0,Y⟩ := by
      refine ⟨CompactPotential.zero.1, fun j => ?_⟩
      by_cases hj : j = i
      · simpa only [Y, ite_eq_left hj] using And.intro hqK (contDiff_infty.mp hq)
      · simpa only [Y, ite_eq_right hj, Pi.zero_apply] using (CompactPotential.zero.2 j)
    have hI := compact_longitudinal_ibp hB hS (Y := Y) (fun j => (hY.2 j).2 1)
      (fun j => (hY.2 j).1)
    have hz := hD ⟨0,Y⟩ hY
    simp only [Pi.zero_apply, zero_mul, sub_zero] at hz
    rw [hz] at hI
    simp only [Y, ite_apply, ite_mul, Pi.zero_apply, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hI
    exact (mul_eq_zero.mp hI.symm).resolve_left (by norm_num)
  funext ⟨i,x⟩
  rcases i with _ | i
  · change gaugeTrace c z p (1+a.2.1) a.2.2 x = 0
    rw [← momentum_trace]
    exact congrFun ht x
  · change gaugeShift c z p (1+a.2.1) a.2.2 i x = 0
    rw [← metric_div]
    exact congrFun (hd i) x

end QG.Scalar.Geometry
