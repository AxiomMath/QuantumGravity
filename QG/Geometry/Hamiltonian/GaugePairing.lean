import QG.Geometry.Hamiltonian.GraphGenerator

/-! Pair a gauge-preserving metric velocity with a longitudinal
momentum variation on the whole Euclidean end. -/

noncomputable section
open Matrix MeasureTheory
namespace QG.Geometry.Hamiltonian
open ScalarModel

theorem trace_pair (A : Mat3) : dot3 A 1 = A.trace := by
  simp [dot3, Matrix.one_apply, Matrix.trace]

theorem traceFree_pair (A B : Mat3) (hb : B.trace = 0) :
    dot3 (traceFree A) B = dot3 A B := by
  have he : traceFree A = A - (A.trace / 3) • (1 : Mat3) := by
    ext i j
    change A i j - kr i j * (∑ k, A k k) / 3 = A i j - (A.trace / 3) * kr i j
    simp only [Matrix.trace, Matrix.diag_apply]
    ring
  rw [he, dot3_sub_left, dot3_scale, dot3_comm 1 B, trace_pair, hb, mul_zero, sub_zero]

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

private def flux (B : Metric3) (Y : Vector3) (j : Axis) (x : Space3) :=
  ∑ i, Y i x * B x i j

private theorem flux_div {B : Metric3} {Y : Vector3} (hm : MatSmooth 1 B)
    (hd : ∀ i x, ∑ j, entryD B j i j x = 0)
    (hY : ∀ i, EndField (Y i)) (x : Space3) :
    divergence (flux B Y) x = ∑ i, ∑ j, B x i j * partialD (Y i) j x := by
  have h₁ (i : Axis) := (hY i).smooth.differentiable (by decide) x
  have h₂ (i j : Axis) := hm.differentiable le_rfl i j x
  have he (j : Axis) : partialD (flux B Y j) j x =
      ∑ i, (Y i x * entryD B j i j x + B x i j * partialD (Y i) j x) := by
    unfold flux
    rw [partialD_sum _ (f := fun i y => Y i y * B y i j)
      (fun i _ => (h₁ i).mul (h₂ i j))]
    exact Finset.sum_congr rfl fun i _ => partialD_mul (h₁ i) (h₂ i j) _
  rw [divergence]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hd, mul_zero, zero_add]

private theorem flux_zero {B : Metric3} {Y : Vector3} (hB : MatSmooth 1 B)
    (hF : ∀ i j, Falls 7 (fun x => B x i j)) (hD : ∀ i x, ∑ j, entryD B j i j x = 0)
    (hY : ∀ i, EndField (Y i)) :
    Integrable (divergence (flux B Y)) ∧ (∫ x, divergence (flux B Y) x) = 0 := by
  have hrow (i : Axis) : Falls 14 (fun x => ∑ j, B x i j * partialD (Y i) j x) :=
    Falls.sum Finset.univ fun j _ => Falls.mul (d := 7) (e := 7)
      (f := fun x => B x i j) (g := partialD (Y i) j) (hF i j) ((hY i).gradient j)
  have hi : Integrable (divergence (flux B Y)) := by
    rw [funext (flux_div hB hD hY)]
    exact (Falls.sum Finset.univ fun i _ => hrow i).integrable (by decide)
  have hc : Current (flux B Y) := fun j =>
    ContDiff.sum fun i _ => ((hY i).smooth.of_le (by norm_num)).mul (hB i j)
  have hf (j : Axis) : Falls 10 (flux B Y j) :=
    Falls.sum Finset.univ fun i _ => Falls.mul (d := 3) (e := 7)
      (f := Y i) (g := fun x => B x i j) (hY i).field (hF i j)
  exact ⟨hi, divergence_zero (v := flux B Y) hc hf hi⟩

private theorem traceFree_zero (A : Mat3) : (traceFree A).trace = 0 := by
  simp [traceFree, Matrix.trace, kr, Axis, Finset.sum_sub_distrib]
  ring

private theorem longitudinal_trace (Y : Vector3) (x : Space3) :
    (longitudinalAt Y x).trace = 0 := by
  simp [longitudinalAt, Matrix.trace, longitudinal, divergence, kr, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Axis]
  ring

theorem gauge_longitudinal {X : Space3 → Direction} {Y : Vector3}
    (hm : RegularVelocity X) (hs : ∀ x, (X x).metric.IsSymm)
    (hg : TangentToGauge X) (hY : ∀ i, EndField (Y i)) :
    let A := fun x => dot3 (X x).metric (longitudinalAt Y x)
    Integrable A ∧ (∫ x, A x) = 0 := by
  intro A
  let B : Metric3 := fun x => traceFree (X x).metric
  have hB : MatSmooth 1 B := fun i j => (hm i j).1.sub
    ((contDiff_const.mul (ContDiff.sum fun k _ => (hm k k).1)).div_const _)
  have hF (i j : Axis) : Falls 7 (fun x => B x i j) :=
    (hm i j).2.sub (((Falls.sum _ fun k _ => (hm k k).2).scale (kr i j)).div_const _)
  have hS (x) : (B x).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [B, traceFree, Matrix.of_apply, (hs x).apply i j, kr, eq_comm (a := j) (b := i)]
  have hD (i x) : ∑ j, entryD B j i j x = 0 := hg.2 i x
  have he : A = fun x => 2 * divergence (flux B Y) x := by
    funext x
    rw [flux_div hB hD hY, ← longitudinal_pair (hS x) (traceFree_zero _)]
    exact (traceFree_pair (X x).metric _ (longitudinal_trace Y x)).symm
  obtain ⟨hi, hz⟩ := flux_zero hB hF hD hY
  rw [he]
  exact ⟨hi.const_mul 2, by rw [integral_const_mul, hz, mul_zero]⟩

end QG.Geometry.Hamiltonian
