import QG.Geometry.Constraints.StressAlgebra
import QG.Geometry.Constraints.FluxCalc
import QG.Geometry.Hamiltonian.CurvatureBulk

/-! Lie derivatives of a covariant metric and a weight-one
contravariant momentum, paired over all ordered indices. -/

noncomputable section
open Matrix
namespace QG.Geometry.Hamiltonian
open ScalarModel

def metricLie (h : Metric3) (V : Vector3) (x : Space3) : Mat3 :=
  Matrix.of fun i j => lieMetric h V i j x

def momentumLie (P : Metric3) (V : Vector3) (x : Space3) : Mat3 :=
  Matrix.of fun i j => ∑ k, (V k x * entryD P k i j x + partialD (V k) k x * P x i j -
    P x k j * partialD (V i) k x - P x i k * partialD (V j) k x)

def stretch (h P : Metric3) (V : Vector3) (x : Space3) :=
  ∑ k, ∑ i, momentumVector h P k i x * partialD (V k) i x

theorem sum_cycle (F : Axis → Axis → Axis → ℝ) :
    (∑ i, ∑ j, ∑ k, F i j k) = ∑ k, ∑ i, ∑ j, F i j k := by
  rw [Finset.sum_comm (f := fun k i => ∑ j, F i j k)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

private theorem twice {F G : Axis → Axis → Axis → ℝ}
    (e : ∀ i j k, G i j k = F j i k) :
    (∑ i, ∑ j, ∑ k, F i j k) + (∑ i, ∑ j, ∑ k, G i j k) =
      2 * ∑ i, ∑ j, ∑ k, F i j k := by
  rw [two_mul, Finset.sum_comm (f := fun i j => ∑ k, G i j k)]
  simp_rw [e]

variable {h P : Metric3} {x : Space3}
  (hs : (h x).IsSymm) (ht : (P x).IsSymm) (V : Vector3)

include hs ht

theorem metricLie_pair :
    dot3 (metricLie h V x) (P x) =
      (∑ k, V k x * ∑ i, ∑ j, P x i j * entryD h k i j x) + 2 * stretch h P V x := by
  let F := fun i j k => h x k j * partialD (V k) i x * P x i j
  let G := fun i j k => h x i k * partialD (V k) j x * P x i j
  have he : ∀ i j k, G i j k = F j i k := fun i j k => by
    simp only [F, G, hs.apply i k, ht.apply i j]
  have hF : (∑ i, ∑ j, ∑ k, F i j k) = stretch h P V x := by
    rw [sum_cycle]
    simp only [stretch, momentumVector, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by unfold F; rw [ht.apply i j]; ring
  simp only [dot3, metricLie, Matrix.of_apply, lieMetric, Finset.sum_mul, add_mul,
    Finset.sum_add_distrib]
  rw [add_assoc, twice he, hF, sum_cycle]
  simp only [Finset.mul_sum, mul_assoc, mul_comm (entryD ..) (P x _ _)]

theorem momentumLie_pair :
    dot3 (momentumLie P V x) (h x) =
      (∑ k, ∑ i, ∑ j, (V k x * entryD P k i j x + partialD (V k) k x * P x i j) * h x i j) -
      2 * stretch h P V x := by
  let F := fun i j k => P x k j * partialD (V i) k x * h x i j
  let G := fun i j k => P x i k * partialD (V j) k x * h x i j
  have he : ∀ i j k, G i j k = F j i k := fun i j k => by
    simp only [F, G, hs.apply i j, ht.apply i k]
  have hF : (∑ i, ∑ j, ∑ k, F i j k) = stretch h P V x := by
    simp only [stretch, momentumVector, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
      unfold F
      rw [ht.apply k j]
      ring
  simp only [dot3, momentumLie, Matrix.of_apply, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
  rw [sub_sub, twice he, hF, sum_cycle]

omit hs ht in
theorem dot_smooth (hh : MatSmooth 1 h) (hp : MatSmooth 1 P) :
    ContDiff ℝ 1 (fun y => dot3 (P y) (h y)) :=
  ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hp i j).mul (hh i j)

def transport (V : Vector3) (f : Function3) (i : Axis) (x : Space3) := V i x * f x

omit hs ht in
theorem transport_div {f : Function3} (hv : Current V) (hf : ContDiff ℝ 1 f) (x : Space3) :
    divergence (transport V f) x =
      (∑ i, V i x * partialD f i x) + divergence V x * f x := by
  rw [divergence, divergence, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mul_comm (partialD (V i) i x)]
    exact partialD_mul ((hv i).differentiable one_ne_zero x) (hf.differentiable one_ne_zero x) _

theorem lie_pair (hh : MatSmooth 1 h) (hp : MatSmooth 1 P) (hv : Current V) :
    dot3 (metricLie h V x) (P x) + dot3 (momentumLie P V x) (h x) =
      divergence (transport V (fun y => dot3 (P y) (h y))) x := by
  have hd (k : Axis) : partialD (fun y => dot3 (P y) (h y)) k x =
      ∑ i, ∑ j, (P x i j * entryD h k i j x + h x i j * entryD P k i j x) :=
    partialD_sum_products (f := fun i j y => P y i j) (g := fun i j y => h y i j)
      (fun i j => hp.differentiable le_rfl i j x)
      (fun i j => hh.differentiable le_rfl i j x) k
  rw [metricLie_pair hs ht, momentumLie_pair hs ht,
    transport_div V hv (dot_smooth hh hp), ← add_sub_assoc, add_right_comm, add_sub_cancel_right]
  simp_rw [hd]
  rw [divergence, Finset.sum_mul]
  simp only [dot3, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end QG.Geometry.Hamiltonian
