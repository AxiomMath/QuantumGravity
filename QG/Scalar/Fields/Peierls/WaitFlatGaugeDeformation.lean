import QG.Scalar.Fields.Peierls.WaitRestoredVelocity
import QG.Scalar.Fields.Peierls.WaitGaugeEulerCovariance
import QG.Scalar.Geometry.Dirichlet.AuxOrbit

/-! Identify the configuration part of the spacetime restoring deformation
with the normal and tangential ADM generator. -/

noncomputable section

open Matrix Set QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian
open scoped Classical ContDiff Topology Matrix.Norms.Frobenius BoundedContinuousFunction

namespace QG.Scalar.Fields

open QG.Scalar.Geometry QG.Scalar.Geometry.ADM
open QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry.Gauge (d4_mul linear_expansion)

set_option maxHeartbeats 900000

/-- A normal displacement `n` and spatial displacement `Y` on the leaves,
expressed as a vector in the flat ADM spacetime coordinates. -/
def flatGaugeVector (N n : Function4) (V Y : Axis → Function4) (x : ScalarModel.Four) : ScalarModel.Four :=
  let a := n x / N x
  (a, WithLp.toLp 2 fun i => Y i x - a * V i x)

/-- The bounded continuous representative of each multiplier is the
evaluation of its strong translation orbit at the spatial origin. -/
theorem contDiffOn_flatGaugeMultiplier {u : ℝ → Potential 2} {S : Set ScalarModel.Four}
    (hu : ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => auxShift p.2 ((0,u p.1) : Auxiliary 2)) S)
    (i : Option Axis) :
    ContDiffOn ℝ ∞
      (fun p : ScalarModel.Four => auxiliarySlot (realizeAux ((0,u p.1) : Auxiliary 2)) (true,i) p.2) S := by
  let E : Auxiliary 2 →L[ℝ] ℝ :=
    BoundedContinuousFunction.evalCLM ℝ (0 : Space3) ∘L
      scalarDerivativeBCF [] (by simp) ∘L slot (true,i)
  apply (E.contDiff.comp_contDiffOn hu).congr
  intro p _
  have h := auxiliarySlot_realizeAux_shift p.2 0 ((0,u p.1) : Auxiliary 2) (true,i)
  change auxiliarySlot (realizeAux ((0,u p.1) : Auxiliary 2)) (true,i) p.2 =
    scalarDerivativeBCF [] (by simp) (slot (true,i) (auxShift p.2 ((0,u p.1) : Auxiliary 2))) 0
  simpa only [auxiliarySlot_realizeAux,zero_add] using h.symm

/-- The lapse and shift turn the jointly smooth normal and tangential
correction into an actual smooth spacetime vector. -/
theorem contDiffOn_flatGaugeVector {S : Set ScalarModel.Four}
    {N n : Function4} {V Y : Axis → Function4}
    (hN : ContDiffOn ℝ ∞ N S) (hn : ContDiffOn ℝ ∞ n S)
    (hV : ∀ i, ContDiffOn ℝ ∞ (V i) S) (hY : ∀ i, ContDiffOn ℝ ∞ (Y i) S)
    (hPos : ∀ p ∈ S, N p ≠ 0) :
    ContDiffOn ℝ ∞ (flatGaugeVector N n V Y) S := by
  have hRate : ContDiffOn ℝ ∞ (fun p => n p / N p) S := hn.div hN hPos
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm
  have hSpace : ContDiffOn ℝ ∞ (fun p i => Y i p - n p / N p * V i p) S :=
    contDiffOn_pi.mpr fun i => (hY i).sub (hRate.mul (hV i))
  exact hRate.prodMk (E.contDiff.comp_contDiffOn hSpace)

private theorem d4_subtract {f g : Function4} {x : ScalarModel.Four}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Index) :
    d4 (fun q => f q - g q) i x = d4 f i x - d4 g i x := by
  simp only [d4, fderiv_fun_sub hf hg, _root_.sub_apply]

/-- For the actual spacetime Lie variation, the spatial metric changes by
the tangential metric Lie derivative plus twice the normal second form.
The derivatives of the normal displacement cancel using the mixed ADM entries. -/
theorem lie_spatial_eq_flatGaugeVector {h : ScalarModel.Four → Mat3}
    {N n : Function4} {V Y : Axis → Function4} {x : ScalarModel.Four}
    (hs : (h x).IsSymm)
    (ha : DifferentiableAt ℝ (fun q => n q / N q) x)
    (hV : ∀ k, DifferentiableAt ℝ (V k) x) (hY : ∀ k, DifferentiableAt ℝ (Y k) x)
    (i j : Axis) :
    Null.lie (admMetric h N V) (flatGaugeVector N n V Y) x i.succ j.succ =
      2 * (n x / N x) * lapseCurvature h V x i j +
        (∑ k : Axis, Y k x * d4 (fun q => h q i j) k.succ x) +
        shiftLower h Y x j i + shiftLower h Y x i j := by
  let a : Function4 := fun q => n q / N q
  have hss (k l : Axis) (q : ScalarModel.Four) : admMetric h N V q k.succ l.succ = h q k l := rfl
  have h0s (k : Axis) : admMetric h N V x 0 k.succ = ∑ l, h x k l * V l x := rfl
  have hs0 (k : Axis) : admMetric h N V x k.succ 0 = ∑ l, h x k l * V l x := rfl
  have hx0 : (fun q => at4 (flatGaugeVector N n V Y q) 0) = a := rfl
  have hxs (k : Axis) : (fun q => at4 (flatGaugeVector N n V Y q) k.succ) =
      fun q => Y k q - a q * V k q := rfl
  have hD (k : Axis) (l : Index) : d4 (fun q => Y k q - a q * V k q) l x =
      d4 (Y k) l x - (d4 a l x * V k x + a x * d4 (V k) l x) := by
    rw [d4_subtract (g := fun q => a q * V k q) (hY k) (ha.mul (hV k)),
      d4_mul (f := a) ha (hV k)]
  have hMixed (k l : Axis) :
      (∑ b, h x k b * V b x) * d4 a l.succ x +
        ∑ b, h x k b * d4 (fun q => Y b q - a q * V b q) l.succ x =
      shiftLower h Y x k l - a x * shiftLower h V x k l := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    unfold shiftLower
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [hD]; ring
  have hAdv :
      (∑ k : Axis, (Y k x - a x * V k x) * d4 (fun q => h q i j) k.succ x) =
        (∑ k : Axis, Y k x * d4 (fun q => h q i j) k.succ x) -
        a x * ∑ k : Axis, V k x * d4 (fun q => h q i j) k.succ x := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [Null.lie, Matrix.of_apply]
  rw [Fin.sum_univ_succ]
  simp only [hss, h0s, hs0, hx0, hxs, congrFun hx0 x, fun k => congrFun (hxs k) x,
    Finset.sum_add_distrib, hs.apply j]
  rw [hAdv]
  have h₁ := hMixed i j
  have h₂ := hMixed j i
  simp only [lapseCurvature, normalD]
  dsimp only [a] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

/-- The normal and tangential correction to the scalar field is its
directional derivative along the same spacetime deformation. -/
theorem lie_scalar_eq_flatGaugeVector {φ N n : Function4} {V Y : Axis → Function4} (x : ScalarModel.Four) :
    fderiv ℝ φ x (flatGaugeVector N n V Y x) =
      (n x / N x) * normalD V φ x + ∑ k : Axis, Y k x * d4 φ k.succ x := by
  rw [linear_expansion, Fin.sum_univ_succ]
  change n x / N x * d4 φ 0 x +
    (∑ k : Axis, (Y k x - n x / N x * V k x) * d4 φ k.succ x) = _
  have h :
      (∑ k : Axis, (Y k x - n x / N x * V k x) * d4 φ k.succ x) =
        (∑ k : Axis, Y k x * d4 φ k.succ x) -
        (n x / N x) * ∑ k : Axis, V k x * d4 φ k.succ x := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h, normalD]
  ring

end QG.Scalar.Fields
