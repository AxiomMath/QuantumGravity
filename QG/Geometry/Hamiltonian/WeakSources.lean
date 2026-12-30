import QG.Geometry.Hamiltonian.WeakFields

/-! The bulk curvature and kinetic densities have uniformly controlled
quadratic parts. In the scalar test the linear divergence has already
been removed. Each remaining term gains one small coefficient. -/

noncomputable section
open Matrix
namespace QG.Geometry
open ScalarModel

namespace Weak

variable (c : Constants)

theorem lowered (i j : Axis) :
    Weak c 1 (fun z x => (solvedMetric c z x * solvedMomentum c z x * solvedMetric c z x) i j)
      (fun z x => solvedMomentum c z x i j) := by
  apply (Weak.sum Finset.univ fun l _ =>
      (Weak.sum Finset.univ fun k _ => (metric_entry c i k).mul (momentum c k l)).mul
        (metric_entry c l j)).congr
  · exact fun _ _ => rfl
  · intro z x
    simp [kr]

theorem trace :
    Weak c 1 (fun z x => dot3 (solvedMetric c z x) (solvedMomentum c z x)) (fun _ _ => 0) := by
  apply (Weak.sum Finset.univ fun i _ => Weak.sum Finset.univ fun j _ =>
    (metric_entry c i j).mul (momentum c i j)).congr
  · exact fun _ _ => rfl
  · intro z x
    simp [kr, solvedMomentum, trace_piTensor]

theorem momentum_energy :
    Weak c 2 (fun z x =>
      let P := solvedMomentum c z x
      let h := solvedMetric c z x
      c.gamma / Real.sqrt h.det * (dot3 P (h * P * h) - (dot3 h P)^2/2))
      (fun z x => c.gamma * dot3 (solvedMomentum c z x) (solvedMomentum c z x)) := by
  have h := (Weak.sum Finset.univ fun i _ => Weak.sum Finset.univ fun j _ =>
    (momentum c i j).mul (lowered c i j)).sub ((trace c).sq.div_const 2)
  apply (((inv_volume c).scale c.gamma).mul h).congr
  · intro z x
    simp only [div_eq_mul_inv, dot3]
  · intro z x
    simp [dot3]

theorem kinetic_energy :
    Weak c 2 (fun z => kinetic c z (einsteinSolve c z))
      (fun z x => c.gamma * dot3 (solvedMomentum c z x) (solvedMomentum c z x) +
        (z.2.2 x)^2 / 2 + gradientSquare z.1.2 x / 2) := by
  have hp := (pi c).sq.mul ((inv_volume c).mul_const (2:ℝ)⁻¹)
  have hq := ((volume c).div_const 2).mul (Weak.sum Finset.univ fun i _ =>
    Weak.sum Finset.univ fun j _ => ((inverse c i j).mul (phi c i)).mul (phi c j))
  apply (((momentum_energy c).add hp).add hq).congr
  · intro z x
    simp only [kinetic, solvedMetric, solvedMomentum, div_eq_mul_inv, _root_.mul_inv_rev]
  · intro z x
    simp [kr, gradientSquare, pow_two]
    ring

theorem bulk :
    Weak c 2 (fun z => bulkEnergy c z (einsteinSolve c z))
      (fun z => quadraticBulk c z (einsteinSolve c z)) := by
  apply (kinetic_energy c).sub
  apply Weak.div_const
  unfold connBulk
  exact Weak.sum _ fun i _ => Weak.sum _ fun j _ => (density c i j).mul
    (Weak.sum _ fun k _ => Weak.sum _ fun l _ =>
      ((connection c k j l).mul (connection c l i k)).sub
        ((connection c k k l).mul (connection c l i j)))

theorem vector (i : Axis) :
    Weak c 2 (fun z => vectorSource c z (einsteinSolve c z) i)
      (fun z => vectorSource c z (einsteinSolve c z) i) := by
  have ha := (Weak.sum Finset.univ fun k _ => Weak.sum Finset.univ fun l _ =>
    (connection c i k l).mul (momentum c k l)).mul_const (-1)
  have hb := ((pi c).mul (Weak.sum Finset.univ fun j _ =>
    (inverse c i j).mul (phi c j))).div_const 2
  exact (ha.add hb).refl

theorem tested :
    Weak c 2 (fun z => testedSource c z (einsteinSolve c z)) (fun _ _ => 0) := by
  have hu := ((u c).scale (c.gamma/2)).mul (bulk c)
  have hv := (Weak.sum Finset.univ fun i _ => (du c i).mul (flux c i)).div_const 2
  have hw := Weak.sum Finset.univ fun i _ => (Y c i).mul (vector c i)
  apply ((hu.add hv).sub hw).congr
  · exact fun _ _ => rfl
  · intro z x
    simp

end Weak
end QG.Geometry
