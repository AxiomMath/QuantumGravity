import QG.Geometry.Constraints.GaugeExpression
import QG.Geometry.Constraints.MatrixCalc

/-! Spatial differentiability of the weighted metric, momentum and metric rate. -/

noncomputable section

namespace QG.Geometry
open ScalarModel

theorem weighted_spatial_smooth {s : ℕ} (Z : FreeData s) (p : Unknown s) (c : Constants) :
    MatSmooth (s+2) ((readData Z).metric c (readPotential p)) ∧
    MatSmooth (s+1) ((readData Z).momentum c (readPotential p)) := by
  have hY (i j : Axis) : ContDiff ℝ (s+1 : ℕ) (partialD ((readPotential p).Y j) i) :=
    partialD_smooth (m := s+1) (sobValue_smooth _ _ (p.2 j)) i
  constructor
  · intro i j
    exact ((contDiff_const.add (sobValue_smooth _ _ p.1)).mul contDiff_const).add
      (contDiff_const.mul (sobValue_smooth _ _ (Z.1.1 i j)))
  · intro i j
    exact ((((sobValue_smooth _ _ (Z.2.1 i j)).div_const c.kappa).add (hY i j)).add
      (hY j i)).sub (contDiff_const.mul (ContDiff.sum fun k _ => hY k k))

theorem metricRate_smooth (c : Constants) (z : Fields) (p : Potentials) (n : Function3)
    (V : Vector3) (hh : MatSmooth 2 (z.metric c p))
    (hd : ∀ x, 0 < (z.metric c p x).det) (hP : MatSmooth 1 (z.momentum c p))
    (hn : ContDiff ℝ 1 n) (hV : ∀ i, ContDiff ℝ 2 (V i)) :
    MatSmooth 1 (fun x => Matrix.of fun i j => metricRate c z p n V i j x) := by
  have hh₁ := hh.of_le (by decide : 1 ≤ 2)
  have hdet : ContDiff ℝ 1 (fun x => (z.metric c p x).det) := by
    simp only [Matrix.det_apply', Fin.prod_univ_three]
    exact ContDiff.sum fun σ _ =>
      contDiff_const.mul (((hh₁ (σ 0) 0).mul (hh₁ (σ 1) 1)).mul (hh₁ (σ 2) 2))
  have hvol := hdet.sqrt (fun x => (hd x).ne')
  have htr : ContDiff ℝ 1 (fun x => dot3 (z.metric c p x) (z.momentum c p x)) := by
    unfold dot3
    exact ContDiff.sum fun a _ => ContDiff.sum fun b _ => (hh₁ a b).mul (hP a b)
  have htriple := (hh₁.mul hP).mul hh₁
  have hV₁ (i : Axis) : ContDiff ℝ 1 (V i) := (hV i).of_le (by decide)
  intro i j
  have hnormal : ContDiff ℝ 1 (fun x => normalSpeed c z p i j x) := by
    unfold normalSpeed
    exact (contDiff_const.mul ((htriple i j).sub (((hh₁ i j).mul htr).div_const 2))).div
      hvol (fun x => (Real.sqrt_pos.2 (hd x)).ne')
  have hlie : ContDiff ℝ 1 (fun x => lieMetric (z.metric c p) V i j x) := by
    unfold lieMetric
    exact ContDiff.sum fun k _ =>
      (((hV₁ k).mul (hh.diff k i j)).add ((hh₁ k j).mul (partialD_smooth (hV k) i))).add
        ((hh₁ i k).mul (partialD_smooth (hV k) j))
  exact (hn.mul hnormal).add hlie

end QG.Geometry
