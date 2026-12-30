import QG.Geometry.Hamiltonian.CurvatureDifference
import QG.Geometry.Hamiltonian.BulkTests

/-! The integrated two-metric curvature difference after the ADM subtraction. -/

noncomputable section

open Matrix MeasureTheory

namespace QG.Geometry

open ScalarModel

def shiftCurv (h g : Metric3) (x : Space3) : ℝ :=
  dot3 (densInv h x - densInv g x) (Matrix.of (ricci3 g x)) +
    connBulk (densInv h x) (fun a i j => gamma3 h x a i j - gamma3 g x a i j)

private theorem admVector_flatTrace {h : Metric3} (hm : MatSmooth 2 h)
    (hs : ∀ x, (h x).IsSymm) :
    Current (admVector h) ∧ ∀ x, divergence (admVector h) x = ∑ i, flatRicci h i i x := by
  let T : Vector3 := fun i => partialD (fun y => ∑ j, h y j j) i
  have hSplit : admVector h = flatDiv h - T := by
    funext i x
    simp only [admVector, flatDiv, T, Pi.sub_apply, entryD]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (fun y => h y i j) = (fun y => h y j i) from funext fun y => (hs y).apply j i]
  have hDiv : Current (flatDiv h) :=
    fun i => ContDiff.sum fun j _ => partialD_smooth (m := 1) (hm j i) j
  have hT : Current T :=
    fun i => partialD_smooth (m := 1) (ContDiff.sum fun j _ => hm j j) i
  refine ⟨hSplit ▸ hDiv.sub hT, fun x => ?_⟩
  rw [hSplit, Current.div_sub hDiv hT, flatRicci_trace hm (fun y i j => (hs y).apply j i)]
  rfl

/-- The integrated curvature remainders differ by the Ricci and squared connection terms
from the exact two-metric curvature identity. -/
theorem integral_curvatureRemainder_sub {h g : Metric3}
    (hm : MatSmooth 2 h) (hs : ∀ x, (h x).IsSymm) (hp : ∀ x, 0 < (h x).det)
    (hh : MetricEnd h) (hi : MetricEnd (fun x => (h x)⁻¹))
    (hv : EndApprox 0 (fun x => Real.sqrt (h x).det) (fun _ => 1))
    (gm : MatSmooth 2 g) (gs : ∀ x, (g x).IsSymm) (gp : ∀ x, 0 < (g x).det)
    (gh : MetricEnd g) (gi : MetricEnd (fun x => (g x)⁻¹))
    (gv : EndApprox 0 (fun x => Real.sqrt (g x).det) (fun _ => 1))
    (hInt : Integrable (curvatureRemainder h)) (gInt : Integrable (curvatureRemainder g))
    (sInt : Integrable (shiftCurv h g)) :
    (∫ x, curvatureRemainder h x) = (∫ x, curvatureRemainder g x) + ∫ x, shiftCurv h g x := by
  let K : Vector3 := fun k x => connFlux (densInv h x - densInv g x) (gamma3 g x) k
  let J : Vector3 := excessFlux h - excessFlux g - K
  have hEnd := excessFlux_end hm hs hp hh hi hv
  have gEnd := excessFlux_end gm gs gp gh gi gv
  have admH := admVector_flatTrace hm hs
  have admG := admVector_flatTrace gm gs
  have hDiffSmooth (i j : Axis) : ContDiff ℝ 1 (fun x => (densInv h x - densInv g x) i j) :=
    ((densInv_smooth hm hp) i j).sub ((densInv_smooth gm gp) i j)
  have hGammaSmooth (a i j : Axis) : ContDiff ℝ 1 (fun x => gamma3 g x a i j) :=
    christ_smooth gm gp i a j
  have hK : Current K := fun k =>
    (ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hDiffSmooth i j).mul (hGammaSmooth k i j)).sub
      (ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hDiffSmooth i k).mul (hGammaSmooth j i j))
  have hDensEnd {m : Metric3} (mi : MetricEnd (fun x => (m x)⁻¹))
      (mv : EndApprox 0 (fun x => Real.sqrt (m x).det) (fun _ => 1)) (i j : Axis) :
      EndApprox 0 (fun x => densInv m x i j) (fun _ => kr i j) :=
    (mv.mul (mi.value i j)).congr (fun _ => rfl) (fun _ => one_mul _)
  have hDiffFalls (i j : Axis) : Falls 3 (fun x => (densInv h x - densInv g x) i j) := by
    simpa only [Matrix.sub_apply, sub_self, sub_zero] using
      ((hDensEnd hi hv i j).sub (hDensEnd gi gv i j)).error
  have hGammaFalls (a i j : Axis) : Falls 7 (fun x => gamma3 g x a i j) :=
    (gh.connection gi a i j).bound
  have hKFalls (k : Axis) : Falls 10 (K k) :=
    (Falls.sum _ fun i _ => Falls.sum _ fun j _ => (hDiffFalls i j).mul (hGammaFalls k i j)).sub
      (Falls.sum _ fun i _ => Falls.sum _ fun j _ => (hDiffFalls i k).mul (hGammaFalls j i j))
  have hJ : Current J := (hEnd.1.sub gEnd.1).sub hK
  have hJFalls (k : Axis) : Falls 10 (J k) := ((hEnd.2 k).sub (gEnd.2 k)).sub (hKFalls k)
  have hFlux : (fun k x => connFlux (densInv h x)
      (fun a i j => gamma3 h x a i j - gamma3 g x a i j) k) =
      J + (admVector h - admVector g) := by
    funext k x
    simp only [J, K, Pi.add_apply, Pi.sub_apply, excessFlux, connFlux, Matrix.sub_apply,
      mul_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  have hRem : divergence J =
      fun x => curvatureRemainder h x - curvatureRemainder g x - shiftCurv h g x := by
    funext x
    have he := curvatureVolume_sub_eq hm gm hs gs hp gp x
    dsimp only at he
    rw [hFlux, Current.div_add hJ (admH.1.sub admG.1), Current.div_sub admH.1 admG.1] at he
    simp only [curvatureRemainder, ← admH.2 x, ← admG.2 x, shiftCurv, dot3,
      Matrix.sub_apply, Matrix.of_apply]
    linarith only [he]
  have hz := divergence_zero hJ hJFalls (by rw [hRem]; exact (hInt.sub gInt).sub sInt)
  rw [hRem] at hz
  change (∫ x, (curvatureRemainder h - curvatureRemainder g) x - shiftCurv h g x) = 0 at hz
  rw [integral_sub (hInt.sub gInt) sInt] at hz
  change (∫ x, curvatureRemainder h x - curvatureRemainder g x) - (∫ x, shiftCurv h g x) = 0 at hz
  rw [integral_sub hInt gInt] at hz
  linarith only [hz]

end QG.Geometry
