import QG.Scalar.Fields.Peierls.WaitAuxiliaryADMComparison
import QG.Scalar.Fields.Peierls.WaitAuxiliaryChartProbe
import QG.Scalar.Fields.Peierls.WaitAuxiliaryDefectDensity
import QG.Scalar.Fields.Peierls.WaitLegendreMomentum

/-! Evaluate the exact off-shell pairing on ADM momenta reconstructed
from the metric and scalar velocities. -/

noncomputable section

open Filter MeasureTheory Matrix Set
open scoped Classical ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Canonical Canonical.BH.RegularFlow QG.Geometry QG.Geometry.Hamiltonian
open QG.Scalar.Geometry QG.Scalar.Geometry.ADM QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1900000

/-- Change the momentum fields while keeping the spatial metric, scalar
configuration and fixed chart potentials. -/
def fieldsWithMomenta (c : Constants) (z : Fields) (p : Potentials) (P : Metric3)
    (π : Function3) : Fields :=
  { z with
    p := fun i j r => c.kappa * (P r i j - longitudinal p.Y i j r)
    pi := π }

@[simp] theorem fieldsWithMomenta_metric (c : Constants) (z : Fields) (p : Potentials)
    (P : Metric3) (π : Function3) :
    (fieldsWithMomenta c z p P π).metric c p = z.metric c p := rfl

@[simp] theorem fieldsWithMomenta_momentum (c : Constants) (z : Fields) (p : Potentials)
    (P : Metric3) (π : Function3) :
    (fieldsWithMomenta c z p P π).momentum c p = P := by
  funext r
  ext i j
  simp only [fieldsWithMomenta, Fields.momentum, Matrix.of_apply,
    mul_div_cancel_left₀ _ (kappa_pos c).ne', longitudinal, divergence]
  ring

/-- The geometric momenta associated with an ADM metric and scalar
history. These definitions enforce the full nonlinear Legendre relation. -/
def tensorLegendreRate (c : Constants) (h : ScalarModel.Four → Mat3) (N : Function4)
    (V : Axis → Function4) (x : ScalarModel.Four) : Mat3 :=
  legendreMomentum c.gamma (h x) (Matrix.of (secondForm h N V x))

def scalarLegendreRate (h : ScalarModel.Four → Mat3) (N : Function4) (V : Axis → Function4)
    (φ : Function4) (x : ScalarModel.Four) : ℝ :=
  (Real.sqrt (h x).det / N x) * normalD V φ x

private theorem tensorLegendreRate_symm {c : Constants} {h : ScalarModel.Four → Mat3}
    {N : Function4} {V : Axis → Function4} {x : ScalarModel.Four}
    (H : RegularADM h N V x) : (tensorLegendreRate c h N V x).IsSymm := by
  have hh : (h x).IsSymm := isHermitian_iff_isSymm.mp H.positive.self_of_nhds.1.1
  have hK : (Matrix.of (secondForm h N V x)).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    change lapseCurvature h V x j i / N x = lapseCurvature h V x i j / N x
    rw [H.lapseCurvature_symm j i]
  change (tensorLegendreRate c h N V x)ᵀ = tensorLegendreRate c h N V x
  simp only [tensorLegendreRate, legendreMomentum, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_mul, hh.inv.eq, hK.eq, Matrix.mul_assoc]

/-- Evaluate the Euler density for the actual chart probe using exactly
the momenta read from the ADM velocities. The slice metric, lapse,
shift and scalar remain the original chart fields. -/
theorem sliceChartEulerPair_eq_legendreDefects (c : Constants)
    {y : Amp} (hy : SmoothEnergy y) (a : Auxiliary 2) (b : TestAux)
    {h : ScalarModel.Four → Mat3} {N φ : Function4} {V : Axis → Function4} {t : ℝ}
    (H : ∀ r : Space3, RegularADM h N V (t,r))
    (hh : (fun r => h (t,r)) = spatialMetric c y (realizeAux a))
    (hN : (fun r => N (t,r)) = 1 + (realizeAux a).2.1)
    (hV : ∀ i, (fun r => V i (t,r)) = (realizeAux a).2.2 i)
    (hφ : (fun r => φ (t,r)) = (Energy.data y).phi)
    (hφd : ∀ r : Space3, DifferentiableAt ℝ φ (t,r))
    (hPd : ∀ r i j, ContDiffAt ℝ 1 (fun q => tensorLegendreRate c h N V q i j) (t,r))
    (r : Space3) :
    let P := tensorLegendreRate c h N V
    let p := Energy.potentials (realizeAux a)
    let z := fieldsWithMomenta c (Energy.data y) p (fun x => P (t,x))
      (fun x => scalarLegendreRate h N V φ (t,x))
    let R := fun x => (⟨0,Matrix.of (fun i j => d4 (fun q => P q i j) 0 (t,x)),0,0⟩ : Direction)
    let g := admMetric h N V
    let M := sliceChartMetricTangent c (coordinates 2 y,a) (0,includeAux 2 b) r
    contract (ScalarModel.fieldEq c g φ (t,r)).1 M * massElement (g (t,r)) =
      -compactAuxiliaryDefectDensity c z p (fun x => N (t,x)) (fun i x => V i (t,x)) R b r := by
  intro P p z R g M
  let x : ScalarModel.Four := (t,r)
  let e := testAux b
  let X := generator c z p (fun x => N (t,x)) (fun i x => V i (t,x))
  have hγ : c.gamma ≠ 0 := (mul_pos (mul_pos (by norm_num) Real.pi_pos) c.gravity).ne'
  have hm : (fun r => h (t,r)) = z.metric c p := hh.trans (Energy.metric_data c y (realizeAux a)).symm
  have hp : (fun r => P (t,r)) = z.momentum c p := (fieldsWithMomenta_momentum _ _ _ _ _).symm
  have hSlice (f : Function4) (r : Space3) (hF : ContDiffAt ℝ 1 f (t,r)) :
      ContDiffAt ℝ 1 (fun s : Space3 => f (t,s)) r :=
    hF.comp r (contDiffAt_const.prodMk contDiffAt_id)
  have hHS : MatSmooth 1 (z.metric c p) := by
    intro i j
    rw [← hm]
    exact contDiff_iff_contDiffAt.mpr (fun s => hSlice _ s ((H s).spatial i j |>.of_le (by decide)))
  have hPS : MatSmooth 1 (z.momentum c p) := by
    intro i j
    rw [← hp]
    exact contDiff_iff_contDiffAt.mpr (fun s => hSlice _ s (hPd s i j))
  have hP₀ (r : Space3) : (z.momentum c p r).IsSymm := by
    rw [← congrFun hp r]
    exact tensorLegendreRate_symm (H r)
  have hK (q : ScalarModel.Four) (hPos : (h q).PosDef) (i j : Axis) :
      secondForm h N V q i j = canonicalSecondForm c.gamma (h q) (P q) i j := by
    exact (congrArg (fun A : Mat3 => A i j)
      (canonicalSecondForm_legendreMomentum c.gamma _ _ hγ hPos)).symm
  have hKs (s : Space3) (i j : Axis) :
      secondForm h N V (t,s) i j =
        canonicalSecondForm c.gamma (h (t,s)) (z.momentum c p s) i j := by
    rw [← congrFun hp s]
    exact hK (t,s) (H s).positive.self_of_nhds.1 i j
  have hφS (i : Axis) : d4 φ i.succ x = partialD z.phi i r := by
    rw [d4_space (hφd r) i]
    exact congrArg (fun f : Function3 => partialD f i r) hφ
  have hφN : normalD V φ x = N x * (z.pi r / Real.sqrt (h x).det) := by
    change normalD V φ x = N x * (((Real.sqrt (h x).det / N x) * normalD V φ x) /
      Real.sqrt (h x).det)
    have hn : N x ≠ 0 := (H r).positive.self_of_nhds.2.ne'
    have hv : Real.sqrt (h x).det ≠ 0 :=
      (Real.sqrt_pos.mpr (H r).positive.self_of_nhds.1.det_pos).ne'
    field_simp
  have hProbe := sliceChartAuxiliaryProbe_frame c hy a b r
  have hVx : (fun i => V i x) = (fun i => (realizeAux a).2.2 i r) := funext fun i => congrFun (hV i) r
  change (shiftFrame (fun i => (realizeAux a).2.2 i r))ᵀ * M *
    shiftFrame (fun i => (realizeAux a).2.2 i r) = _ at hProbe
  have hNx : N x = 1 + (realizeAux a).2.1 r := congrFun hN r
  rw [← congrFun hh r, ← hNx, ← hVx] at hProbe
  have hRate (i j : Axis) : HasDerivAt (fun s => P (s,r) i j)
      ((X r).momentum i j + ((R r).momentum - (X r).momentum) i j) t := by
    have hd := (hPd r i j).differentiableAt one_ne_zero
    rw [Matrix.sub_apply, add_sub_cancel, show (R r).momentum i j = d4 (fun q => P q i j) 0 x from rfl,
      d4_time hd]
    have hline : DifferentiableAt ℝ (fun s : ℝ => (s,r)) t :=
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t r)).differentiableAt
    exact (hd.comp t hline).hasDerivAt
  have hPair := (H r).auxiliaryEulerPair_eq_rateDefects c z p hm hp
    (fun i j => (hPd r i j).differentiableAt one_ne_zero) hHS hPS hP₀
    (fun s => congrFun hm s ▸ (H s).positive.self_of_nhds.1)
    (fun i j => (H r).positive.mono fun q hq => hK q hq.1 i j)
    hKs hφS hφN ((R r).momentum - (X r).momentum) (e.1.1 r • 1) (e.2.1 r)
    (fun i => e.2.2 i r) M hRate hProbe
  dsimp only at hPair
  rw [hPair]
  rfl

end QG.Scalar.Fields
