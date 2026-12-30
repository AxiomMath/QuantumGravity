import QG.Geometry.Hamiltonian.PotentialCoeff
import QG.Geometry.Hamiltonian.PureRicci

/-! The solved and pure TT metrics. Removing the linear curvature
divergence makes the order-two remainder independent of the second
coefficient of the constraint solution. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024
variable {c : Constants}

def solvedRayMetric (C : Chart c) (z : Label) (t : ℝ) :=
  metric c (t • z) (C.solve (t • z))

theorem solved_metric_germ (C : Chart c) (z : Label) :
    MetricGerm 5 (solvedRayMetric C z) := by
  obtain ⟨A, h0, ha, _, he⟩ := analytic_potentials C (rayLabel z) 5 le_rfl
  let B := includeLabel 5 ∘L (rayLabel z).toContinuousLinearMap
  have H := (fieldBounds_of_analytic (map_zero B) h0 (B.analyticAt _) ha).metric c
  refine ⟨fun i j => (H.entry i j).congr ?_, fun x => by simp [solvedRayMetric]⟩
  filter_upwards [he] with t ht
  have hB : readData (B t) = fields (t • z) := readData_include _ _
  rw [hB, ht]
  rfl

theorem metric_no_potential (c : Constants) (z : Label) (t : ℝ) :
    metric c (t • z) ⟨0, 0⟩ = pureMetric z.1.1 (t * c.kappa) := by
  funext x
  ext i j
  simp only [metric, Matrix.of_apply, Pi.zero_apply, pureMetric, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, kr, tensorAt, Prod.smul_fst,
    Submodule.coe_smul, Pi.smul_apply, _root_.smul_apply]
  ring

theorem pure_remainder (c : Constants) (z : Label) (t : ℝ) :
    curvatureRemainder (pureMetric z.1.1 (t * c.kappa)) =
      curvatureVolume (pureMetric z.1.1 (t * c.kappa)) := by
  funext x
  rw [← metric_no_potential c z, curvatureRemainder, linear_curvature c _
    (p := ⟨0, 0⟩) contDiff_const]
  simp [grad2]

theorem pure_coeff (c : Constants) (z : Label) (x : Space3) (j : ℕ) :
    rayCoeff j (fun t : ℝ => curvatureRemainder (pureMetric z.1.1 (t * c.kappa)) x) =
      c.kappa ^ j * curvCoeff j z.1.1 x := by
  simp only [pure_remainder c z]
  exact rayCoeff_reparam j c.kappa (pure_curvature_analytic z.1.1 x)

private theorem quadratic_lift_compare {s d : ℕ} {f : Coupled s → Function3}
    (hf : SobGerm s d true f) {B : ℝ → FreeData s} (hB : AnalyticAt ℝ B 0) (hB0 : B 0 = 0)
    {A : ℝ → Unknown s} (ha : AnalyticAt ℝ A 0) (hz : A 0 = 0)
    (hd : HasFDerivAt A (0 : ℝ →L[ℝ] Unknown s) 0) (x : Space3) :
    rayCoeff 2 (fun t => f (B t, A t) x) = rayCoeff 2 (fun t => f (B t, 0) x) := by
  obtain ⟨R, _, hR, hval, hR'⟩ := hf
  let u : ℝ → Coupled s := fun t => (B t, A t)
  let v : ℝ → Coupled s := fun t => (B t, 0)
  have hu : AnalyticAt ℝ u 0 := hB.prod ha
  have hv : AnalyticAt ℝ v 0 := hB.prod analyticAt_const
  have hu0 : u 0 = 0 := Prod.ext hB0 hz
  have hv0 : v 0 = 0 := Prod.ext hB0 rfl
  have hl : ∀ i < 2, iteratedDeriv i u 0 = iteratedDeriv i v 0 := by
    intro i hi
    interval_cases i
    · simp only [iteratedDeriv_zero, hu0, hv0]
    · have h1 := (hB.differentiableAt.hasFDerivAt.prodMk hd).hasDerivAt
      have h2 := (hB.differentiableAt.hasFDerivAt.prodMk
        (hasFDerivAt_const (0 : Unknown s) (0 : ℝ))).hasDerivAt
      rw [iteratedDeriv_one, iteratedDeriv_one]
      exact h1.deriv.trans h2.deriv.symm
  have eq : banachCoeff 2 (R ∘ u) = banachCoeff 2 (R ∘ v) := by
    rw [banachCoeff, banachCoeff, iteratedDeriv_comp_lower hR (hR' rfl).1 hu hv hu0 hv0 hl]
  have hev {w : ℝ → Coupled s} (hw : AnalyticAt ℝ w 0) (hw0 : w 0 = 0) :
      sobEval s d x (banachCoeff 2 (R ∘ w)) = rayCoeff 2 (fun t => f (w t) x) := by
    apply eval_banachCoeff _ (hR.comp_of_eq hw hw0)
    have ht := hw.continuousAt.tendsto
    rw [hw0] at ht
    exact (ht.eventually hval).mono fun _ h => (congrFun h x).symm
  exact (hev hu hu0).symm.trans ((congrArg (sobEval s d x) eq).trans (hev hv hv0))

theorem remainder_two (C : Chart c) (z : Label) (x : Space3) :
    rayCoeff 2 (fun t => curvatureRemainder (solvedRayMetric C z t) x) =
      c.kappa ^ 2 * curvCoeff 2 z.1.1 x := by
  obtain ⟨A, h0, ha, hd, he⟩ := analytic_potentials C (rayLabel z) 5 le_rfl
  let B := includeLabel 5 ∘L (rayLabel z).toContinuousLinearMap
  have hB (t : ℝ) : readData (B t) = fields (t • z) := readData_include _ _
  have h := quadratic_lift_compare ((ambient_bounds 5).metric c).remainder
    (B.analyticAt _) (map_zero B) ha h0 hd x
  rw [← pure_coeff c z x 2]
  refine (rayCoeff_congr 2 ?_).trans (h.trans (rayCoeff_congr 2 ?_))
  · filter_upwards [he] with t ht
    rw [hB, ht]
    rfl
  · apply Eventually.of_forall
    intro t
    have hz : readPotential (0 : Unknown 5) = ⟨0, 0⟩ := by
      simp only [readPotential, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero]
      rfl
    dsimp only
    rw [hB, hz, ← metric_no_potential c z]
    rfl

end QG.Geometry
