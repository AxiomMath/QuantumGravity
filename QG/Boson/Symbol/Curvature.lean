import QG.Boson.Symbol.MatrixJet

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Boson
open ScalarModel

abbrev MetricMatrix := Matrix Axis Axis ℂ
abbrev MetricFirst := Axis → MetricMatrix
abbrev MetricSecond := Axis → MetricFirst

private def connectionNumerator (D : MetricFirst) (b i j : Axis) : ℂ :=
  D i b j + D j b i - D b i j

private def connectionJet (B : MetricMatrix) (D : MetricFirst) (a i j : Axis) : ℂ :=
  (∑ b, B a b * connectionNumerator D b i j) / 2

private def connectionDerivativeJet (B : MetricMatrix) (D : MetricFirst) (DD : MetricSecond)
    (d a i j : Axis) : ℂ :=
  (∑ b, ((-(B * D d * B)) a b * connectionNumerator D b i j +
    B a b * connectionNumerator (DD d) b i j)) / 2

def curvatureJet (A : MetricMatrix) (D : MetricFirst) (DD : MetricSecond) : ℂ :=
  let B := A⁻¹
  A.det ^ (1 / 2 : ℂ) * ∑ i, ∑ j, B i j *
    ∑ k, (connectionDerivativeJet B D DD k k i j - connectionDerivativeJet B D DD j k i k +
      ∑ l, (connectionJet B D k k l * connectionJet B D l i j -
        connectionJet B D k j l * connectionJet B D l i k))

private theorem cd_connection {h : CMetric} {x : Space3}
    (hh : ∀ i j, AnalyticAt ℝ (fun y => h y i j) x)
    (hh' : ∀ d i j, AnalyticAt ℝ (fun y => cd (fun z => h z i j) d y) x)
    (hdet : (h x).det ≠ 0) (d a i j : Axis) :
    cd (fun y => cg h y a i j) d x =
      connectionDerivativeJet (h x)⁻¹ (fun e => cdMatrix h e x)
        (fun e f => Matrix.of fun b c => cd (fun y => cd (fun z => h z b c) f y) e x) d a i j := by
  let S (b : Axis) (y : Space3) :=
    cd (fun z => h z b j) i y + cd (fun z => h z b i) j y - cd (fun z => h z i j) b y
  have hS (b : Axis) : DifferentiableAt ℝ (S b) x :=
    (((hh' i b j).add (hh' j b i)).sub (hh' b i j)).differentiableAt
  have hB (b : Axis) : DifferentiableAt ℝ (fun y => (h y)⁻¹ a b) x :=
    (analytic_matrix_inv hh hdet a b).differentiableAt
  have hBS (b : Axis) : DifferentiableAt ℝ (fun y => (h y)⁻¹ a b * S b y) x :=
    (hB b).mul (hS b)
  change cd (fun y => (∑ b, (h y)⁻¹ a b * S b y) / 2) d x = _
  rw [cd_div_const (DifferentiableAt.fun_sum fun b _ => hBS b),
    cd_sum _ (fun b y => (h y)⁻¹ a b * S b y) (fun b _ => hBS b)]
  unfold connectionDerivativeJet
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [cd_mul (hB b) (hS b)]
  have hbd := congrArg (fun M : MetricMatrix => M a b) (cd_matrix_inv hh hdet d)
  have hbd' : cd (fun y => (h y)⁻¹ a b) d x = (-((h x)⁻¹ * cdMatrix h d x * (h x)⁻¹)) a b := by
    simpa only [cdMatrix, Matrix.of_apply, Matrix.neg_mul] using hbd
  rw [hbd']
  dsimp only [S, connectionNumerator, cdMatrix, Matrix.of_apply]
  rw [cd_sub (f := fun y => cd (fun z => h z b j) i y + cd (fun z => h z b i) j y)
    (g := fun y => cd (fun z => h z i j) b y)
    (((hh' i b j).add (hh' j b i)).differentiableAt) (hh' b i j).differentiableAt,
    cd_add (f := fun y => cd (fun z => h z b j) i y) (g := fun y => cd (fun z => h z b i) j y)
      (hh' i b j).differentiableAt (hh' j b i).differentiableAt]

theorem curvatureDensity_eq_jet {h : CMetric} {x : Space3}
    (hh : ∀ i j, AnalyticAt ℝ (fun y => h y i j) x)
    (hh' : ∀ d i j, AnalyticAt ℝ (fun y => cd (fun z => h z i j) d y) x)
    (hdet : (h x).det ≠ 0) :
    curvatureDensity h x =
      curvatureJet (h x) (fun d => cdMatrix h d x)
        (fun e d => Matrix.of fun i j => cd (fun y => cd (fun z => h z i j) d y) e x) := by
  simp only [curvatureDensity, cd_connection hh hh' hdet]
  rfl

private theorem numerator_scale (r : ℂ) (D : MetricFirst) (b i j : Axis) :
    connectionNumerator (r • D) b i j = r * connectionNumerator D b i j := by
  simp only [connectionNumerator, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem connection_scale (r : ℂ) (B : MetricMatrix) (D : MetricFirst) (a i j : Axis) :
    connectionJet B (r • D) a i j = r * connectionJet B D a i j := by
  simp only [connectionJet, numerator_scale, ← mul_div_assoc]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

private theorem connectionDerivative_scale (r : ℂ) (B : MetricMatrix) (D : MetricFirst)
    (DD : MetricSecond) (d a i j : Axis) :
    connectionDerivativeJet B (r • D) (r ^ 2 • DD) d a i j =
      r ^ 2 * connectionDerivativeJet B D DD d a i j := by
  simp only [connectionDerivativeJet, numerator_scale, Pi.smul_apply,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    ← mul_div_assoc]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem curvatureJet_scale (r : ℂ) (A : MetricMatrix) (D : MetricFirst) (DD : MetricSecond) :
    curvatureJet A (r • D) ((r ^ 2) • DD) = r ^ 2 * curvatureJet A D DD := by
  simp only [curvatureJet, connectionDerivative_scale, connection_scale]
  rw [mul_left_comm (r ^ 2) (A.det ^ (1 / 2 : ℂ))]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm (r ^ 2) (A⁻¹ i j)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_add, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem analytic_connection {D₀ : Type*} [NormedAddCommGroup D₀] [NormedSpace ℂ D₀]
    {z : D₀} {B : D₀ → MetricMatrix} {D : D₀ → MetricFirst}
    (hB : ∀ i j, AnalyticAt ℂ (fun x => B x i j) z)
    (hD : ∀ d i j, AnalyticAt ℂ (fun x => D x d i j) z)
    (a i j : Axis) :
    AnalyticAt ℂ (fun x => connectionJet (B x) (D x) a i j) z := by
  simp only [connectionJet, connectionNumerator]
  exact (Finset.analyticAt_fun_sum _ fun b _ => (hB a b).mul
    (((hD i b j).add (hD j b i)).sub (hD b i j))).div_const

private theorem analytic_connectionDerivative {D₀ : Type*} [NormedAddCommGroup D₀]
    [NormedSpace ℂ D₀] {z : D₀} {B : D₀ → MetricMatrix} {D : D₀ → MetricFirst}
    {DD : D₀ → MetricSecond}
    (hB : ∀ i j, AnalyticAt ℂ (fun x => B x i j) z)
    (hD : ∀ d i j, AnalyticAt ℂ (fun x => D x d i j) z)
    (hDD : ∀ e d i j, AnalyticAt ℂ (fun x => DD x e d i j) z)
    (d a i j : Axis) :
    AnalyticAt ℂ (fun x => connectionDerivativeJet (B x) (D x) (DD x) d a i j) z := by
  simp only [connectionDerivativeJet, connectionNumerator, Matrix.neg_apply]
  exact (Finset.analyticAt_fun_sum _ fun b _ =>
    (((analytic_matrix_mul (analytic_matrix_mul hB (hD d)) hB a b).neg).mul
      (((hD i b j).add (hD j b i)).sub (hD b i j))).add
        ((hB a b).mul (((hDD d i b j).add (hDD d j b i)).sub (hDD d b i j)))).div_const

theorem analytic_curvatureJet {D₀ : Type*} [NormedAddCommGroup D₀] [NormedSpace ℂ D₀]
    {z : D₀} {A : D₀ → MetricMatrix} {D : D₀ → MetricFirst}
    {DD : D₀ → MetricSecond}
    (hA : ∀ i j, AnalyticAt ℂ (fun x => A x i j) z)
    (hD : ∀ d i j, AnalyticAt ℂ (fun x => D x d i j) z)
    (hDD : ∀ e d i j, AnalyticAt ℂ (fun x => DD x e d i j) z)
    (hAz : A z = 1) :
    AnalyticAt ℂ (fun x => curvatureJet (A x) (D x) (DD x)) z := by
  have hB := analytic_matrix_inv hA (by simp [hAz])
  have hC := analytic_connection hB hD
  have hDC := analytic_connectionDerivative hB hD hDD
  have hP : AnalyticAt ℂ (fun x => (A x).det ^ (1 / 2 : ℂ)) z := by
    apply (analytic_matrix_det hA).cpow analyticAt_const
    simp [hAz, Complex.mem_slitPlane_iff]
  unfold curvatureJet
  exact hP.mul (Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (hB i j).mul (Finset.analyticAt_fun_sum _ fun k _ =>
      ((hDC k k i j).sub (hDC j k i k)).add
        (Finset.analyticAt_fun_sum _ fun l _ =>
          ((hC k k l).mul (hC l i j)).sub ((hC k j l).mul (hC l i k)))))

end QG.Boson
