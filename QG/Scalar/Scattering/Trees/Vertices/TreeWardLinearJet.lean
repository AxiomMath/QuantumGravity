import QG.Scalar.Scattering.Trees.Vertices.JetTreeMap

/-! The flat one-mode symbols in the actual finite action. -/

noncomputable section
open scoped Matrix
namespace QG.Scalar.Scattering
open ScalarModel

def wardSign (i : Index) : ℂ := if i = 0 then -1 else 1

def waveSquare (p : Index → ℂ) : ℂ := ∑ i, wardSign i * p i * p i

def flatTrace (H : CTensor) : ℂ := ∑ i, wardSign i * H i i

def flatDivergence (p : Index → ℂ) (H : CTensor) (j : Index) : ℂ :=
  ∑ i, wardSign i * p i * H i j

def flatTraceReverse (H : CTensor) : CTensor :=
  H - ((2 : ℂ)⁻¹ * flatTrace H) • metricEta

def flatRaise (H : CTensor) : CTensor := (metricEta : CTensor) * H * metricEta

def linearRicciSymbol (p : Index → ℂ) (H : CTensor) : CTensor :=
  Matrix.of fun i j => (2 : ℂ)⁻¹ * (p i * flatDivergence p H j + p j * flatDivergence p H i -
    waveSquare p * H i j - p i * p j * flatTrace H)

theorem flatRaise_apply (H : CTensor) (i j : Index) :
    flatRaise H i j = wardSign i * H i j * wardSign j := by
  simp only [flatRaise, metricEta, wardSign, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem metricEta_apply_sign (i j : Index) :
    (metricEta : CTensor) i j = if i = j then wardSign i else 0 := by
  simp only [metricEta, Matrix.diagonal_apply, wardSign]

theorem contract_metricEta (F : Index → Index → ℂ) :
    (∑ i, ∑ j, (metricEta : CTensor) i j * F i j) = ∑ i, wardSign i * F i i := by
  simp only [metricEta_apply_sign, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable {ι : Type} [DecidableEq ι]

private theorem singleton_convolution {M : Type} [AddCommMonoid M]
    (op : M → M → M) (f g : Finset ι → M) (a : ι) :
    (∑ B ∈ ({a} : Finset ι).powerset, op (f B) (g ({a} \ B))) =
      op (f ∅) (g {a}) + op (f {a}) (g ∅) := by
  have hps : ({a} : Finset ι).powerset = {∅, {a}} := by
    ext B
    simp [Finset.subset_singleton_iff]
  rw [hps, Finset.sum_pair (by simp)]
  simp

theorem wardJetMul_empty (f g : Finset ι → ℂ) : jetMul f g ∅ = f ∅ * g ∅ := by simp [jetMul]

theorem wardJetMul_singleton (f g : Finset ι → ℂ) (a : ι) :
    jetMul f g {a} = f ∅ * g {a} + f {a} * g ∅ :=
  singleton_convolution (· * ·) f g a

theorem wardJetMatrixMul_empty (f g : JetTensor ι ℂ) : jetMatrixMul f g ∅ = f ∅ * g ∅ := by
  simp [jetMatrixMul]

theorem wardJetMatrixMul_singleton (f g : JetTensor ι ℂ) (a : ι) :
    jetMatrixMul f g {a} = f ∅ * g {a} + f {a} * g ∅ :=
  singleton_convolution (· * ·) f g a

theorem wardJetMatrixScale_empty (f : Finset ι → ℂ) (g : JetTensor ι ℂ) :
    jetMatrixScale f g ∅ = f ∅ • g ∅ := by simp [jetMatrixScale]

theorem wardJetMatrixScale_singleton (f : Finset ι → ℂ) (g : JetTensor ι ℂ) (a : ι) :
    jetMatrixScale f g {a} = f ∅ • g {a} + f {a} • g ∅ := by
  have hps : ({a} : Finset ι).powerset = {∅, {a}} := by
    ext B
    simp [Finset.subset_singleton_iff]
  rw [jetMatrixScale, hps, Finset.sum_pair (by simp)]
  simp

theorem jetChristoffel_flat_empty (half : ℂ) (d : Finset ι → Index → ℂ)
    (hd : ∀ i, d ∅ i = 0) (g h : JetTensor ι ℂ) (a i j : Index) :
    jetChristoffel half d g h a i j ∅ = 0 := by
  simp [jetChristoffel, wardJetMul_empty, jetD, hd]

theorem jetChristoffel_flat_singleton (half : ℂ) (d : Finset ι → Index → ℂ)
    (hd : ∀ i, d ∅ i = 0) (g h : JetTensor ι ℂ) (hh : h ∅ = metricEta)
    (a : ι) (b i j : Index) :
    jetChristoffel half d g h b i j {a} =
      half * (wardSign b * (d {a} i * g {a} b j + d {a} j * g {a} b i -
        d {a} b * g {a} i j)) := by
  simp only [jetChristoffel, wardJetMul_singleton, jetD, hd, hh, metricEta_apply_sign,
    zero_mul, sub_zero, mul_zero, add_zero, ite_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem jetRicci_flat_empty (d : Finset ι → Index → ℂ) (hd : ∀ i, d ∅ i = 0)
    (Γ : Index → Index → Index → Finset ι → ℂ) (hΓ : ∀ a i j, Γ a i j ∅ = 0) :
    jetRicci d Γ ∅ = 0 := by
  ext i j
  simp [jetRicci, jetD, wardJetMul_empty, hd, hΓ]

theorem jetRicci_flat_singleton (d : Finset ι → Index → ℂ)
    (hd : ∀ i, d ∅ i = 0) (g h : JetTensor ι ℂ) (hh : h ∅ = metricEta)
    (a : ι) (hs : ∀ i j, g {a} i j = g {a} j i) :
    jetRicci d (jetChristoffel (2 : ℂ)⁻¹ d g h) {a} = linearRicciSymbol (d {a}) (g {a}) := by
  have hz := jetChristoffel_flat_empty (2 : ℂ)⁻¹ d hd g h
  ext i j
  simp only [jetRicci, Matrix.of_apply, jetD, wardJetMul_singleton, hz, zero_mul, mul_zero,
    add_zero, sub_self, Finset.sum_const_zero, jetChristoffel_flat_singleton _ d hd g h hh,
    linearRicciSymbol, flatDivergence, flatTrace, waveSquare]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hs j i]
  ring

theorem jetGradProduct_flat_empty (d : Finset ι → Index → ℂ) (hd : ∀ i, d ∅ i = 0)
    (φ : Finset ι → ℂ) : jetGradProduct d φ ∅ = 0 := by
  ext i j
  simp [jetGradProduct, wardJetMul_empty, jetD, hd]

theorem jetGradProduct_flat_singleton (d : Finset ι → Index → ℂ) (hd : ∀ i, d ∅ i = 0)
    (φ : Finset ι → ℂ) (a : ι) : jetGradProduct d φ {a} = 0 := by
  ext i j
  simp [jetGradProduct, wardJetMul_singleton, jetD, hd]

theorem jetBox_flat_empty (d : Finset ι → Index → ℂ) (hd : ∀ i, d ∅ i = 0)
    (h : JetTensor ι ℂ) (Γ : Index → Index → Index → Finset ι → ℂ)
    (φ : Finset ι → ℂ) : jetBox d h Γ φ ∅ = 0 := by
  simp [jetBox, wardJetMul_empty, jetD, hd]

theorem jetBox_flat_singleton (d : Finset ι → Index → ℂ) (hd : ∀ i, d ∅ i = 0)
    (h : JetTensor ι ℂ) (hh : h ∅ = metricEta)
    (Γ : Index → Index → Index → Finset ι → ℂ) (hΓ : ∀ a i j, Γ a i j ∅ = 0)
    (φ : Finset ι → ℂ) (a : ι) : jetBox d h Γ φ {a} = waveSquare (d {a}) * φ {a} := by
  simp only [jetBox, wardJetMul_singleton, wardJetMul_empty, jetD, hd, hh, hΓ, mul_zero,
    zero_mul, add_zero, Finset.sum_const_zero, sub_zero, contract_metricEta,
    waveSquare, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem wardJetTrace_flat_empty (h R : JetTensor ι ℂ) (hR : R ∅ = 0) :
    jetTrace h R ∅ = 0 := by
  simp [jetTrace, wardJetMul_empty, hR]

private theorem wardJetTrace_flat_singleton (h R : JetTensor ι ℂ) (hh : h ∅ = metricEta)
    (hR : R ∅ = 0) (a : ι) : jetTrace h R {a} = flatTrace (R {a}) := by
  simp only [jetTrace, wardJetMul_singleton, hh, hR, Matrix.zero_apply, mul_zero, add_zero]
  exact contract_metricEta (R {a})

private theorem wardJetTraceAdjust_flat_empty (g h R : JetTensor ι ℂ) (hR : R ∅ = 0) :
    jetTraceAdjust (2 : ℂ)⁻¹ g h R ∅ = 0 := by
  simp [jetTraceAdjust, wardJetMatrixScale_empty, wardJetTrace_flat_empty h R hR, hR]

private theorem wardJetTraceAdjust_flat_singleton (g h R : JetTensor ι ℂ)
    (hg : g ∅ = metricEta) (hh : h ∅ = metricEta) (hR : R ∅ = 0) (a : ι) :
    jetTraceAdjust (2 : ℂ)⁻¹ g h R {a} = flatTraceReverse (R {a}) := by
  simp [jetTraceAdjust, wardJetMatrixScale_singleton, wardJetTrace_flat_empty h R hR,
    wardJetTrace_flat_singleton h R hh hR, hg, flatTraceReverse]

theorem jetEuler_flat_singleton (vertex α : ℂ) (g h R T : JetTensor ι ℂ)
    (hg : g ∅ = metricEta) (hh : h ∅ = metricEta) (hR : R ∅ = 0)
    (hT₀ : T ∅ = 0) (volume box : Finset ι → ℂ)
    (hv : volume ∅ = 1) (hb : box ∅ = 0) (a : ι) (hT : T {a} = 0) :
    jetEuler vertex α (2 : ℂ)⁻¹ g h R T volume box {a} =
      ((-vertex * α) • flatRaise (flatTraceReverse (R {a})), box {a}) := by
  simp [jetEuler, wardJetMatrixScale_singleton, wardJetMul_singleton,
    wardJetMatrixMul_singleton, wardJetMatrixMul_empty, wardJetTraceAdjust_flat_empty g h R hR,
    wardJetTraceAdjust_flat_empty g h T hT₀, wardJetTraceAdjust_flat_singleton g h R hg hh hR,
    wardJetTraceAdjust_flat_singleton g h T hg hh hT₀, hT, flatTraceReverse, flatTrace,
    hh, hv, hb, flatRaise, smul_smul]

/-- The actual Euler evaluator at a singleton, for a zero constant field and
an arbitrary complex Fourier multiplier. -/
theorem jetEulerAt_flat_singleton (vertex α : ℂ) (d : Finset ι → Index → ℂ)
    (hd : ∀ i, d ∅ i = 0) (u : Finset ι → Mode) (hu : u ∅ = 0)
    (a : ι) (hs : ∀ i j, (u {a}).1 i j = (u {a}).1 j i) :
    jetEulerAt vertex α (2 : ℂ)⁻¹ 1 d u {a} =
      ((-vertex * α) • flatRaise (flatTraceReverse
        (linearRicciSymbol (d {a}) (vertex • (u {a}).1))), waveSquare (d {a}) * (u {a}).2) := by
  let g := jetMetric vertex u
  let h := inverseMetricJet g
  let Γ := jetChristoffel (2 : ℂ)⁻¹ d g h
  let φ := fun B => (u B).2
  have hg : g ∅ = metricEta := by simp [g, jetMetric, hu]
  have hg₁ : g {a} = vertex • (u {a}).1 := by simp [g, jetMetric]
  have hh : h ∅ = metricEta := inverseMetricJet_empty g
  have hΓ := jetChristoffel_flat_empty (2 : ℂ)⁻¹ d hd g h
  simp only [jetEulerAt, one_smul, one_mul]
  rw [jetEuler_flat_singleton vertex α g h (jetRicci d Γ) (jetGradProduct d φ) hg hh
    (jetRicci_flat_empty d hd Γ hΓ) (jetGradProduct_flat_empty d hd φ)
    _ _ (volumeFactorJetWithHalf_empty _ _) (jetBox_flat_empty d hd h Γ φ)
    a (jetGradProduct_flat_singleton d hd φ a),
    jetRicci_flat_singleton d hd g h hh a (by simp [hg₁, Matrix.smul_apply, hs]),
    jetBox_flat_singleton d hd h hh Γ hΓ φ a, hg₁]

end QG.Scalar.Scattering
