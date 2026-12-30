import QG.Canonical.Gradient

/-! Algebraic evaluation of spacetime readings from the metric two-jet and scalar data. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel

/-- Metric value, first derivatives, and second derivatives in outer-then-inner order. -/
abbrev MetricJet := Tensor × (Index → Tensor) × (Index → Index → Tensor)

/-- The metric jet, scalar value, and supplied canonical gradient. -/
abbrev ReadingJet := MetricJet × ℝ × Form4

/-- Entrywise directional derivative of a matrix field. -/
def d4Matrix (g : Metric4) (k : Index) (p : Four) : Tensor :=
  Matrix.of fun i j => d4 (fun z => g z i j) k p

/-- The metric two-jet in the `jet4` derivative order. -/
def metricJetAt (g : Metric4) (p : Four) : MetricJet :=
  (g p, fun k => d4Matrix g k p, fun k l => d4Matrix (d4Matrix g l) k p)

private def connectionNumerator (D : Index → Tensor) (b i j : Index) : ℝ :=
  D i b j + D j b i - D b i j

private def jetConnection (M : MetricJet) (a i j : Index) : ℝ :=
  (∑ b, M.1⁻¹ a b * connectionNumerator M.2.1 b i j) / 2

private def jetConnectionDerivative (M : MetricJet) (k a i j : Index) : ℝ :=
  let B := M.1⁻¹
  (∑ b, ((-(B * M.2.1 k * B)) a b * connectionNumerator M.2.1 b i j +
    B a b * connectionNumerator (M.2.2 k) b i j)) / 2

/-- Mixed curvature evaluated by finite matrix operations on the metric jet. -/
def jetRiemann (M : MetricJet) (a b i j : Index) : ℝ :=
  jetConnectionDerivative M i a j b - jetConnectionDerivative M j a i b +
    ∑ k, (jetConnection M a i k * jetConnection M k j b -
      jetConnection M a j k * jetConnection M k i b)

private def jetRicci (M : MetricJet) : Tensor :=
  Matrix.of fun i j => ∑ a, jetRiemann M a i a j

/-- Einstein tensor evaluated by finite matrix operations on the metric jet. -/
def jetEinstein (M : MetricJet) : Tensor :=
  jetRicci M - (contract M.1⁻¹ (jetRicci M) / 2) • M.1

/-- Evaluate a reading from its algebraic jet inputs. -/
def readingJetValue (J : ReadingJet) : Reading → ℝ
  | .metric i j [] _ => J.1.1 i j
  | .metric i j [k] _ => J.1.2.1 k i j
  | .metric i j (k :: l :: _) _ => J.1.2.2 k l i j
  | .scalar [] _ => J.2.1
  | .scalar (k :: _) _ => J.2.2 k
  | .curvature a b i j => jetRiemann J.1 a b i j
  | .einstein i j => jetEinstein J.1 i j
  | .matter i j => Canonical.stressAt J.1.1 J.2.2 i j

theorem det_differentiableAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : Four → Matrix ι ι ℝ} {p : Four}
    (hg : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) p) :
    DifferentiableAt ℝ (fun z => (g z).det) p := by
  simp only [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ => (differentiableAt_const _).mul
    (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i z => g z (σ i) i)
      fun i _ => (hg (σ i) i).hasFDerivAt).differentiableAt

theorem inv_differentiableAt {g : Metric4} {p : Four}
    (hg : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) p) (hdet : (g p).det ≠ 0)
    (i j : Index) : DifferentiableAt ℝ (fun z => (g z)⁻¹ i j) p := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  exact ((det_differentiableAt hg).inv hdet).mul ((differentiableAt_const _).mul
    (det_differentiableAt fun a b => hg (j.succAbove a) (i.succAbove b)))

private theorem d4_mul {f g : Function4} {p : Four} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (k : Index) :
    d4 (fun z => f z * g z) k p = d4 f k p * g p + f p * d4 g k p := by
  simp [d4, fderiv_fun_mul hf hg, mul_comm, add_comm]

private theorem d4_sum {ι : Type*} [Fintype ι] {f : ι → Function4} {p : Four}
    (hf : ∀ i, DifferentiableAt ℝ (f i) p) (k : Index) :
    d4 (fun z => ∑ i, f i z) k p = ∑ i, d4 (f i) k p := by
  simp only [d4, fderiv_fun_sum (fun i _ => hf i), sum_apply]

private theorem d4Matrix_mul {g h : Metric4} {p : Four}
    (hg : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) p)
    (hh : ∀ i j, DifferentiableAt ℝ (fun z => h z i j) p) (k : Index) :
    d4Matrix (fun z => g z * h z) k p = d4Matrix g k p * h p + g p * d4Matrix h k p := by
  ext i j
  simp only [d4Matrix, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply]
  rw [d4_sum (f := fun b z => g z i b * h z b j) (fun b => (hg i b).mul (hh b j)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => d4_mul (hg i b) (hh b j) k

/-- Differentiate the local matrix identity `g⁻¹ * g = 1`. -/
theorem d4Matrix_inv {g : Metric4} {p : Four}
    (hg : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) p) (hdet : (g p).det ≠ 0)
    (k : Index) : d4Matrix (fun z => (g z)⁻¹) k p = -((g p)⁻¹ * d4Matrix g k p * (g p)⁻¹) := by
  have hdetev : ∀ᶠ z in 𝓝 p, (g z).det ≠ 0 :=
    (det_differentiableAt hg).continuousAt.eventually_ne hdet
  have hidentity : d4Matrix (fun z => (g z)⁻¹ * g z) k p = 0 := by
    ext i j
    have he : (fun z => ((g z)⁻¹ * g z) i j) =ᶠ[𝓝 p] fun _ => (1 : Tensor) i j :=
      hdetev.mono fun z hz => congrArg (fun M : Tensor => M i j)
        (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hz))
    simp only [d4Matrix, Matrix.of_apply, Matrix.zero_apply, d4, he.fderiv_eq, fderiv_const_apply, zero_apply]
  have hprod := d4Matrix_mul (inv_differentiableAt hg hdet) hg k
  rw [hidentity] at hprod
  have hcancel := eq_neg_of_add_eq_zero_left hprod.symm
  calc
    _ = (d4Matrix (fun z => (g z)⁻¹) k p * g p) * (g p)⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]
    _ = _ := by simp only [hcancel, Matrix.neg_mul]

private theorem jetConnection_eq (g : Metric4) (p : Four) (a i j : Index) :
    jetConnection (metricJetAt g p) a i j = connection g p a i j := rfl

private theorem d4_connection {g : Metric4} {p : Four}
    (hg : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) p)
    (hfirst : ∀ k i j, DifferentiableAt ℝ (d4 (fun z => g z i j) k) p)
    (hdet : (g p).det ≠ 0) (k a i j : Index) :
    d4 (fun z => connection g z a i j) k p = jetConnectionDerivative (metricJetAt g p) k a i j := by
  let S (b : Index) (z : Four) := connectionNumerator (fun l => d4Matrix g l z) b i j
  have hS (b : Index) : DifferentiableAt ℝ (S b) p :=
    (((hfirst i b j).add (hfirst j b i)).sub (hfirst b i j))
  have hB (b : Index) := inv_differentiableAt hg hdet a b
  let T (b : Index) (z : Four) := (g z)⁻¹ a b * S b z
  have hT (b : Index) : DifferentiableAt ℝ (T b) p := (hB b).mul (hS b)
  have hsum : DifferentiableAt ℝ (fun z => ∑ b, T b z) p :=
    DifferentiableAt.fun_sum fun b _ => hT b
  change d4 (fun z => (∑ b, T b z) / 2) k p = _
  have hdiv : d4 (fun z => (∑ b, T b z) / 2) k p = d4 (fun z => ∑ b, T b z) k p / 2 := by
    simp only [d4, div_eq_mul_inv, fderiv_mul_const hsum, smul_apply, smul_eq_mul]
    exact mul_comm _ _
  rw [hdiv, d4_sum hT]
  unfold jetConnectionDerivative
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [show d4 (T b) k p = d4 (fun z => (g z)⁻¹ a b) k p * S b p +
      (g p)⁻¹ a b * d4 (S b) k p from d4_mul (hB b) (hS b) k]
  have hbd := congrArg (fun M : Tensor => M a b) (d4Matrix_inv hg hdet k)
  change d4 (fun z => (g z)⁻¹ a b) k p = _ at hbd
  have hSd : d4 (S b) k p = connectionNumerator (fun l => d4Matrix (d4Matrix g l) k p) b i j := by
    have hs := ((hfirst i b j).hasFDerivAt.add (hfirst j b i).hasFDerivAt).sub
      (hfirst b i j).hasFDerivAt
    change HasFDerivAt (S b) _ p at hs
    rw [d4, hs.fderiv]
    rfl
  rw [hbd, hSd]
  rfl

private theorem first_differentiableAt {g : Metric4} {p : Four}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun z => g z i j) p) (k i j : Index) :
    DifferentiableAt ℝ (d4 (fun z => g z i j) k) p :=
  (((hg i j).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero

/-- The algebraic curvature equals the spacetime curvature at a nonsingular `C²` metric. -/
theorem jetRiemann_eq {g : Metric4} {p : Four}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun z => g z i j) p) (hdet : (g p).det ≠ 0)
    (a b i j : Index) : jetRiemann (metricJetAt g p) a b i j = riemann g p a b i j := by
  have hd : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) p :=
    fun i j => (hg i j).differentiableAt (by norm_num)
  simp only [jetRiemann, riemann, d4_connection hd (first_differentiableAt hg) hdet, jetConnection_eq]

/-- The algebraic Einstein tensor equals the spacetime Einstein tensor. -/
theorem jetEinstein_eq {g : Metric4} {p : Four}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun z => g z i j) p) (hdet : (g p).det ≠ 0) :
    jetEinstein (metricJetAt g p) = ein g p := by
  have hR : jetRicci (metricJetAt g p) = ricci g p := by
    ext i j
    simp only [jetRicci, ricci, Matrix.of_apply, jetRiemann_eq hg hdet]
  rw [jetEinstein, hR, ein]
  rfl

/-- Algebraic evaluation reproduces the canonical sampled reading with its supplied gradient. -/
theorem readingJetValue_eq_sampledComponent {g : Metric4} {p : Four}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun z => g z i j) p) (hdet : (g p).det ≠ 0)
    (f : Function4) (d : Form4) (r : Reading) :
    readingJetValue (metricJetAt g p, f p, d) r = Canonical.sampledComponent g f p d r := by
  cases r with
  | metric i j indices horder =>
    rcases indices with _ | ⟨k, _ | ⟨l, _ | ⟨m, rest⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · simp at horder
  | scalar indices _ => cases indices <;> rfl
  | curvature a b i j => exact jetRiemann_eq hg hdet a b i j
  | einstein i j => exact congrArg (fun M : Tensor => M i j) (jetEinstein_eq hg hdet)
  | matter i j => rfl

/-- Algebraic evaluation with the actual scalar derivatives reproduces `Reading.value`. -/
theorem readingJetValue_eq_value {g : Metric4} {p : Four}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun z => g z i j) p) (hdet : (g p).det ≠ 0)
    (f : Function4) (r : Reading) :
    readingJetValue (metricJetAt g p, f p, fun k => d4 f k p) r = r.value g f p := by
  rw [readingJetValue_eq_sampledComponent hg hdet]
  cases r with
  | scalar indices horder =>
    rcases indices with _ | ⟨k, _ | ⟨l, rest⟩⟩
    · rfl
    · rfl
    · simp at horder
  | metric _ _ _ _ | curvature _ _ _ _ | einstein _ _ | matter _ _ => rfl

private theorem entry_continuousAt {P : Type*} [TopologicalSpace P] {g : P → Tensor} {p : P}
    (hg : ContinuousAt g p) (i j : Index) : ContinuousAt (fun q => g q i j) p := by
  have h : Continuous (fun M : Tensor => M i j) := continuous_id.matrix_elem i j
  exact h.continuousAt.comp hg

private theorem sum_continuousAt {P ι : Type*} [TopologicalSpace P] {f : ι → P → ℝ} {p : P}
    (s : Finset ι) (hf : ∀ i ∈ s, ContinuousAt (f i) p) : ContinuousAt (fun q => ∑ i ∈ s, f i q) p :=
  tendsto_finsetSum s hf

/-- A nonzero metric determinant defines an open subset of the finite jet space. -/
theorem readingJet_isOpen_nonsingular : IsOpen {J : ReadingJet | J.1.1.det ≠ 0} :=
  isOpen_ne_fun (continuous_fst.comp continuous_fst).matrix_det continuous_const

/-- All algebraic readings are continuous at a jet with nonsingular metric value. -/
theorem readingJetValue_continuousAt (r : Reading) {J : ReadingJet} (hdet : J.1.1.det ≠ 0) :
    ContinuousAt (fun q => readingJetValue q r) J := by
  have hA : ContinuousAt (fun q : ReadingJet => q.1.1) J :=
    (continuous_fst.comp continuous_fst).continuousAt
  have hB : ContinuousAt (fun q : ReadingJet => q.1.1⁻¹) J :=
    (continuousAt_matrix_inv _ (by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ hdet)).comp hA
  have hD (k : Index) : ContinuousAt (fun q : ReadingJet => q.1.2.1 k) J := by fun_prop
  have hDD (k l : Index) : ContinuousAt (fun q : ReadingJet => q.1.2.2 k l) J := by fun_prop
  have hscalar : ContinuousAt (fun q : ReadingJet => q.2.1) J := by fun_prop
  have hgrad (k : Index) : ContinuousAt (fun q : ReadingJet => q.2.2 k) J := by fun_prop
  have hnum (b i j : Index) : ContinuousAt (fun q : ReadingJet => connectionNumerator q.1.2.1 b i j) J :=
    ((entry_continuousAt (hD i) b j).add (entry_continuousAt (hD j) b i)).sub (entry_continuousAt (hD b) i j)
  have hnumD (k b i j : Index) : ContinuousAt (fun q : ReadingJet => connectionNumerator (q.1.2.2 k) b i j) J :=
    ((entry_continuousAt (hDD k i) b j).add (entry_continuousAt (hDD k j) b i)).sub
      (entry_continuousAt (hDD k b) i j)
  have hconn (a i j : Index) : ContinuousAt (fun q : ReadingJet => jetConnection q.1 a i j) J :=
    (sum_continuousAt _ fun b _ => (entry_continuousAt hB a b).mul (hnum b i j)).div_const 2
  have hconnD (k a i j : Index) : ContinuousAt (fun q : ReadingJet => jetConnectionDerivative q.1 k a i j) J :=
    (sum_continuousAt _ fun b _ => (((entry_continuousAt (((hB.mul (hD k)).mul hB).neg) a b).mul
      (hnum b i j)).add ((entry_continuousAt hB a b).mul (hnumD k b i j)))).div_const 2
  have hR (a b i j : Index) : ContinuousAt (fun q : ReadingJet => jetRiemann q.1 a b i j) J :=
    ((hconnD i a j b).sub (hconnD j a i b)).add (sum_continuousAt _ fun k _ =>
      ((hconn a i k).mul (hconn k j b)).sub ((hconn a j k).mul (hconn k i b)))
  have hRic (i j : Index) : ContinuousAt (fun q : ReadingJet => jetRicci q.1 i j) J := by
    change ContinuousAt (fun q : ReadingJet => ∑ a, jetRiemann q.1 a i a j) J
    exact sum_continuousAt Finset.univ fun a _ => hR a i a j
  cases r with
  | metric i j indices horder =>
    rcases indices with _ | ⟨k, _ | ⟨l, _ | ⟨m, rest⟩⟩⟩
    · exact entry_continuousAt hA i j
    · exact entry_continuousAt (hD k) i j
    · exact entry_continuousAt (hDD k l) i j
    · simp at horder
  | scalar indices _ =>
    rcases indices with _ | ⟨k, _⟩
    · exact hscalar
    · exact hgrad k
  | curvature a b i j => exact hR a b i j
  | einstein i j =>
    simp only [readingJetValue, jetEinstein, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, contract]
    exact (hRic i j).sub (((sum_continuousAt _ fun a _ => sum_continuousAt _ fun b _ =>
      (entry_continuousAt hB a b).mul (hRic a b)).div_const 2).mul (entry_continuousAt hA i j))
  | matter i j =>
    simp only [readingJetValue, Canonical.stressAt, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, contract]
    exact ((hgrad i).mul (hgrad j)).sub (((sum_continuousAt _ fun a _ =>
      sum_continuousAt _ fun b _ => (entry_continuousAt hB a b).mul ((hgrad a).mul (hgrad b))).div_const
      2).mul (entry_continuousAt hA i j))

/-- The reading evaluator is continuous on the open nonsingular jet domain. -/
theorem readingJetValue_continuousOn (r : Reading) :
    ContinuousOn (fun q => readingJetValue q r) {J : ReadingJet | J.1.1.det ≠ 0} :=
  fun _ hJ => (readingJetValue_continuousAt r hJ).continuousWithinAt

end QG.Scalar.Fields
