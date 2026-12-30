import QG.Scalar.Geometry.Dirichlet.FieldResidual
import QG.Canonical.RecoverMetric

/-! The exact scalar Legendre coefficients in a strong metric source chart. -/

noncomputable section
open Filter Matrix
open scoped Topology

namespace QG.Scalar.Fields
open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1400000

/-- A strong representative for every component of the additive metric source. -/
abbrev StrongMetricTensor := Index → Index → ScalarCompletion 2

abbrev StrongMetricInput := FieldInput × StrongMetricTensor

/-- The pointwise metric perturbation represented by the strong tensor. -/
def realizeMetricSource (r : StrongMetricTensor) (x : Space3) : Tensor :=
  Matrix.of fun i j => scalarValue x (r i j)

@[simp] theorem realizeMetricSource_zero (x : Space3) :
    realizeMetricSource 0 x = 0 := by ext i j; simp [realizeMetricSource]

def assembleValues (H : DensityValues) : Tensor :=
  assemble H.metric (1 + H.lapseCorrection) H.shift

/-- The assembled chart metric, with the additive source inserted before
taking the lapse, spatial inverse, or volume. -/
def strongSourceMetric (c : Constants) (p : StrongMetricInput) (x : Space3) : Tensor :=
  assembleValues (fieldValues c p.1 x) + realizeMetricSource p.2 x

theorem strongSourceMetric_recover (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (u : Auxiliary 2) (r : StrongMetricTensor) (x : Space3) :
    strongSourceMetric c ((coordinates 2 y, u), r) x =
      liftMetric c y (realizeAux u) x + realizeMetricSource r x := by
  rw [strongSourceMetric, fieldValues_eq_baseDensityValues c hy u x]
  rfl

private theorem coefficientProduct {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s : Finset ι) {f : ι → X → Space3 → ℝ} (hf : ∀ i ∈ s, Coefficient (f i)) :
    Coefficient (fun p x => ∏ i ∈ s, f i p x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using Coefficient.const (X := X) 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem coefficientSum {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] {f : ι → X → Space3 → ℝ} (hf : ∀ i, Coefficient (f i)) :
    Coefficient (fun p x => ∑ i, f i p x) :=
  Coefficient.sum _ fun i _ => hf i

private theorem coeffDet {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] [DecidableEq ι] {M : X → Space3 → Matrix ι ι ℝ}
    (hM : ∀ i j, Coefficient (fun p x => M p x i j)) :
    Coefficient (fun p x => (M p x).det) := by
  simp only [Matrix.det_apply']
  exact coefficientSum fun σ => (Coefficient.const _).mul
    (coefficientProduct _ fun i _ => hM (σ i) i)

private theorem coeffInverse {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] [DecidableEq ι] {M : X → Space3 → Matrix ι ι ℝ}
    (hM : ∀ i j, Coefficient (fun p x => M p x i j)) (hdet : (M 0 0).det ≠ 0)
    (i j : ι) : Coefficient (fun p x => (M p x)⁻¹ i j) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((coeffDet hM).inv hdet).mul
  apply coeffDet
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact Coefficient.const _
  · simpa only [Matrix.updateRow_ne ha] using hM a b

theorem valueFamily_assembled {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H : X → Space3 → DensityValues} (h : ValueFamily H) (i j : Index) :
    Coefficient (fun p x => assembleValues (H p x) i j) := by
  have hN : Coefficient (fun p x => 1 + (H p x).lapseCorrection) :=
    (Coefficient.const 1).add h.lapse
  have hb (i : Axis) : Coefficient (fun p x => ∑ j, (H p x).metric i j * (H p x).shift j) :=
    coefficientSum fun j => (h.metric i j).mul (h.shift j)
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero =>
      simpa only [assembleValues, assemble, Matrix.of_apply, Fin.cases_zero, pow_two,
        zero_sub] using ((Coefficient.const 0).sub (hN.mul hN)).add
          (coefficientSum fun k => (hb k).mul (h.shift k))
    | succ j =>
      simpa only [assembleValues, assemble, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ] using hb j
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      simpa only [assembleValues, assemble, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ] using hb i
    | succ j =>
      simpa only [assembleValues, assemble, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ] using h.metric i j

theorem realizeMetricSource_coefficient (i j : Index) :
    Coefficient (fun p x => realizeMetricSource p x i j) := by
  let L : StrongMetricTensor →L[ℝ] ScalarCompletion 2 :=
    (ContinuousLinearMap.proj j) ∘L (ContinuousLinearMap.proj i)
  change Coefficient (fun p x => scalarValue x (L p))
  have hL : AnalyticAt ℝ (L : StrongMetricTensor → ScalarCompletion 2) 0 :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := StrongMetricTensor) (F := ScalarCompletion 2) L 0
  exact Coefficient.potential hL (map_zero L)

theorem sourceMetricCoefficient (c : Constants) (i j : Index) :
    Coefficient (fun p x => strongSourceMetric c p x i j) :=
  ((valueFamily_assembled (fieldValueFamily c) i j).comp analyticAt_fst rfl).add
    ((realizeMetricSource_coefficient i j).comp analyticAt_snd rfl)

def metricVacuumDiagonal : Index → ℝ := Fin.cases (-1) fun _ => 1

theorem vacuum_assemble :
    assemble (1 : Mat3) 1 0 = Matrix.diagonal metricVacuumDiagonal := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [assemble, metricVacuumDiagonal, Matrix.diagonal_apply, Matrix.one_apply,
      Ne.symm (Fin.succ_ne_zero _)]

theorem strongSourceMetric_zero (c : Constants) (x : Space3) :
    strongSourceMetric c 0 x = assemble (1 : Mat3) 1 0 := by
  simp [strongSourceMetric, assembleValues, fieldValues_zero, flatValues]

private theorem sourceLapseCoefficient {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → Space3 → Tensor} (hg : ∀ i j, Coefficient (fun p x => g p x i j))
    (hflat : g 0 0 = assemble (1 : Mat3) 1 0) :
    Coefficient (fun p x => lapseOf (g p x)) := by
  have hdet : (g 0 0).det ≠ 0 := by
    rw [hflat, vacuum_assemble, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      induction i using Fin.cases <;> norm_num [metricVacuumDiagonal]
  have h0 : (g 0 0)⁻¹ 0 0 = -1 := by
    rw [hflat, vacuum_assemble, Matrix.inv_diagonal, Matrix.diagonal_apply_eq]
    have huv : metricVacuumDiagonal * metricVacuumDiagonal = 1 := by
      funext i
      induction i using Fin.cases <;> norm_num [metricVacuumDiagonal, Pi.mul_apply]
    let unit : (Index → ℝ)ˣ := ⟨metricVacuumDiagonal, metricVacuumDiagonal, huv, huv⟩
    change Ring.inverse (unit : Index → ℝ) 0 = -1
    rw [Ring.inverse_unit]
    rfl
  have hi := coeffInverse hg hdet 0 0
  have hk : Coefficient (fun p x => -((g p x)⁻¹ 0 0)⁻¹) := by
    have hn : (g 0 0)⁻¹ 0 0 ≠ 0 := by rw [h0]; norm_num
    simpa only [zero_sub] using (Coefficient.const 0).sub (hi.inv hn)
  have hpos : 0 < -((g 0 0)⁻¹ 0 0)⁻¹ := by rw [h0]; norm_num
  exact hk.sqrt hpos

/-- The rate labels are scalar momentum and the three spatial derivatives. -/
abbrev SourceRate := Option Axis

/-- Ordered quadratic coefficients of the Legendre scalar Hamiltonian. -/
def scalarSourceEntry (g : Tensor) : SourceRate → SourceRate → ℝ
  | none, none => lapseOf g / (2 * Real.sqrt (spatialBlock g).det)
  | none, some j => shiftOf g j
  | some _, none => 0
  | some i, some j => lapseOf g * (Real.sqrt (spatialBlock g).det / 2) * (spatialBlock g)⁻¹ i j

/-- The sourced rate coefficients are analytic in the installed strong
algebra on a common neighborhood of the flat chart. -/
theorem scalarSourceEntry_family {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → Space3 → Tensor} (hg : ∀ i j, Coefficient (fun p x => g p x i j))
    (hflat : g 0 0 = assemble (1 : Mat3) 1 0) (i j : SourceRate) :
    Coefficient (fun p x => scalarSourceEntry (g p x) i j) := by
  let h := fun p x => spatialBlock (g p x)
  have hm (i j : Axis) : Coefficient (fun p x => h p x i j) := hg i.succ j.succ
  have hd : 0 < (h 0 0).det := by
    dsimp only [h]
    rw [hflat, Energy.spatialBlock_assemble, Matrix.det_one]
    norm_num
  have hN := sourceLapseCoefficient hg hflat
  have hV := (coeffDet hm).sqrt hd
  have hv : 0 < Real.sqrt (h 0 0).det := Real.sqrt_pos.mpr hd
  have hInv := coeffInverse hm hd.ne'
  cases i with
  | none =>
    cases j with
    | none =>
      exact hN.div ((Coefficient.const 2).mul hV) (mul_ne_zero (by norm_num) hv.ne')
    | some j =>
      exact coefficientSum fun k => (hInv j k).mul (hg 0 k.succ)
  | some i =>
    cases j with
    | none => exact Coefficient.const 0
    | some j => exact (hN.mul (hV.div (Coefficient.const 2) (by norm_num))).mul (hInv i j)

theorem scalarSourceEntry_coefficient (c : Constants) (i j : SourceRate) :
    Coefficient (fun p x => scalarSourceEntry (strongSourceMetric c p x) i j) :=
  scalarSourceEntry_family (sourceMetricCoefficient c) (strongSourceMetric_zero c 0) i j

end QG.Scalar.Fields
