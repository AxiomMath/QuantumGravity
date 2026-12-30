import QG.Scalar.Scattering.PhaseSpace.ScreenGauge
import QG.Scalar.Scattering.Trees.Vertices.TreeLorentzMomentum
import QG.Scalar.Scattering.Trees.Vertices.TreeLorentzMetric

/-! The Lorentz invariant contraction of tensors on the null screen. -/

noncomputable section
open scoped Matrix
namespace QG.Scalar.Scattering
open ScalarModel

private def etaSign (i : Index) : ℂ := if i = 0 then -1 else 1

private theorem metricEta_trace (T : CTensor) :
    ((metricEta : CTensor) * T).trace = ∑ i, etaSign i * T i i := by
  simp only [Matrix.trace, Matrix.diag_apply, metricEta, Matrix.diagonal_mul, etaSign]

private theorem inverse_preserves_raised_metric (L : Lorentz) :
    lorentzInverseMatrix L * (metricEta : CTensor) * (lorentzInverseMatrix L)ᵀ = metricEta := by
  let P := lorentzMatrix L
  let Q := lorentzInverseMatrix L
  have hQP : Q * P = 1 := lorentzInverseMatrix_mul_forward L
  have hQ : Qᵀ * (metricEta : CTensor) * Q = metricEta := lorentzInverseMatrix_metric L
  have h := forward_transpose_mul_metricEta P Q hQP hQ
  have ht : Pᵀ * Qᵀ = 1 := by rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
  have h' : Q * (metricEta : CTensor) = metricEta * Pᵀ := by
    calc
      _ = (metricEta : CTensor) * (metricEta * Q) * metricEta := by
        rw [← Matrix.mul_assoc metricEta metricEta Q, metricEta_mul_self, Matrix.one_mul]
      _ = _ := by rw [← h, Matrix.mul_assoc metricEta, Matrix.mul_assoc Pᵀ,
        metricEta_mul_self, Matrix.mul_one]
  change (Q * metricEta) * Qᵀ = metricEta
  rw [h', Matrix.mul_assoc, ht, Matrix.mul_one]

theorem lorentz_covariantScreen (L : Lorentz) (k : Four) {T : CTensor}
    (hT : CovariantScreen k T) :
    CovariantScreen (L.L k) (lorentzMode L (T, 0)).1 := by
  let Q := lorentzInverseMatrix L
  have ht : Tᵀ = T := Matrix.ext fun i j => hT.1 j i
  change CovariantScreen (L.L k) (Qᵀ * T * Q)
  refine ⟨?_, ?_, ?_⟩
  · have h : (Qᵀ * T * Q)ᵀ = Qᵀ * T * Q := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ht, Matrix.mul_assoc]
    exact fun i j => congrArg (fun U : CTensor => U j i) h
  · change ∑ i, etaSign i * (Qᵀ * T * Q) i i = 0
    rw [← metricEta_trace, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
      ← Matrix.mul_assoc (Q * metricEta), inverse_preserves_raised_metric]
    exact (metricEta_trace T).trans hT.2.1
  · let v (a : Four) (i : Index) : ℂ := at4 a i
    have hz : v k ᵥ* T = 0 := funext hT.2.2
    have h : v (L.L k) ᵥ* (Qᵀ * T * Q) = 0 := by
      rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose,
        lorentzInverseMatrix_mulVec_coordinates, hz, Matrix.zero_vecMul]
    exact fun j => congrFun h j

/-- Minkowski contraction of two covariant tensors in the action coordinates. -/
def screenPair (S T : CTensor) : ℂ :=
  ∑ i : Index, ∑ j : Index, (etaSign i * etaSign j * S i j) * T i j

theorem screenPair_lorentz (L : Lorentz) (S T : CTensor) :
    screenPair (lorentzMode L (S, 0)).1 (lorentzMode L (T, 0)).1 = screenPair S T := by
  let E : CTensor := metricEta
  let P := lorentzMatrix L
  let Q := lorentzInverseMatrix L
  have hQP : Q * P = 1 := lorentzInverseMatrix_mul_forward L
  have hRaised : Q * E * Qᵀ = E := inverse_preserves_raised_metric L
  have hPQ : P * Q = 1 := lorentzMatrix_mul_inverse L
  have hp : E * Qᵀ = P * E := by
    calc
      E * Qᵀ = P * ((Q * E) * Qᵀ) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
      _ = P * E := by rw [hRaised]
  have hq : Q * E = E * Pᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, metricEta_transpose, E] using
      congrArg Matrix.transpose hp
  have hsum (X Y : CTensor) : screenPair X Y = ∑ i : Index, ∑ j : Index,
      (E * X * E) i j * Y i j := by
    simp only [screenPair, E, metricEta, Matrix.diagonal_mul, Matrix.mul_diagonal, etaSign]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [hsum, lorentzMode]
  have hh : E * (Qᵀ * S * Q) * E = P * (E * S * E) * Pᵀ := by
    calc
      _ = (E * Qᵀ) * S * (Q * E) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hp, hq]; simp only [Matrix.mul_assoc]
  change (∑ i : Index, ∑ j : Index, (E * (Qᵀ * S * Q) * E) i j * (Qᵀ * T * Q) i j) = _
  rw [hh, matrixPair_transport P Q _ _ hQP]

private theorem etaSign_mul_nullCovector (k : Four) (i : Index) :
    etaSign i * nullCovector k i = (at4 k i : ℂ) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [etaSign, at4]
  · simp [etaSign, at4]

private theorem screenPair_sub_left (S T U : CTensor) :
    screenPair (S - T) U = screenPair S U - screenPair T U := by
  simp only [screenPair, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

private theorem screenPair_comm (S T : CTensor) : screenPair S T = screenPair T S := by
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem screenPair_gauge_eq_zero (k : Four) (T : CTensor) (hT : CovariantScreen k T)
    (b : Index → ℂ) : screenPair T (gaugeTensor k b) = 0 := by
  have h1 (i j : Index) :
      (etaSign i * etaSign j * T i j) * (nullCovector k i * b j) =
        ((at4 k i : ℂ) * T i j) * (etaSign j * b j) := by
    rw [← etaSign_mul_nullCovector]
    ring
  have h2 (i j : Index) :
      (etaSign i * etaSign j * T i j) * (b i * nullCovector k j) =
        ((at4 k j : ℂ) * T j i) * (etaSign i * b i) := by
    rw [← etaSign_mul_nullCovector, hT.1 j i]
    ring
  simp only [screenPair, gaugeTensor, Matrix.of_apply, mul_add, h1, h2, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j =>
    ((at4 k i : ℂ) * T i j) * (etaSign j * b j))]
  simp only [← Finset.sum_mul, hT.2.2, zero_mul, Finset.sum_const_zero, add_zero]

theorem screenPair_spatialRepresentative (k : Four) (hk : minkowski k k = 0) (T : CTensor)
    (hT : CovariantScreen k T) :
    screenPair (spatialRepresentative k T) (spatialRepresentative k T) = screenPair T T := by
  let G := gaugeTensor k (timeGaugeVector k T)
  let S := spatialRepresentative k T
  have hS := spatialRepresentative_covariantScreen k hk T hT
  change screenPair S S = screenPair T T
  calc
    _ = screenPair T S := by
      change screenPair (T - G) S = _
      rw [screenPair_sub_left, screenPair_comm G, screenPair_gauge_eq_zero k _ hS, sub_zero]
    _ = screenPair T T := by
      rw [screenPair_comm T S]
      change screenPair (T - G) T = _
      rw [screenPair_sub_left, screenPair_comm G, screenPair_gauge_eq_zero k _ hT, sub_zero]

theorem screenPair_eq_spatial (T : CTensor) (hT : ∀ i, T 0 i = 0) (hs : ∀ i, T i 0 = 0) :
    screenPair T T = ∑ i : Axis, ∑ j : Axis, T i.succ j.succ ^ 2 := by
  rw [screenPair, Fin.sum_univ_succ]
  simp only [hT, mul_zero, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ]
  simp only [hs, etaSign, Fin.succ_ne_zero, ite_false, mul_zero, zero_add, one_mul, pow_two]

theorem screenPair_spatialPolarization (T : Mat3) :
    screenPair (spatialPolarization T).1 (spatialPolarization T).1 =
      ((∑ i : Axis, ∑ j : Axis, (T i j)^2 : ℝ) : ℂ) := by
  rw [screenPair_eq_spatial]
  · simp only [spatialPolarization, Matrix.of_apply, Fin.cases_succ, Complex.ofReal_sum,
      Complex.ofReal_pow]
  · intro i
    rfl
  · intro i
    refine Fin.cases rfl (fun j => ?_) i
    rfl

end QG.Scalar.Scattering
