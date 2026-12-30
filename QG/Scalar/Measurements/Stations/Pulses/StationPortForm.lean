import QG.Scalar.Measurements.Stations.Pulses.StationPortSign

/-! Bound a central quadratic on the returned plane, independently
of how many ambient modes were needed to realize its derivative. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Matrix

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Shares QG.Boson QG.Canonical.StationFlags

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

structure StationCovariance (C : Amp → Amp → ℝ) : Prop where
  symm : ∀ f g, C f g = C g f
  sum : ∀ {ι : Type} [Fintype ι] {u v : Amp} (f : ι → Amp) (a : ι → ℝ),
    Amplitude u → (∀ i, Amplitude (f i)) → v =ᵐ[volume] ∑ i, a i • f i →
      C u v = ∑ i, a i * C u (f i)

theorem stationVacuum_covariance : StationCovariance (fun u v => 2 * (pairAmp u v).re) := by
  constructor
  · intro u v
    rw [← pair_conj, Complex.conj_re]
  · intro ι _ u v f a hu hf he
    rw [realFrame_pair_congr EventuallyEq.rfl he, stationPair_sum f hf hu]
    simp only [Complex.re_sum, Finset.mul_sum, Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact Finset.sum_congr rfl fun _ _ => by ring

variable {ι κ η : Type} {C : Amp → Amp → ℝ}

def stationCovMatrix (C : Amp → Amp → ℝ) (u : ι → Amp) (v : κ → Amp) :
    Matrix ι κ ℝ := fun i j => C (u i) (v j)

theorem StationCovariance.transpose (h : StationCovariance C) (u : ι → Amp) (v : κ → Amp) :
    (stationCovMatrix C u v).transpose = stationCovMatrix C v u := by
  ext i j
  exact h.symm _ _

theorem StationCovariance.mul [Fintype ι] (h : StationCovariance C)
    {u : ι → Amp} {v : κ → Amp} {z : η → Amp} (hu : ∀ i, Amplitude (u i))
    (hz : ∀ i, Amplitude (z i)) (A : Matrix ι κ ℝ)
    (hA : ∀ j, v j =ᵐ[volume] ∑ i, A i j • u i) :
    stationCovMatrix C z u * A = stationCovMatrix C z v := by
  ext i j
  rw [Matrix.mul_apply]
  change _ = C (z i) (v j)
  rw [h.sum u _ (hz i) hu (hA j)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable [Fintype ι]

def stationPortProjection (g : AxisIndex ι → Amp) (v : Amp) : Amp :=
  ∑ l, stationReturnedCoeff g v l • g l

theorem stationPortProjection_valid {g : AxisIndex ι → Amp}
    (hg : ∀ i, Amplitude (g i)) (v : Amp) :
    Amplitude (stationPortProjection g v) := (stationAxis_sum g hg _).1

theorem stationReturnedResidual_eq (g : AxisIndex ι → Amp) (v : Amp) :
    stationReturnedResidual g v = v - stationPortProjection g v := by
  simp only [stationReturnedResidual,stationPortProjection,Fintype.sum_prod_type,
    Fintype.sum_bool,add_comm]

variable {c : Constants} {x : Realized c} {w : Field x} {ref : Apparatus x}
  {G : ℝ → AxisIndex ι → Amp}

theorem stationVelocity_coeff (Q : Central (w := w) ref G)
    (hG : Shift (fun i => G 0 (i,false)) (fun i => G 0 (i,true))) (j i : AxisIndex ι) :
    (symplecticAdjoint Q.position * Q.velocity) i j =
      stationReturnedCoeff (G 0) (stationVelocity Q j) i := by
  rw [symplecticAdjoint, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc
    Q.position.transpose, stationVelocity_skew Q hG,
    Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rcases i with ⟨i,_|_⟩ <;>
    simp [symplecticMatrix,stationSkew,stationReturnedCoeff,ite_mul]

def stationMeanForm (Q : Central (w := w) ref G) (C : Amp → Amp → ℝ) : ℝ :=
  ∑ i, ∑ j, Q.coefficient i j * C (Q.ambient i) (Q.ambient j)

theorem stationMeanForm_eq (Q : Central (w := w) ref G)
    (hG : Shift (fun i => G 0 (i,false)) (fun i => G 0 (i,true)))
    (hC : StationCovariance C) :
    let g := G 0
    let v := stationVelocity Q
    let p := stationPortProjection g
    stationMeanForm Q C =
      (1/4:ℝ) * (-2 * (symplecticMatrix ι * stationCovMatrix C g v).trace +
        (symplecticMatrix ι * stationCovMatrix C g (p ∘ v)).trace) := by
  intro g v p
  let f := Q.ambient
  let B := stationQuadraticMatrix Q.position Q.velocity
  have hf := stationAxis_valid Q.symplectic
  have hg := stationAxis_valid hG
  have hLeft : Q.position.transpose * stationCovMatrix C f f = stationCovMatrix C g f := by
    have h := congrArg Matrix.transpose (hC.mul hf hf _ Q.central)
    rwa [Matrix.transpose_mul,hC.transpose,hC.transpose] at h
  have hp (j : AxisIndex ι) :
      (p ∘ v) j =ᵐ[volume] ∑ i, (symplecticAdjoint Q.position * Q.velocity) i j • g i := by
    simp_rw [stationVelocity_coeff Q hG]
    exact EventuallyEq.rfl
  change ∑ i, ∑ j, B i j * stationCovMatrix C f f i j = _
  rw [station_contract_trace, hC.transpose, station_quadratic_trace _ _ _ (hC.transpose f f),
    hLeft, hC.mul (v := v) hf hg Q.velocity (fun _ => EventuallyEq.rfl),
    hC.mul hf hg Q.position Q.central, hC.mul hg hg _ hp]

theorem station_skew_trace_bound (M : Matrix (AxisIndex ι) (AxisIndex ι) ℝ)
    {A : ℝ} (h : ∀ i j, |M i j| ≤ A) :
    |(symplecticMatrix ι * M).trace| ≤ Fintype.card (AxisIndex ι) * A := by
  rw [Matrix.trace]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  rintro ⟨i,_|_⟩ _ <;> rw [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  · simpa [symplecticMatrix,ite_mul] using h (i,true) (i,false)
  · simpa [symplecticMatrix,ite_mul] using h (i,false) (i,true)

theorem stationMeanForm_bound (Q : Central (w := w) ref G)
    (hG : Shift (fun i => G 0 (i,false)) (fun i => G 0 (i,true)))
    (hC : StationCovariance C) {A B : ℝ}
    (hv : ∀ i j, |C (G 0 i) (stationVelocity Q j)| ≤ A)
    (hp : ∀ i j, |C (G 0 i) (stationPortProjection (G 0) (stationVelocity Q j))| ≤ B) :
    |stationMeanForm Q C| ≤ Fintype.card (AxisIndex ι) * ((2*A+B)/4) := by
  rw [stationMeanForm_eq Q hG hC, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hv' := station_skew_trace_bound (stationCovMatrix C (G 0) (stationVelocity Q)) hv
  have hp' := station_skew_trace_bound
    (stationCovMatrix C (G 0) (stationPortProjection (G 0) ∘ stationVelocity Q)) hp
  linarith only [hv',hp']

end QG.Scalar.Measurements.Stations
