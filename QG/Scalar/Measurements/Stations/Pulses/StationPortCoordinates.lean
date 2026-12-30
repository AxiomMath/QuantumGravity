import QG.Scalar.Measurements.Stations.Pulses.StationPortAlgebra
import QG.Scalar.Measurements.Stations.Pulses.StationQuadratureProjection
import QG.Scalar.Fields.Operators.ShiftPlane
import QG.Boson.RealFrame.Space

/-! Real and imaginary pairings and the physical port projection in
the finite symplectic coordinates of the central quadratic. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Matrix ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.Boson QG.Canonical.StationFlags QG.Scalar.Fields
open private ampLp_finite_sum real_smul_amp from QG.Scalar.Fields.Operators.ShiftPlane

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {α β ι κ : Type}

def stationCov (f : ι → Amp) (g : κ → Amp) : Matrix ι κ ℝ :=
  fun i j => 2 * (pairAmp (f i) (g j)).re

def stationSkew (f : ι → Amp) (g : κ → Amp) : Matrix ι κ ℝ :=
  fun i j => 2 * (pairAmp (f i) (g j)).im

theorem stationCov_transpose (f : ι → Amp) (g : κ → Amp) :
    (stationCov f g).transpose = stationCov g f := by
  ext i j
  simp only [Matrix.transpose_apply,stationCov,← pair_conj (g i) (f j),Complex.conj_re]

private theorem stationSkew_transpose (f : ι → Amp) (g : κ → Amp) :
    (stationSkew f g).transpose = -stationSkew g f := by
  ext i j
  simp only [Matrix.transpose_apply,Matrix.neg_apply,stationSkew,
    ← pair_conj (g i) (f j),Complex.conj_im,mul_neg]

theorem stationAxis_valid {f : AxisIndex α → Amp}
    (hf : Shift (fun i => f (i,false)) (fun i => f (i,true))) :
    ∀ i, Amplitude (f i) := by
  rintro ⟨i,_|_⟩
  · exact (hf.1 i).1
  · exact (hf.1 i).2

theorem stationSkew_canonical {f : AxisIndex α → Amp}
    (hf : Shift (fun i => f (i,false)) (fun i => f (i,true))) :
    stationSkew f f = symplecticMatrix α := by
  ext ⟨i,s⟩ ⟨j,t⟩
  cases s <;> cases t
  · simp [stationSkew,symplecticMatrix,(hf.2 i j).1]
  · simpa [stationSkew,symplecticMatrix] using (hf.2 i j).2.2
  · have h := (hf.2 j i).2.2
    simp only [stationSkew,← pair_conj (f (j,false)) (f (i,true)),Complex.conj_im,mul_neg,h]
    by_cases he : i = j <;> simp [symplecticMatrix,he,Ne.symm]
  · simp [stationSkew,symplecticMatrix,(hf.2 i j).2.1]

variable [Fintype ι]

theorem stationAxis_sum (f : ι → Amp) (hf : ∀ i, Amplitude (f i)) (a : ι → ℝ) :
    Amplitude (∑ i, a i • f i) ∧
      ampLp (∑ i, a i • f i) = ∑ i, (a i : ℂ) • ampLp (f i) := by
  have h := ampLp_finite_sum Finset.univ _ (fun i => line_valid (hf i) (a i))
  exact ⟨h.1,h.2.trans (Finset.sum_congr rfl fun i _ => by rw [real_smul_amp,ampLp_smul _ (hf i)])⟩

theorem stationPair_sum (f : ι → Amp) (hf : ∀ i, Amplitude (f i))
    {u : Amp} (hu : Amplitude u) (a : ι → ℝ) :
    pairAmp u (∑ i, a i • f i) = ∑ i, (a i : ℂ) * pairAmp u (f i) := by
  obtain ⟨hA,hS⟩ := stationAxis_sum f hf a
  rw [← ampLp_inner hu hA,hS,inner_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_right,ampLp_inner hu (hf i)]

theorem stationPair_mul {f : ι → Amp} {g : κ → Amp} {r : α → Amp}
    (hf : ∀ i, Amplitude (f i)) (hr : ∀ i, Amplitude (r i))
    (A : Matrix ι κ ℝ) (hA : ∀ j, g j =ᵐ[volume] ∑ i, A i j • f i) :
    stationCov r f * A = stationCov r g ∧ stationSkew r f * A = stationSkew r g := by
  constructor <;> ext i j <;>
    simp only [Matrix.mul_apply,stationCov,stationSkew,realFrame_pair_congr EventuallyEq.rfl (hA j),
      stationPair_sum f hf (hr i),Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,Finset.mul_sum] <;>
    exact Finset.sum_congr rfl fun k _ => by ring

variable [Fintype α] [Fintype β] {f : AxisIndex α → Amp} {g : AxisIndex β → Amp}

theorem stationSkew_coordinates
    (hf : Shift (fun i => f (i,false)) (fun i => f (i,true)))
    (hg : Shift (fun i => g (i,false)) (fun i => g (i,true)))
    (A : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (hA : ∀ j, g j =ᵐ[volume] ∑ i, A i j • f i) :
    A.transpose * symplecticMatrix α = stationSkew g f ∧ symplecticAdjoint A * A = 1 := by
  have h := congrArg Matrix.transpose
    (stationPair_mul (stationAxis_valid hf) (stationAxis_valid hf) A hA).2
  rw [Matrix.transpose_mul, stationSkew_canonical hf,station_symplectic_transpose, Matrix.mul_neg,
    stationSkew_transpose,neg_inj] at h
  refine ⟨h,?_⟩
  rw [symplecticAdjoint,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc A.transpose,h,
    (stationPair_mul (stationAxis_valid hf) (stationAxis_valid hg) A hA).2,
    stationSkew_canonical hg, Matrix.neg_mul,station_symplectic_sq,neg_neg]

theorem stationReturnedCoeff_matrix
    (hf : Shift (fun i => f (i,false)) (fun i => f (i,true)))
    (hg : Shift (fun i => g (i,false)) (fun i => g (i,true)))
    (A : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (hA : ∀ j, g j =ᵐ[volume] ∑ i, A i j • f i) (i : AxisIndex α) (j : AxisIndex β) :
    stationReturnedCoeff g (f i) j = symplecticAdjoint A j i := by
  rw [symplecticAdjoint, Matrix.mul_assoc, (stationSkew_coordinates hf hg A hA).1,
    Matrix.neg_mul,Matrix.neg_apply, Matrix.mul_apply,Fintype.sum_prod_type]
  rcases j with ⟨j,_|_⟩ <;>
    simp [symplecticMatrix,stationSkew,stationReturnedCoeff,ite_mul]

end QG.Scalar.Measurements.Stations
