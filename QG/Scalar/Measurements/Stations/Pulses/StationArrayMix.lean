import QG.Scalar.Measurements.Stations.Readout.StationPassiveRadial
import QG.Scalar.Measurements.Stations.Pulses.StationPortCoordinates
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

/-! Selected radial mixing is an isometric embedding of real station coefficients. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Matrix

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Shares QG.Boson
open QG.Canonical.StationRows
open private passiveBlocks passiveBlocks_orthogonal from QG.Scalar.Measurements.Stations.Readout.StationPassiveRadial
open private stationSkew_transpose from QG.Scalar.Measurements.Stations.Pulses.StationPortCoordinates
open private amplitude_of_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {N : ℕ} {k : Scale N}

private abbrev ArrayFibre (k : Scale N) := Fin k.cols × Fin k.s × Fin 5

private def arrayRadialIndex (A : Layout k) : A.Ports ≃ Fin A.rows × ArrayFibre k where
  toFun i := (i.1.1,i.1.2,i.2)
  invFun i := ((i.1,i.2.1),i.2.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def arrayRadialMatrix (A : Layout k) : Matrix A.Ports A.Ports ℝ :=
  (passiveBlocks (fun j : ArrayFibre k => A.mixing j.2.1 j.2.2)).submatrix
    (arrayRadialIndex A) (arrayRadialIndex A)

private theorem arrayRadialMatrix_orthogonal (A : Layout k) :
    (arrayRadialMatrix A)ᵀ * arrayRadialMatrix A = 1 := by
  let R (j : ArrayFibre k) := A.mixing j.2.1 j.2.2
  let e := arrayRadialIndex A
  have hR : (passiveBlocks R)ᵀ * passiveBlocks R = 1 :=
    passiveBlocks_orthogonal R (fun j => A.orthogonal j.2.1 j.2.2)
  change (passiveBlocks R)ᵀ.submatrix e e * (passiveBlocks R).submatrix e e = 1
  rw [Matrix.submatrix_mul_equiv, hR, Matrix.submatrix_one_equiv]

private theorem writtenPort_injective (A : Layout k) : Function.Injective A.writtenPort := by
  intro i j h
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · exact A.select.injective (congrArg (fun p : A.Ports => p.1.1) h)
  · exact congrArg (fun p : A.Ports => p.1.2) h
  · exact congrArg (fun p : A.Ports => p.2) h

/-- Every written port selects the corresponding column of the full
radial mixing matrix. -/
def stationArrayMixMatrix (A : Layout k) : Matrix A.Ports k.Ports ℝ :=
  (arrayRadialMatrix A).submatrix id A.writtenPort

theorem stationArrayMixMatrix_orthogonal (A : Layout k) :
    (stationArrayMixMatrix A)ᵀ * stationArrayMixMatrix A = 1 := by
  change (arrayRadialMatrix A)ᵀ.submatrix A.writtenPort (Equiv.refl A.Ports) *
    (arrayRadialMatrix A).submatrix (Equiv.refl A.Ports) A.writtenPort = 1
  rw [Matrix.submatrix_mul_equiv, arrayRadialMatrix_orthogonal A]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simp
  · have he : A.writtenPort i ≠ A.writtenPort j := fun he => h (writtenPort_injective A he)
    simp [h, he]

theorem stationArrayMixMatrix_selected {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Layout k) (f : A.Ports → E) (i : k.Ports) :
    (∑ j, stationArrayMixMatrix A j i • f j) = A.selected f i := by
  let e := arrayRadialIndex A
  let R (j : ArrayFibre k) := A.mixing j.2.1 j.2.2
  change (∑ j, passiveBlocks R (e j) (e (A.writtenPort i)) • f j) = _
  calc
    _ = ∑ j : Fin A.rows × ArrayFibre k, passiveBlocks R j (e (A.writtenPort i)) • f (e.symm j) := by
      apply Fintype.sum_equiv e
      intro j
      rw [e.symm_apply_apply]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold Layout.selected
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [passiveBlocks, e, arrayRadialIndex, Equiv.coe_fn_mk, Equiv.symm_mk,
        Layout.writtenPort, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, R]

def stationArrayMixCoefficients (A : Layout k) (a : k.Ports → Bool → ℝ) (j : A.Ports) (s : Bool) : ℝ :=
  (stationArrayMixMatrix A).mulVec (fun i => a i s) j

theorem stationArrayMixCoefficients_sq (A : Layout k) (a : k.Ports → Bool → ℝ) :
    (∑ j, ∑ s, (stationArrayMixCoefficients A a j s)^2) = ∑ i, ∑ s, (a i s)^2 := by
  have h (s : Bool) : (∑ j, (stationArrayMixCoefficients A a j s)^2) = ∑ i, (a i s)^2 := by
    let M := stationArrayMixMatrix A
    let v (i : k.Ports) := a i s
    have he : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, stationArrayMixMatrix_orthogonal A, Matrix.vecMul_one]
    change (∑ j, (M *ᵥ v) j ^ 2) = ∑ i, (v i)^2
    simpa only [dotProduct, ← pow_two] using he
  calc
    _ = ∑ s, ∑ j, (stationArrayMixCoefficients A a j s)^2 := Finset.sum_comm
    _ = ∑ s, ∑ i, (a i s)^2 := Finset.sum_congr rfl fun s _ => h s
    _ = _ := Finset.sum_comm

/-- Regroup a selected synthesis by the original rows, in the profile
space as well as on the equatorial amplitudes. -/
theorem stationArrayMix_sum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Layout k) (f : A.Ports → Bool → E) (a : k.Ports → Bool → ℝ) :
    (∑ i, ∑ s, a i s • (∑ j, stationArrayMixMatrix A j i • f j s)) =
      ∑ j, ∑ s, stationArrayMixCoefficients A a j s • f j s := by
  calc
    _ = ∑ s, ∑ i, a i s • (∑ j, stationArrayMixMatrix A j i • f j s) := Finset.sum_comm
    _ = ∑ s, ∑ j, stationArrayMixCoefficients A a j s • f j s := by
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold stationArrayMixCoefficients Matrix.mulVec dotProduct
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    _ = _ := Finset.sum_comm

theorem stationArrayMix_synthesis (A : Layout k) {f : A.Ports → Bool → Amp}
    {g : k.Ports → Bool → Amp}
    (h : ∀ i s, g i s =ᵐ[volume] ∑ j, stationArrayMixMatrix A j i • f j s)
    (a : k.Ports → Bool → ℝ) :
    (∑ i, ∑ s, a i s • g i s) =ᵐ[volume] ∑ j, ∑ s, stationArrayMixCoefficients A a j s • f j s := by
  rw [← stationArrayMix_sum A f a]
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with v hv
  simp only [Finset.sum_apply, Pi.smul_apply, hv]

private theorem stationSkew_mixed {α β : Type} [Fintype α] [Fintype β]
    {f g : α → Amp} {u v : β → Amp} (hf : ∀ i, Amplitude (f i)) (hg : ∀ i, Amplitude (g i))
    (hu : ∀ i, Amplitude (u i)) (M : Matrix α β ℝ)
    (hU : ∀ j, u j =ᵐ[volume] ∑ i, M i j • f i) (hV : ∀ j, v j =ᵐ[volume] ∑ i, M i j • g i) :
    stationSkew u v = Mᵀ * stationSkew f g * M := by
  have hLeft := congrArg Matrix.transpose (stationPair_mul hf hg M hU).2
  rw [Matrix.transpose_mul, stationSkew_transpose, stationSkew_transpose, Matrix.mul_neg, neg_inj] at hLeft
  rw [← (stationPair_mul hg hu M hV).2, ← hLeft]

theorem stationArrayMix_shift (A : Layout k) {f : A.Ports → Bool → Amp}
    {g : k.Ports → Bool → Amp} (hf : Shift (fun i => f i false) (fun i => f i true))
    (h : ∀ i s, g i s =ᵐ[volume] ∑ j, stationArrayMixMatrix A j i • f j s) :
    Shift (fun i => g i false) (fun i => g i true) := by
  let M := stationArrayMixMatrix A
  let q (i : A.Ports) := f i false
  let p (i : A.Ports) := f i true
  let Q (i : k.Ports) := g i false
  let P (i : k.Ports) := g i true
  have hq : ∀ i, Amplitude (q i) := fun i => (hf.1 i).1
  have hp : ∀ i, Amplitude (p i) := fun i => (hf.1 i).2
  have hQ : ∀ i, Amplitude (Q i) := fun i =>
    amplitude_of_ae_eq (stationAxis_sum q hq (fun j => M j i)).1 (h i false).symm
  have hP : ∀ i, Amplitude (P i) := fun i =>
    amplitude_of_ae_eq (stationAxis_sum p hp (fun j => M j i)).1 (h i true).symm
  have hqq : stationSkew q q = 0 := by ext i j; simp [stationSkew,q,(hf.2 i j).1]
  have hpp : stationSkew p p = 0 := by ext i j; simp [stationSkew,p,(hf.2 i j).2.1]
  have hqp : stationSkew q p = 1 := by
    ext i j
    by_cases he : i = j <;> simpa [stationSkew,q,p,Matrix.one_apply,he] using (hf.2 i j).2.2
  have hQQ : stationSkew Q Q = 0 := by
    rw [stationSkew_mixed hq hq hQ M (fun i => h i false) (fun i => h i false), hqq, Matrix.mul_zero, Matrix.zero_mul]
  have hPP : stationSkew P P = 0 := by
    rw [stationSkew_mixed hp hp hP M (fun i => h i true) (fun i => h i true), hpp, Matrix.mul_zero, Matrix.zero_mul]
  have hQP : stationSkew Q P = 1 := by
    rw [stationSkew_mixed hq hp hQ M (fun i => h i false) (fun i => h i true), hqp, Matrix.mul_one]
    exact stationArrayMixMatrix_orthogonal A
  refine ⟨fun i => ⟨hQ i,hP i⟩, fun i j => ⟨?_, ?_, ?_⟩⟩
  · simpa [stationSkew,Q] using congrFun (congrFun hQQ i) j
  · simpa [stationSkew,P] using congrFun (congrFun hPP i) j
  · by_cases he : i = j <;>
      simpa [stationSkew, Q, P, Matrix.one_apply, he] using congrFun (congrFun hQP i) j

end QG.Scalar.Measurements.Stations
