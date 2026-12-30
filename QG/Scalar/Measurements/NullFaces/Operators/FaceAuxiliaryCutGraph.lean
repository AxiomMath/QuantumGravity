import QG.Scalar.Measurements.NullFaces.Operators.FaceAuxiliaryBasisGraph
import QG.Scalar.Measurements.NullFaces.Operators.FaceHighBandStonePremise
import QG.Scalar.Measurements.NullFaces.Operators.FaceCubicSelectedCut

/-! The copied Stone graphs on the selected dyadic cut are the existing
weighted oscillator ladders, after removal of the copied-mode weight. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Witness

open private faceAuxiliaryLowerIndex faceAuxiliaryLowerIndex_mem faceAuxiliaryLower_adjoint_eq
  faceAuxiliaryLabel_step from QG.Scalar.Measurements.NullFaces.Operators.FaceAuxiliaryLowering
open private faceCubicSelected_nonneg from QG.Scalar.Measurements.NullFaces.Operators.FaceCubicSelectedCut

variable {K : Hilbert} {ι : Type}

private theorem faceAuxiliaryBasis_entry (b : HilbertBasis (ι → ℕ) ℂ K.E) (j a : ι → ℕ) :
    ⟪b j,b a⟫_ℂ = if j = a then 1 else 0 := by
  rcases eq_or_ne j a with rfl | h
  · simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1]
  · rw [ite_eq_right h]
    exact b.orthonormal.2 h

private theorem faceAuxiliaryPrevious_add_step (a : ι → ℕ) (i : ι) (ha : 0 < a i) :
    faceAuxiliaryPrevious a i + faceAuxiliaryStep i = a := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simpa [faceAuxiliaryPrevious_self, faceAuxiliaryStep] using Nat.sub_add_cancel (show 1 ≤ a j by omega)
  · simp [Pi.add_apply, faceAuxiliaryPrevious_of_ne _ h, faceAuxiliaryStep, h]

section Basis
variable [Fintype ι]

private theorem faceAuxiliaryLower_basis (b : HilbertBasis (ι → ℕ) ℂ K.E) (w : ι → ℝ)
    (hw : ∀ j, 0 < w j) {D : ℝ} (i : ι) (a : ι → ℕ) (ha : faceAuxiliaryLabel w a ≤ D) :
    faceAuxiliaryLower b w hw D i (b a) =
      ((faceAuxiliaryLowerWeight (w i) : ℂ) * (Real.sqrt (a i : ℝ) : ℂ)) •
        b (faceAuxiliaryPrevious a i) := by
  simp only [faceAuxiliaryLower, sum_apply, smul_apply, InnerProductSpace.rankOne_apply,
    faceAuxiliaryBasis_entry]
  by_cases h : 0 < a i
  · let p := faceAuxiliaryPrevious a i
    have hp : p + faceAuxiliaryStep i = a := faceAuxiliaryPrevious_add_step a i h
    have hm : p ∈ faceAuxiliaryLowerIndex w hw D i :=
      (faceAuxiliaryLowerIndex_mem w hw D i p).mpr (hp ▸ ha)
    rw [Finset.sum_eq_single_of_mem p hm]
    · rw [hp, ite_eq_left rfl, one_smul, faceAuxiliaryLowerCoeff, Complex.ofReal_mul]
      have hs : (p i : ℝ) + 1 = a i := by
        have hh : p i + 1 = a i := by simpa [faceAuxiliaryStep, Pi.add_apply] using congrFun hp i
        exact_mod_cast hh
      rw [hs]
    · intro j _ hj
      have hne : j + faceAuxiliaryStep i ≠ a := by
        rw [← hp]
        exact fun hh => hj (add_right_cancel hh)
      rw [ite_eq_right hne, zero_smul, smul_zero]
  · have hzero : a i = 0 := by omega
    rw [hzero]
    simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, mul_zero, zero_smul]
    apply Finset.sum_eq_zero
    intro j _
    have hne : j + faceAuxiliaryStep i ≠ a := by
      intro hj
      have he : j i + 1 = 0 := by simpa [Pi.add_apply, faceAuxiliaryStep, hzero] using congrFun hj i
      exact Nat.succ_ne_zero _ he
    rw [ite_eq_right hne, zero_smul, smul_zero]

private theorem faceAuxiliaryCreate_basis (b : HilbertBasis (ι → ℕ) ℂ K.E) (w : ι → ℝ)
    (hw : ∀ j, 0 < w j) {D R : ℝ} (i : ι) (hi : w i ≤ R) (a : ι → ℕ)
    (ha : faceAuxiliaryLabel w a ≤ D) :
    (faceAuxiliaryLower b w hw (D + R) i).adjoint (b a) =
      ((faceAuxiliaryLowerWeight (w i) : ℂ) * (Real.sqrt (a i + 1 : ℝ) : ℂ)) •
        b (a + faceAuxiliaryStep i) := by
  rw [faceAuxiliaryLower_adjoint_eq]
  simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply, faceAuxiliaryBasis_entry]
  have hs : a ∈ faceAuxiliaryLowerIndex w hw (D + R) i := by
    apply (faceAuxiliaryLowerIndex_mem w hw _ i a).mpr
    rw [faceAuxiliaryLabel_step]
    exact add_le_add ha hi
  rw [Finset.sum_eq_single_of_mem a hs]
  · rw [ite_eq_left rfl, one_smul, faceAuxiliaryLowerCoeff, Complex.ofReal_mul]
  · intro j _ hj
    rw [ite_eq_right hj, zero_smul, smul_zero]

end Basis

/-- A nonzero copied mode supported below the dyadic anchor has a band
edge at most that anchor. This supplies the enlargement for creation. -/
theorem faceAuxiliaryDyadic_weight_le {hbar R : ℝ} (hR : 0 < R) (m : ℤ)
    {f : Amp} (hf : pairAmp f f = 1)
    (hLow : ∀ᵐ k ∂volume, R < hbar * ‖k‖ → f k = 0)
    (hBand : ∀ᵐ k ∂volume,
      hbar * ‖k‖ ∉ Ioc (R * (2 : ℝ) ^ (m - 1)) (R * (2 : ℝ) ^ m) → f k = 0) :
    R * (2 : ℝ) ^ m ≤ R := by
  by_contra! hw
  have hm : 0 < m := by
    by_contra! hm
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left
      (zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) hm) hR.le).trans_eq (mul_one _))) hw
  have he : R ≤ R * (2 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [← mul_one R]
    exact mul_le_mul_of_nonneg_left (one_le_zpow₀ (by norm_num) (by omega)) hR.le
  have hz : f =ᵐ[volume] 0 := by
    filter_upwards [hLow, hBand] with k hk hkb
    by_cases h : R < hbar * ‖k‖
    · exact hk h
    · exact hkb fun hIn => h (he.trans_lt hIn.1)
  have h := realFrame_pair_congr hz hz
  rw [hf] at h
  norm_num [pairAmp] at h

section Selected

variable {H : Hilbert} {hbar : ℝ} {u : ι → Amp} {s : Finset ι}
  (F : Fock H hbar) (hu : ∀ j, Amplitude (u j))
  (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
  (B : Spectrum (faceSelectedFock F u s)) (w : s → ℝ)
  (hB : ∀ t c, B.bounded (wave t) (faceSelectedExp F u s c) =
    faceSelectedExp F u s (faceStepCoordinates w t c))

include hB in
private theorem faceAuxiliaryProject_basis (D : ℝ) (a : s → ℕ) :
    let b := faceAuxiliaryOccupationBasis F hu hOrtho
    B.P (Iic D) (b a) = if faceAuxiliaryLabel w a ≤ D then b a else 0 := by
  intro b
  apply b.repr.injective
  apply lp.ext
  funext j
  rw [faceAuxiliaryOccupation_cut F hu hOrtho B hB measurableSet_Iic]
  change (if faceAuxiliaryLabel w j ≤ D then b.repr (b a) j else 0) = _
  rcases eq_or_ne j a with rfl | hj
  · split <;> simp [*]
  · have hz : b.repr (b a) j = 0 := by rw [b.repr_apply_apply, faceAuxiliaryBasis_entry, ite_eq_right hj]
    rw [hz, ite_self]
    split <;> simp [*]

/-- The bounded representative of the native copied quadrature on the
selected dyadic cut. The creation term uses the enlarged output cut. -/
def faceAuxiliaryQuadratureCut {K : Hilbert} (b : HilbertBasis (s → ℕ) ℂ K.E)
    (w : s → ℝ) (hw : ∀ j, 0 < w j) (D R : ℝ) (i : s) (z : ℂ) : Op K :=
  let q := z / (faceAuxiliaryLowerWeight (w i) : ℂ)
  (-Complex.I) • (q • (faceAuxiliaryLower b w hw (D + R) i).adjoint -
    conj q • faceAuxiliaryLower b w hw D i)

set_option maxHeartbeats 700000 in
include hB in
/-- The maximal native copied Stone graph on every vector of the original
selected cut. The linear combination recovers the unweighted quadrature. -/
theorem faceAuxiliarySpectrum_cut_graph (hw : ∀ j, 0 < w j) {D R : ℝ} (i : s) (hi : w i ≤ R)
    (z : ℂ) (x : (faceSelectedFock F u s).E) (hx : B.P (Iic D) x = x) :
    let b := faceAuxiliaryOccupationBasis F hu hOrtho
    Graph (faceAuxiliarySpectrum F hu i z).operator x (faceAuxiliaryQuadratureCut b w hw D R i z x) := by
  intro b
  let X := faceAuxiliaryQuadratureCut b w hw D R i z
  let A := faceAuxiliarySpectrum F hu i z
  apply faceSpectrum_cut_graph_of_total (e := b) (basisTotal b) A (B.P (Iic D)) X _ x hx
  intro a
  have hp := faceAuxiliaryProject_basis F hu hOrtho B w hB D a
  change B.P (Iic D) (b a) = _ at hp
  rw [hp]
  by_cases ha : faceAuxiliaryLabel w a ≤ D
  · rw [ite_eq_left ha]
    refine ⟨X (b a), ?_, fun _ => rfl⟩
    have hc : (faceAuxiliaryLowerWeight (w i) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by unfold faceAuxiliaryLowerWeight; positivity)
    have hq : z / (faceAuxiliaryLowerWeight (w i) : ℂ) * (faceAuxiliaryLowerWeight (w i) : ℂ) = z :=
      div_mul_cancel₀ z hc
    have hq' := congrArg conj hq
    simp only [map_mul, Complex.conj_ofReal] at hq'
    have he : X (b a) =
        (-Complex.I) • ((z * (Real.sqrt (a i + 1 : ℝ) : ℂ)) • b (a + faceAuxiliaryStep i) -
          (conj z * (Real.sqrt (a i : ℝ) : ℂ)) • b (faceAuxiliaryPrevious a i)) := by
      simp only [X, faceAuxiliaryQuadratureCut, smul_apply, sub_apply, smul_smul,
        faceAuxiliaryLower_basis b w hw i a ha, faceAuxiliaryCreate_basis b w hw i hi a ha,
        ← mul_assoc, hq, hq']
    rw [he]
    exact faceAuxiliarySpectrum_basis_graph F hu hOrtho i z a
  · rw [ite_eq_right ha, map_zero]
    exact ⟨0, graphMem.mpr (A.mult freq).graph.zero_mem, fun _ => rfl⟩

set_option maxHeartbeats 650000 in
include hB in
/-- The copied real and imaginary quadratures use the same signs as the
passive swap, with both ladders referred to their original dyadic cuts. -/
theorem faceAuxiliarySpectrum_quadrature_graphs (hw : ∀ j, 0 < w j) {D R : ℝ}
    (i : s) (hi : w i ≤ R) (x : (faceSelectedFock F u s).E) (hx : B.P (Iic D) x = x) :
    let b := faceAuxiliaryOccupationBasis F hu hOrtho
    let a := faceAuxiliaryLower b w hw D i x
    let aStar := (faceAuxiliaryLower b w hw (D + R) i).adjoint x
    let k := (Real.sqrt 2 : ℂ)⁻¹ * (faceAuxiliaryLowerWeight (w i) : ℂ)⁻¹
    Graph (faceAuxiliarySpectrum F hu i (Complex.I / (Real.sqrt 2 : ℂ))).operator x
      (k • (a + aStar)) ∧
    Graph (faceAuxiliarySpectrum F hu i (-1 / (Real.sqrt 2 : ℂ))).operator x
      (k • ((-Complex.I) • (a - aStar))) := by
  intro b a aStar k
  have hk : conj k = k := by
    simp only [k, map_mul, map_inv₀, Complex.conj_ofReal]
  have hQ : (Complex.I / (Real.sqrt 2 : ℂ)) / (faceAuxiliaryLowerWeight (w i) : ℂ) = Complex.I * k := by
    simp only [div_eq_mul_inv, k, mul_assoc]
  have hP : (-1 / (Real.sqrt 2 : ℂ)) / (faceAuxiliaryLowerWeight (w i) : ℂ) = -k := by
    simp only [div_eq_mul_inv, neg_mul, one_mul, k]
  constructor
  · have h := faceAuxiliarySpectrum_cut_graph F hu hOrtho B w hB hw i hi
      (Complex.I / (Real.sqrt 2 : ℂ)) x hx
    change Graph _ x ((-Complex.I) • ((Complex.I / (Real.sqrt 2 : ℂ) /
      (faceAuxiliaryLowerWeight (w i) : ℂ)) • aStar -
      conj (Complex.I / (Real.sqrt 2 : ℂ) / (faceAuxiliaryLowerWeight (w i) : ℂ)) • a)) at h
    rw [hQ, map_mul, Complex.conj_I, hk, smul_sub, smul_smul, smul_smul] at h
    rw [show -Complex.I * (Complex.I * k) = k by
      rw [← mul_assoc, neg_mul, ← pow_two, Complex.I_sq, neg_neg, one_mul]] at h
    rw [show -Complex.I * (-Complex.I * k) = -k by
      rw [← mul_assoc, neg_mul_neg, ← pow_two, Complex.I_sq, neg_one_mul]] at h
    simpa only [neg_smul, sub_neg_eq_add, add_comm, smul_add] using h
  · have h := faceAuxiliarySpectrum_cut_graph F hu hOrtho B w hB hw i hi
      (-1 / (Real.sqrt 2 : ℂ)) x hx
    change Graph _ x ((-Complex.I) • ((-1 / (Real.sqrt 2 : ℂ) /
      (faceAuxiliaryLowerWeight (w i) : ℂ)) • aStar -
      conj (-1 / (Real.sqrt 2 : ℂ) / (faceAuxiliaryLowerWeight (w i) : ℂ)) • a)) at h
    simp only [hP, map_neg, hk, neg_smul, neg_sub_neg, ← smul_sub] at h ⊢
    rw [smul_neg, smul_comm k Complex.I]
    exact h

include hB in
/-- With the copied graph supplied, the remaining input for a native
quadrature product is the projected system Stone graph. -/
theorem faceAuxiliary_joint_cut_graph {Y : Hilbert} (J : Split H (faceSelectedFock F u s) Y)
    {ω : Space3 → ℝ} (hm : Measurable ω) (hω : ∀ k, 0 ≤ ω k)
    (C : Spectrum Y) (hC : ∀ x a, C.law (J.pair x a) = faceCombinedLaw (faceStepEnergy F hm) B x a)
    (hw : ∀ j, 0 < w j) {D R : ℝ} (i : s) (hi : w i ≤ R) (z : ℂ)
    (A : Spectrum H) (X : Op H)
    (hSystem : ∀ x, (faceStepEnergy F hm).P (Iic D) x = x → Graph (A.mult freq) x (X x))
    (v : Y.E) (hv : C.P (Iic D) v = v) :
    let b := faceAuxiliaryOccupationBasis F hu hOrtho
    Graph ((faceJointQuadratureSpectrum J A (faceAuxiliarySpectrum F hu i z)).mult faceQuadratureProduct) v
      ((J.left.pull X * J.right.pull (faceAuxiliaryQuadratureCut b w hw D R i z)) v) :=
  faceJointQuadrature_cut_graph J (faceStepEnergy F hm) A B (faceAuxiliarySpectrum F hu i z) C hC
    (faceStepLaw_nonneg F hm hω) (faceCubicSelected_nonneg F hu hOrtho B w hB hw) D X _ hSystem
    (fun x hx => faceAuxiliarySpectrum_cut_graph F hu hOrtho B w hB hw i hi z x hx) v hv

end Selected
end QG.Scalar.Laboratory
