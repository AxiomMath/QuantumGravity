import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMeasurementChannel
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateFiniteRelative
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateReferenceCompression
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateRareCQ

/-! The original classical measurement gain is read by a canonical
reference test with the ensemble label retained as a finite register. -/

noncomputable section

open scoped Classical InnerProductSpace ComplexOrder ENNReal

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Comm QG.Witness QG.Recognition QG.Scalar.Records
open ReferenceCompression (extract extract_action pushed pushed_reduced finite_test_expansion)
open private readOutput readOutput_read from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateFlagEntropy
open private measurementSqrt_inner from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMeasurementChannel
open private finiteNormalMixture from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateRareWitness

variable {H E L : Hilbert} {M : Algebra H} {n : ℕ}

private theorem measurementOutcome_read (D : Measurement H M n) (ρ : State H) (i : Fin n) :
    (outcome D ρ i : ℂ) = ρ.read (D.effect i) := by
  have h (v : H.E) : ((⟪v, D.effect i v⟫_ℂ).re : ℂ) = ⟪v, D.effect i v⟫_ℂ := by
    rw [← measurementSqrt_inner D i v, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  unfold outcome probability Density.read
  rw [Complex.re_tsum (readSum ρ (D.effect i)).summable, Complex.ofReal_tsum]
  exact tsum_congr fun i => h _

private theorem measurementOutcome_nonneg (D : Measurement H M n) (ρ : State H) (i : Fin n) :
    0 ≤ outcome D ρ i := by
  refine HasSum.nonneg (fun j => ?_) (Complex.hasSum_re (readSum ρ (D.effect i)))
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (D.positive i)).re_inner_nonneg_right _

private theorem measurementOutcome_sum (D : Measurement H M n) (ρ : State H) :
    ∑ i, outcome D ρ i = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  simp_rw [measurementOutcome_read]
  change ∑ i, readFunctional (H := H) ρ (D.effect i) = 1
  rw [← map_sum, D.complete]
  exact readOne ρ

private theorem measurementOutcome_mixture (D : Measurement H M n) (a : Ensemble H) (i : Fin n) :
    outcome D a.average i = ∑ j, a.p j * outcome D (a.state j) i := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul, measurementOutcome_read]
  exact a.law.2.2 _

private theorem measurementChannel_read (D : Measurement H M n) (J : Split H (Dits n) E)
    (ρ : State H) (T : Op (Dits n)) :
    ρ.read ((measurementChannel D J).pull T) =
      ∑ i, (outcome D ρ i : ℂ) * ⟪ket i,T (ket i)⟫_ℂ := by
  rw [measurementChannel_pull]
  change readFunctional (H := H) ρ _ = _
  rw [map_sum]
  simp_rw [map_smul, smul_eq_mul, measurementOutcome_read, mul_comm]
  rfl

private theorem entropyWeight_mul (p q : ℝ) :
    entropyWeight (p*q) = q*entropyWeight p + p*entropyWeight q := by
  by_cases hp : p = 0
  · simp [hp, entropyWeight]
  by_cases hq : q = 0
  · simp [hq, entropyWeight]
  rw [entropyWeight, entropyWeight, entropyWeight, Real.log_mul hp hq]
  ring

private theorem entropy_of_finite_basis {K : Hilbert} {ι : Type} [Fintype ι]
    [FiniteDimensional ℂ K.E] (ρ : State K) (b : OrthonormalBasis ι ℂ K.E) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (hr : ∀ U : Op K, ρ.read U = ∑ i, (p i : ℂ) * ⟪b i, U (b i)⟫_ℂ) :
    entropy ρ = ∑ i, entropyWeight (p i) := by
  let e := Fintype.equivFin ι
  have h := entropy_spectral ρ (b.reindex e) (p ∘ e.symm) (fun i => hp (e.symm i))
    ((e.symm.sum_comp p).trans hm) (fun U => by
      simpa only [OrthonormalBasis.reindex_apply, Function.comp_apply] using
        (hr U).trans (e.symm.sum_comp (fun i => (p i : ℂ) * ⟪b i, U (b i)⟫_ℂ)).symm)
  exact (entropyRead_unique (finiteEntropy ρ) h).trans
    (e.symm.sum_comp (entropyWeight ∘ p))

set_option maxHeartbeats 700000 in
/-- Original ensemble measurement gain as a reference test on exactly
the original average. The access hypothesis holds for every generated
fixed-mark algebra by its double-commutant definition. -/
theorem measurementGain_referenceTest (D : Measurement H M n) (a : Ensemble H)
    (N : Algebra H) (hM : M = commutant N) :
    referenceTest M a.average (ENNReal.ofReal (gain a D)) := by
  obtain ⟨T, ⟨J⟩⟩ := hasSplit H (Dits n)
  obtain ⟨L, ⟨X⟩⟩ := hasSplit H (Dits a.n)
  obtain ⟨E, ⟨Y⟩⟩ := hasSplit (Dits n) (Dits a.n)
  let Λ := measurementChannel D J
  let Ψ := extract X Y Λ
  have hΨ := extract_action X Y Λ
  choose branch hbranch using fun i : Fin a.n => independentState X (a.state i) (stateAt i)
  obtain ⟨ω, hω⟩ := finiteNormalMixture branch a.p a.law.1 a.law.2.1
  let τ := pushed Ψ ω
  have hτ := pushed_reduced Ψ ω
  let x := EuclideanSpace.basisFun (Fin n) ℂ
  let y := EuclideanSpace.basisFun (Fin a.n) ℂ
  let b := productBasis Y x y
  let : FiniteDimensional ℂ E.E := b.toBasis.finiteDimensional_of_finite
  have hLeft : Reduced X.left.pull ω a.average := by
    intro P
    rw [a.law.2.2, hω.2.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := hbranch i P 1
    rw [X.right.total, mul_one, readOne, mul_one] at hi
    rw [hi]
  let r (ij : Fin n × Fin a.n) := a.p ij.2 * outcome D (a.state ij.2) ij.1
  have hr (ij : Fin n × Fin a.n) : 0 ≤ r ij :=
    mul_nonneg (a.law.1 _) (measurementOutcome_nonneg D _ _)
  have hOut : ∀ j, ∑ i, r (j,i) = outcome D a.average j :=
    fun j => (measurementOutcome_mixture D a j).symm
  have hIn : ∀ i, ∑ j, r (j,i) = a.p i := by
    intro i
    simp only [r, ← Finset.mul_sum, measurementOutcome_sum, mul_one]
  have hMass : ∑ ij, r ij = 1 := by
    rw [Fintype.sum_prod_type, show (∑ j, ∑ i, r (j,i)) = ∑ j, outcome D a.average j from
      Finset.sum_congr rfl fun j _ => hOut j, measurementOutcome_sum]
  obtain ⟨σ, hσ⟩ := finiteNormalMixture
    (fun ij => Density.pure (b ij) (b.norm_eq_one ij)) r hr hMass
  have hReadσ (U : Op E) : σ.read U = ∑ ij, (r ij : ℂ) * ⟪b ij, U (b ij)⟫_ℂ := by
    rw [hσ.2.2]
    exact Finset.sum_congr rfl fun ij _ => congrArg ((r ij : ℂ) * ·) (pureRead _ _ _)
  have hAgree (P : Op (Dits n)) (Q : Op (Dits a.n)) :
      τ.read (Y.left.pull P * Y.right.pull Q) = σ.read (Y.left.pull P * Y.right.pull Q) := by
    rw [hτ, hΨ.2.2.2, hω.2.2, hReadσ, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (a.p i : ℂ) * (branch i).read (X.left.pull (Λ.pull P) * X.right.pull Q) = _
    have hi : (stateAt i).read Q = ⟪ket i,Q (ket i)⟫_ℂ :=
      pureRead (H := Dits a.n) (ket i) ((EuclideanSpace.basisFun (Fin a.n) ℂ).norm_eq_one i) Q
    rw [hbranch i, measurementChannel_read, hi]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [b, productBasis_apply, mul_apply_eq_comp, Y.second, Y.first, Y.inner, r,
      Complex.ofReal_mul]
    change _ = (a.p i : ℂ) * (outcome D (a.state i) j : ℂ) *
      (⟪ket j,P (ket j)⟫_ℂ * ⟪ket i,Q (ket i)⟫_ℂ)
    ring
  have hRead (U : Op E) : τ.read U = ∑ ij, (r ij : ℂ) * ⟪b ij, U (b ij)⟫_ℂ := by
    rw [← hReadσ]
    change readFunctional (H := E) τ U = readFunctional (H := E) σ U
    rw [finite_test_expansion Y y U]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hAgree _ _
  have hReadLeft (P : Op (Dits n)) :
      (readOutput Y.left τ).read P = ∑ j, (outcome D a.average j : ℂ) * ⟪x j,P (x j)⟫_ℂ := by
    rw [readOutput_read, hRead, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [b, productBasis_apply, Y.first, Y.inner, y.inner_eq_one, mul_one, ← Finset.sum_mul]
    rw [← Complex.ofReal_sum, hOut]
  have hReadRight (Q : Op (Dits a.n)) :
      (readOutput Y.right τ).read Q = ∑ i, (a.p i : ℂ) * ⟪y i,Q (y i)⟫_ℂ := by
    rw [readOutput_read, hRead, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [b, productBasis_apply, Y.second, Y.inner, x.inner_eq_one, one_mul, ← Finset.sum_mul]
    rw [← Complex.ofReal_sum, hIn]
  have hEntropy : ∑ ij, entropyWeight (r ij) =
      shannon a.p + ∑ i, a.p i * shannon (outcome D (a.state i)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    unfold shannon
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [r, entropyWeight_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, measurementOutcome_sum, one_mul]
  have hInfo : quantumInfo Y τ (ENNReal.ofReal (gain a D)) := by
    apply (quantumInfo_iff_splitEntropyInformation Y τ _).mpr
    congr 1
    unfold splitEntropyInformation gain
    rw [entropy_of_finite_basis (readOutput Y.left τ) x (outcome D a.average)
      (measurementOutcome_nonneg D _) (measurementOutcome_sum D _) hReadLeft,
      entropy_of_finite_basis (readOutput Y.right τ) y a.p a.law.1 a.law.2.1 hReadRight,
      entropy_of_finite_basis τ b r hr hMass hRead, hEntropy]
    unfold shannon
    ring
  exact ⟨Dits a.n, L, X, ω, hLeft, n, E, Y, Λ, Ψ, τ, measurementChannel_access D J N hM,
    hΨ, hτ, hInfo⟩

end QG.Scalar.Laboratory
