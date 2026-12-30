import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCauchySynthesis
import QG.Boson.LabelBounds

/-! The same finite mixed-Gram inverse in every weighted one-body norm. -/

noncomputable section

open ContinuousLinearMap QG.ScalarModel QG.Boson QG.Canonical.InstalledSupply
open scoped Classical InnerProductSpace Matrix.Norms.L2Operator

namespace QG.Scalar.Laboratory

open private compactGram_operator from QG.Scalar.Measurements.NullFaces.Operators.FaceCompactGramSynthesis
open private mixColumns amplitude_finset_sum from QG.Scalar.Laboratory.Controls.WorkingCorrection

variable {ι : Type} [Fintype ι]

private def oneDateCollarSynthesis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ι → F) : EuclideanSpace ℝ ι →L[ℝ] F :=
  ((EuclideanSpace.basisFun ι ℝ).toBasis.constr ℝ f).toContinuousLinearMap

private theorem oneDateCollarSynthesis_column {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ι → F) (i : ι) :
    oneDateCollarSynthesis f (EuclideanSpace.basisFun ι ℝ i) = f i := by
  simp [oneDateCollarSynthesis]

/-- Without changing the basis or the compact labels, ordinary column
errors bound the mixed Gram in the Euclidean operator norm. -/
theorem oneDate_compactGram_bound_of_pair_columns (q p q₀ p₀ : ι → Amp)
    (hq : ∀ i, Amplitude (q i)) (hp : ∀ i, Amplitude (p i))
    (hq₀ : ∀ i, Amplitude (q₀ i)) (hp₀ : ∀ i, Amplitude (p₀ i))
    (hGram₀ : workingGram q₀ p₀ = 1)
    (hRefQ : ∀ i, ‖ampLp (q₀ i)‖ ≤ 1/2) (hRefP : ∀ i, ‖ampLp (p₀ i)‖ ≤ 1)
    {εq εp : ℝ} (hεq : 0 ≤ εq) (hεp : 0 ≤ εp)
    (hErrQ : ∀ i, ‖ampLp (q i - q₀ i)‖ ≤ εq)
    (hErrP : ∀ i, ‖ampLp (p i - p₀ i)‖ ≤ εp) :
    ‖workingGram q p - 1‖ ≤ (Fintype.card ι : ℝ)^2 * (2*εq * (1 + εp) + εp) := by
  let Q := oneDateCollarSynthesis fun i => compactRealRead ((2 * Complex.I) • ampLp (q i))
  let P := oneDateCollarSynthesis fun i => compactRealRead (ampLp (p i))
  let Q₀ := oneDateCollarSynthesis fun i => compactRealRead ((2 * Complex.I) • ampLp (q₀ i))
  let P₀ := oneDateCollarSynthesis fun i => compactRealRead (ampLp (p₀ i))
  have hCanon : Q₀.adjoint.comp P₀ = 1 := by
    rw [← compactGram_operator q₀ p₀ hq₀ hp₀ Q₀ P₀
      (oneDateCollarSynthesis_column _) (oneDateCollarSynthesis_column _), hGram₀, map_one]
  have hTwoI : ‖(2 * Complex.I : ℂ)‖ = 2 := by rw [norm_mul, Complex.norm_I, mul_one]; norm_num
  have hQ (i : ι) : ‖(Q - Q₀) (EuclideanSpace.basisFun ι ℝ i)‖ ≤ 2*εq := by
    simp only [Q,Q₀, sub_apply, oneDateCollarSynthesis_column]
    change ‖(2 * Complex.I) • ampLp (q i) - (2 * Complex.I) • ampLp (q₀ i)‖ ≤ _
    rw [← smul_sub, ← ampLp_sub (hq i) (hq₀ i), norm_smul, hTwoI]
    exact mul_le_mul_of_nonneg_left (hErrQ i) (by norm_num)
  have hP (i : ι) : ‖(P - P₀) (EuclideanSpace.basisFun ι ℝ i)‖ ≤ εp := by
    simp only [P,P₀, sub_apply, oneDateCollarSynthesis_column]
    change ‖ampLp (p i) - ampLp (p₀ i)‖ ≤ _
    rw [← ampLp_sub (hp i) (hp₀ i)]
    exact hErrP i
  have hPnorm : ‖P‖ ≤ (Fintype.card ι : ℝ) * (1 + εp) := by
    apply oneDate_synthesis_le_of_columns _ (by positivity)
    intro i
    rw [oneDateCollarSynthesis_column]
    change ‖ampLp (p i)‖ ≤ _
    calc
      _ = ‖ampLp (p₀ i) + (ampLp (p i) - ampLp (p₀ i))‖ := by congr 1; abel
      _ ≤ ‖ampLp (p₀ i)‖ + ‖ampLp (p i) - ampLp (p₀ i)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hRefP i) (by rw [← ampLp_sub (hp i) (hp₀ i)]; exact hErrP i)
  have hQnorm : ‖Q₀‖ ≤ (Fintype.card ι : ℝ) := by
    have hBound := oneDate_synthesis_le_of_columns Q₀ (show (0 : ℝ) ≤ 1 by norm_num) (fun i => by
      rw [oneDateCollarSynthesis_column]
      change ‖(2 * Complex.I) • ampLp (q₀ i)‖ ≤ _
      rw [norm_smul, hTwoI]
      linarith [hRefQ i])
    simpa only [mul_one] using hBound
  calc
    _ ≤ (Fintype.card ι : ℝ) * (2*εq * ‖P‖ + ‖Q₀‖ * εp) :=
      oneDate_compactGram_le_of_columns q p hq hp Q P Q₀ P₀
        (oneDateCollarSynthesis_column _) (oneDateCollarSynthesis_column _) hCanon
        (by positivity) hεp hQ hP
    _ ≤ (Fintype.card ι : ℝ) *
        (2*εq * ((Fintype.card ι : ℝ) * (1+εp)) + (Fintype.card ι : ℝ) * εp) := by
      gcongr
    _ = _ := by ring

private theorem oneDate_weightAmp_mix (w : Space3 → ℝ) (M : Matrix ι ι ℝ) (p : ι → Amp) (j : ι) :
    weightAmp w (mixColumns M p j) = ∑ i, M i j • weightAmp w (p i) := by
  funext k a
  simp only [weightAmp, mixColumns, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype ι] in
private theorem oneDate_ampLp_sum (s : Finset ι) (f : ι → Amp) (hf : ∀ i, Amplitude (f i)) :
    ampLp (∑ i ∈ s, f i) = ∑ i ∈ s, ampLp (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi hs =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      ampLp_add (hf i) (amplitude_finset_sum _ _ fun i _ => hf i), hs]

/-- For every weight admitting the original compact momentum columns, the
same canonical Gram inverse corrects the weighted columns. Both the weighted
synthesis estimate and the amplitude remain attached to the literal inverse. -/
theorem oneDate_compactGram_weighted_inverse (q p : ι → Amp)
    (hG : ‖workingGram q p - 1‖ ≤ 1/2) (w : Space3 → ℝ)
    (hp : ∀ i, Amplitude (weightAmp w (p i))) {B : ℝ} (hB : 0 ≤ B)
    (hCols : ∀ i, ‖ampLp (weightAmp w (p i))‖ ≤ B) :
    (∀ i, Amplitude (weightAmp w (correctMomentum q p i))) ∧
    (∀ i, ‖ampLp (weightAmp w (correctMomentum q p i)) - ampLp (weightAmp w (p i))‖ ≤
      2 * ((Fintype.card ι : ℝ) * B) * ‖workingGram q p - 1‖) := by
  let F := CompactRealFrame
  let G := workingGram q p
  let P : EuclideanSpace ℝ ι →L[ℝ] F :=
    oneDateCollarSynthesis fun i => compactRealRead (ampLp (weightAmp w (p i)))
  have hP : ‖P‖ ≤ (Fintype.card ι : ℝ) * B := by
    apply oneDate_synthesis_le_of_columns P hB
    intro i
    rw [oneDateCollarSynthesis_column]
    exact hCols i
  obtain ⟨hRows,hNorm⟩ := compactGram_correctSynthesis G hG P
  let T := P.comp (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) G⁻¹)
  have valid (i j : ι) : Amplitude (G⁻¹ i j • weightAmp w (p i)) := by
    rw [← Complex.coe_smul]
    exact amplitude_smul _ (hp i)
  refine ⟨fun j => ?_, fun j => ?_⟩
  · rw [correctMomentum, oneDate_weightAmp_mix]
    exact amplitude_finset_sum _ _ fun i _ => valid i j
  · let e := EuclideanSpace.basisFun ι ℝ
    have hT : T (e j) = compactRealRead (ampLp (weightAmp w (correctMomentum q p j))) := by
      rw [correctMomentum, oneDate_weightAmp_mix, oneDate_ampLp_sum _ _ (fun i => valid i j)]
      rw [show T (e j) = ∑ i, G⁻¹ i j • P (e i) from hRows j]
      simp only [P, e, oneDateCollarSynthesis_column]
      change _ = ∑ i, ampLp (G⁻¹ i j • weightAmp w (p i))
      apply Finset.sum_congr rfl
      intro i _
      rw [← Complex.coe_smul, ampLp_smul _ (hp i)]
      rfl
    calc
      _ = ‖(T - P) (e j)‖ := by rw [sub_apply, hT, oneDateCollarSynthesis_column]; rfl
      _ ≤ ‖T - P‖ := by simpa only [e.orthonormal.norm_eq_one, mul_one] using (T - P).le_opNorm (e j)
      _ ≤ _ := hNorm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hP (by norm_num)) (norm_nonneg _))

end QG.Scalar.Laboratory
