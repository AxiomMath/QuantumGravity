import QG.Scalar.Measurements.NullFaces.Operators.FaceTensorCut
import QG.Scalar.Measurements.NullFaces.Operators.FaceClippedGenerator
import QG.Spectral.Cuts
import QG.Spectral.Powers
import QG.Recognition.Stone

/-! Separated spectral products for the actual two clipping legs. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Integration

open private faceEnergyPhase faceEnergyPhase_add from QG.Scalar.Measurements.NullFaces.Operators.FaceCombinedEnergy
open private faceSplit_op_eq_of_diag from QG.Scalar.Measurements.NullFaces.Operators.FaceTensorCut

variable {H K Y : Hilbert}

private def faceRealPairDot : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q : ℝ × ℝ => p.1 * q.1 + p.2 * q.2)
    (by intros; simp only [Prod.fst_add, Prod.snd_add]; ring)
    (by intros; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (by intros; simp only [Prod.fst_add, Prod.snd_add]; ring)
    (by intros; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

private def facePairWave (t x : ℝ × ℝ) : ℂ := wave t.1 x.1 * wave t.2 x.2

private theorem facePairWave_borel (t : ℝ × ℝ) : IsBoundedBorel (facePairWave t) :=
  ⟨((waveBB t.1).1.comp measurable_fst).mul ((waveBB t.2).1.comp measurable_snd),
    1, fun x => by simp [facePairWave, waveNorm]⟩

private theorem facePairWave_determines : Determines facePairWave := by
  intro μ ν _ _ h
  have hc : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => faceRealPairDot p.1 p.2 := by
    simp only [faceRealPairDot, LinearMap.mk₂_apply]
    fun_prop
  have hSep (p : ℝ × ℝ) (hp : p ≠ 0) : faceRealPairDot p ≠ 0 := by
    intro hf
    apply hp
    have h₁ := DFunLike.congr_fun hf ((1, 0) : ℝ × ℝ)
    have h₂ := DFunLike.congr_fun hf ((0, 1) : ℝ × ℝ)
    simp [faceRealPairDot] at h₁ h₂
    exact Prod.ext h₁ h₂
  apply ext_of_integral_char_eq Real.continuous_probChar Real.probChar_ne_one hSep hc
  intro t
  have ht : facePairWave t = ⇑(BoundedContinuousFunction.char Real.continuous_probChar hc t) := by
    ext x
    change wave t.1 x.1 * wave t.2 x.2 = Complex.exp ((faceRealPairDot x t : ℝ) * Complex.I)
    simp only [wave, faceRealPairDot, LinearMap.mk₂_apply, ← Complex.exp_add,
      Complex.ofReal_add, Complex.ofReal_mul]
    congr 1
    ring
  rw [← ht]
  exact h t

private theorem facePairBorel {f g : ℝ → ℂ} (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) :
    IsBoundedBorel (fun p : ℝ × ℝ => f p.1 * g p.2) := by
  obtain ⟨M, hM₀, hM⟩ := bbBound hf
  obtain ⟨N, _, hN⟩ := bbBound hg
  refine ⟨(hf.1.comp measurable_fst).mul (hg.1.comp measurable_snd), M * N, fun p => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hM p.1) (hN p.2) (norm_nonneg _) hM₀

theorem faceJointQuadrature_exists (J : Split H K Y) (A : Spectrum H) (B : Spectrum K) :
    ∃ S : Spectral Y (ℝ × ℝ),
      (∀ x y, S.law (J.pair x y) = (A.law x).prod (B.law y)) ∧
      ∀ {f g : ℝ → ℂ}, IsBoundedBorel f → IsBoundedBorel g →
        S.bounded (fun p : ℝ × ℝ => f p.1 * g p.2) =
          J.left.pull (A.bounded f) * J.right.pull (B.bounded g) := by
  let U (t : ℝ × ℝ) := splitUnitary J (faceEnergyPhase A t.1) (faceEnergyPhase B t.2)
  have hGroup (t q : ℝ × ℝ) (v : Y.E) : U t (U q v) = U (t + q) v := by
    have h : (U q).trans (U t) = U (t + q) := by
      apply unitaryOnTotal (pairTotal J)
      rintro ⟨x,y⟩
      simp only [U, LinearIsometryEquiv.trans_apply, splitUnitary_pair, faceEnergyPhase_add,
        Prod.fst_add, Prod.snd_add]
    exact DFunLike.congr_fun h v
  have hChar (p : H.E × K.E) (t : ℝ × ℝ) :
      ⟪J.pair p.1 p.2, U t (J.pair p.1 p.2)⟫_ℂ =
        ∫ x, facePairWave t x ∂(A.law p.1).prod (B.law p.2) := by
    let := A.finite p.1
    let := B.finite p.2
    simp only [facePairWave]
    rw [show U t (J.pair p.1 p.2) =
      J.pair (A.bounded (wave t.1) p.1) (B.bounded (wave t.2) p.2) from splitUnitary_pair J _ _ _ _,
      J.inner, boundedDiag A (waveBB _), boundedDiag B (waveBB _), integral_prod_mul]
  have hFinite (p : H.E × K.E) : IsFiniteMeasure ((A.law p.1).prod (B.law p.2)) := by
    let := A.finite p.1
    let := B.finite p.2
    infer_instance
  have hZero : facePairWave 0 = 1 := by
    ext p
    simp [facePairWave, waveZero]
  have hAdd (t q : ℝ × ℝ) : facePairWave (t + q) = facePairWave t * facePairWave q := by
    ext p
    simp only [facePairWave, Prod.fst_add, Prod.snd_add, waveAdd, Pi.mul_apply]
    ring
  have hNeg (t : ℝ × ℝ) : facePairWave (-t) = star (facePairWave t) := by
    ext p
    simp only [facePairWave, Prod.fst_neg, Prod.snd_neg, waveNeg, Pi.star_apply, star_mul']
  obtain ⟨S, hLaw, _⟩ := spectralOfCharacters facePairWave facePairWave_borel hZero hAdd hNeg
    facePairWave_determines U hGroup (pairTotal J) hFinite hChar
  refine ⟨S, fun x y => hLaw (x,y), fun {f g} hf hg => ?_⟩
  apply faceSplit_op_eq_of_diag J
  intro x y
  let := A.finite x
  let := B.finite y
  rw [boundedDiag S (facePairBorel hf hg), hLaw (x,y), integral_prod_mul,
    mul_apply_eq_comp, J.second, J.first, J.inner, boundedDiag A hf, boundedDiag B hg]

def faceJointQuadratureSpectrum (J : Split H K Y) (A : Spectrum H) (B : Spectrum K) :
    Spectral Y (ℝ × ℝ) := (faceJointQuadrature_exists J A B).choose

theorem faceJointQuadrature_law (J : Split H K Y) (A : Spectrum H) (B : Spectrum K)
    (x : H.E) (y : K.E) :
    (faceJointQuadratureSpectrum J A B).law (J.pair x y) = (A.law x).prod (B.law y) :=
  (faceJointQuadrature_exists J A B).choose_spec.1 x y

/-- The unclipped product is the maximal multiplier on the separated
joint quadrature spectrum. -/
def faceQuadratureProduct (p : ℝ × ℝ) : ℂ := freq p.1 * freq p.2

theorem faceQuadratureProduct_measurable : Measurable faceQuadratureProduct :=
  (freqMeas.comp measurable_fst).mul (freqMeas.comp measurable_snd)

private def faceProductClamp (n : ℕ) (p : ℝ × ℝ) : ℂ :=
  faceSignedClamp n p.1 * faceSignedClamp n p.2

private theorem faceSignedClamp_le (n : ℕ) (x : ℝ) : ‖faceSignedClamp n x‖ ≤ ‖freq x‖ := by
  rw [faceSignedClamp, freq, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact ⟨(le_min (by linarith [abs_nonneg x]) (neg_abs_le x)).trans (le_max_right _ _),
    max_le (by linarith [abs_nonneg x]) ((min_le_right _ _).trans (le_abs_self x))⟩

private theorem faceProductClamp_le (n : ℕ) (p : ℝ × ℝ) :
    ‖faceProductClamp n p‖ ≤ ‖faceQuadratureProduct p‖ := by
  simp only [faceProductClamp, faceQuadratureProduct, norm_mul]
  exact mul_le_mul (faceSignedClamp_le n p.1) (faceSignedClamp_le n p.2) (norm_nonneg _) (norm_nonneg _)

private theorem faceProductClamp_tendsto (p : ℝ × ℝ) :
    Tendsto (fun n => faceProductClamp n p) atTop (𝓝 (faceQuadratureProduct p)) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max |p.1| |p.2|)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hn' : max |p.1| |p.2| ≤ (n : ℝ) := hn₀.trans (Nat.cast_le.mpr hn)
  have h₁ := abs_le.mp ((le_max_left _ _).trans hn')
  have h₂ := abs_le.mp ((le_max_right _ _).trans hn')
  simp [faceProductClamp, faceQuadratureProduct, faceSignedClamp, freq,
    min_eq_right h₁.2, min_eq_right h₂.2, max_eq_right h₁.1, max_eq_right h₂.1]

theorem faceClippedProduct_graph (S : Spectral Y (ℝ × ℝ)) (v z : Y.E)
    (h : Graph (S.mult faceQuadratureProduct) v z) :
    Tendsto (fun n => S.bounded (faceProductClamp n) v) atTop (𝓝 z) ∧
      ∀ n, ‖S.bounded (faceProductClamp n) v - z‖ ≤ 2 * ‖z‖ := by
  have hb (n : ℕ) : IsBoundedBorel (faceProductClamp n) :=
    facePairBorel (faceSignedClamp_borel (Nat.cast_nonneg n))
      (faceSignedClamp_borel (Nat.cast_nonneg n))
  constructor
  · apply (QG.Spectral.graphByCuts faceQuadratureProduct_measurable hb
      (Eventually.of_forall fun n => ae_of_all _ (faceProductClamp_le n))
      (ae_of_all _ faceProductClamp_tendsto)).mp h
  · intro n
    obtain ⟨w, hw, hle⟩ := QG.Spectral.graphOfDomination (hb n).1
      faceQuadratureProduct_measurable h (show 0 ≤ (1 : ℝ) by norm_num)
      (ae_of_all _ fun p => by simpa only [one_mul] using faceProductClamp_le n p)
    have he := QG.Spectral.graphUnique (QG.Spectral.graphBounded S (hb n) v) hw
    rw [he]
    linarith [norm_sub_le w z]

private theorem faceCutGraph_operator (P : Op Y) (hP : P * P = P) (T : PartialOp Y)
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ v, P v = v → ∃ z, Graph T v z ∧ ‖z‖ ≤ M * ‖v‖) :
    ∃ W : Op Y, ∀ v, P v = v → Graph T v (W v) ∧ ‖W v‖ ≤ M * ‖v‖ := by
  have hFixed (v : Y.E) : P (P v) = P v := DFunLike.congr_fun hP v
  have hAll (v : Y.E) : ∃ z, Graph T (P v) z ∧ ‖z‖ ≤ M * ‖P v‖ := h _ (hFixed v)
  let g := T.toFun.comp (P.toLinearMap.codRestrict T.domain fun v => (hAll v).choose_spec.1.choose)
  have hGraph (v : Y.E) : Graph T (P v) (g v) := ⟨(hAll v).choose_spec.1.choose, rfl⟩
  have hBound (v : Y.E) : ‖g v‖ ≤ M * ‖P‖ * ‖v‖ := by
    obtain ⟨z, hz, hNorm⟩ := hAll v
    rw [QG.Spectral.graphUnique (hGraph v) hz, mul_assoc]
    exact hNorm.trans (mul_le_mul_of_nonneg_left (P.le_opNorm v) hM)
  refine ⟨g.mkContinuous _ hBound, fun v hv => ?_⟩
  obtain ⟨z, hz, hNorm⟩ := hAll v
  have hEq := QG.Spectral.graphUnique (hGraph v) hz
  change Graph T v (g v) ∧ ‖g v‖ ≤ _
  rw [hEq]
  rw [hv] at hz hNorm
  exact ⟨hz, hNorm⟩

/-- Bounded representatives of the actual separated products on the fixed
cut give strong convergence and one fixed-family bound for all heights. -/
theorem faceClippedGenerator_of_productGraphs {μ : Type} (J : Split H K Y)
    (terms : Finset μ) (left : μ → Spectrum H) (right : μ → Spectrum K) (coeff : μ → ℝ)
    (P : Op Y) (hP : P * P = P)
    (hProducts : ∀ i : terms, ∃ M ≥ 0, ∀ v, P v = v →
      ∃ z, Graph ((faceJointQuadratureSpectrum J (left i) (right i)).mult faceQuadratureProduct) v z ∧
        ‖z‖ ≤ M * ‖v‖) :
    ∃ (W : terms → Op Y), (∀ (i : terms) v, P v = v →
      Graph ((faceJointQuadratureSpectrum J (left i) (right i)).mult faceQuadratureProduct) v (W i v)) ∧
      let T : Op Y := ∑ i : terms, (coeff i : ℂ) • W i
      (∀ v, P v = v →
        Tendsto (fun n : ℕ => faceClippedGenerator J terms left right coeff n v) atTop (𝓝 (T v))) ∧
      ∃ M ≥ 0, ∀ (n : ℕ) v, P v = v →
        ‖faceClippedGenerator J terms left right coeff n v - T v‖ ≤ M * ‖v‖ := by
  choose M hM hGraphs using hProducts
  have hW' (i : terms) := faceCutGraph_operator P hP
    ((faceJointQuadratureSpectrum J (left i) (right i)).mult faceQuadratureProduct) (hM i) (hGraphs i)
  choose W hW using hW'
  let X (n : ℕ) (i : terms) : Op Y :=
    J.left.pull (faceSpectralClamp (left i) n) * J.right.pull (faceSpectralClamp (right i) n)
  have hX (n : ℕ) (i : terms) :
      (faceJointQuadratureSpectrum J (left i) (right i)).bounded (faceProductClamp n) = X n i :=
    (faceJointQuadrature_exists J (left i) (right i)).choose_spec.2
      (faceSignedClamp_borel (Nat.cast_nonneg n)) (faceSignedClamp_borel (Nat.cast_nonneg n))
  have hClip (n : ℕ) :
      faceClippedGenerator J terms left right coeff n = ∑ i : terms, (coeff i : ℂ) • X n i := by
    unfold faceClippedGenerator
    rw [← Finset.sum_coe_sort]
  have hT (i : terms) (v : Y.E) (hv : P v = v) :
      Tendsto (fun n => X n i v) atTop (𝓝 (W i v)) ∧
      ∀ n, ‖X n i v - W i v‖ ≤ 2 * (M i * ‖v‖) := by
    have h := faceClippedProduct_graph _ v (W i v) (hW i v hv).1
    simp_rw [hX] at h
    exact ⟨h.1, fun n => (h.2 n).trans (mul_le_mul_of_nonneg_left (hW i v hv).2 (by norm_num))⟩
  refine ⟨W, fun i v hv => (hW i v hv).1, ?_, ?_⟩
  · intro v hv
    simp only [hClip, sum_apply, smul_apply]
    exact tendsto_finsetSum _ fun i _ => (hT i v hv).1.const_smul (coeff i : ℂ)
  · refine ⟨∑ i : terms, ‖(coeff i : ℂ)‖ * (2 * M i),
      Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (hM i))), ?_⟩
    intro n v hv
    simp only [hClip, sum_apply, smul_apply, ← Finset.sum_sub_distrib, ← smul_sub, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using (hT i v hv).2 n) (norm_nonneg _)

end QG.Scalar.Laboratory
