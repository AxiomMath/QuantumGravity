import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingScalarBound
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesResidual
import QG.Scalar.Measurements.Survey.Rim.PilotGrazingSignedHierarchy

/-! A single grazing hierarchy and its uniform Fourier residual across the signed interval. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1200000

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission MvPolynomial Set
open scoped Classical ContDiff Matrix InnerProductSpace SchwartzMap
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Phase" => Space3 × Space3
local notation "Poly" => MvPolynomial (Fin 3) ℂ
local notation "coeff " m:arg p:arg => AddMonoidAlgebra.coeff p m

private theorem grazingSeries_constant_bound {τ : Type} [DecidableEq τ]
    {M R : ℝ} (hR : 0 ≤ R) (G : τ → τ → Phase → ℂ) (B : Mat)
    (hG : ∀ a d, ‖G a d 0‖ ≤ M) (hB : ∀ i, ‖B i i‖ ≤ R) (a d : τ) :
    ‖pilotGrazingConstant G B a d‖ ≤ M + 3 * R / 2 := by
  have hTrace : ‖B.trace‖ ≤ 3 * R := by
    unfold Matrix.trace
    calc
      _ ≤ ∑ i, ‖B i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 3, R := Finset.sum_le_sum fun i _ => hB i
      _ = _ := by simp
  have hShift : ‖if a = d then Complex.I / 2 * B.trace else 0‖ ≤ 3 * R / 2 := by
    by_cases had : a = d
    · have hHalf : ‖Complex.I / 2‖ = (1 : ℝ) / 2 := by simp
      rw [ite_eq_left had, norm_mul, hHalf]
      linarith only [hTrace]
    · rw [ite_eq_right had, norm_zero]
      positivity
  exact (norm_add_le _ _).trans (add_le_add (hG a d) hShift)

/-- An initially empty leading component stays zero for a diagonal central row.
Off-diagonal central entries bounded by `l⁻¹` give a uniform bound after rescaling by `l`. -/
theorem pilotGrazingSeries_path_row (τ : Type) [Fintype τ] [DecidableEq τ]
    (n k j : ℕ) {c R b : ℝ} (hc : 0 < c) (hR : 1 ≤ R) (hb : 0 < b) (m : ℕ → ℕ)
    (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) :
    ∃ K ≥ (1:ℝ), ∃ S : ℕ × ℕ → ℝ, (∀ q, 0 ≤ S q) ∧
    ∀ {l : ℝ}, 1 ≤ l → ∀ (y p v w : ℝ → Space3)
      (F : ℝ → Phase → ℂ) (G : ℝ → τ → τ → Phase → ℂ) (A B C Z : ℝ → Mat)
      (u : ℕ → τ → Poly),
    (∀ i j, ContinuousOn (fun t => B t i j) (Icc (-b) b) ∧
      ContinuousOn (fun t => C t i j) (Icc (-b) b)) →
    (∀ a d, ContinuousOn (fun t => pilotGrazingConstant (G t) (B t) a d) (Icc (-b) b)) →
    (∀ i < k, ∀ h : PilotGrazingPair k, ∀ a d,
      ContinuousOn (fun t => pilotGrazingCoefficients (F t) (G t) i h a d) (Icc (-b) b)) →
    (∀ t ∈ Icc (-b) b, HasDerivAt y (v t) t ∧ HasDerivAt p (w t) t ∧
      PilotGrazingSymbolBounds l c k 2 m T (F t) ∧
      (∀ a d, PilotGrazingSymbolBounds l c k 0 m T (G t a d)) ∧
      PilotGrazingHamiltonJets (F t) (p t) (v t) (w t) (A t) (B t) (C t) ∧
      (C t)ᵀ = C t ∧ (Z t)ᵀ = Z t ∧
      (∀ i j, ‖B t i j‖ ≤ R ∧ ‖C t i j‖ ≤ R ∧ ‖Z t i j‖ ≤ R) ∧
      (∀ i j, HasDerivAt (fun s => Z s i j) (grazingGaussianRate (A t) (B t) (C t) (Z t) i j) t) ∧
      (∀ x : Space3, (1/2:ℝ)*‖x‖^2 ≤ grazingGaussianImag (Z t) x)) →
    (∀ i ≤ k, ∀ a, (u i a).totalDegree ≤ n+i*(k+2) ∧ ∀ h, ‖coeff h (u i a)‖ ≤ R) →
    ∃ q : ℝ → ℕ → τ → Poly, (∀ i ≤ k, q 0 i = u i ∧
      (∀ t a, (q t i a).totalDegree ≤ n+i*(k+2)) ∧
      ∀ t ∈ Icc (-b) b, ∀ a h, ‖coeff h (q t i a)‖ ≤ K ∧
        DifferentiableAt ℝ (fun s => coeff h (q s i a)) t) ∧
    ((∀ a : τ, u 0 a = 0 → (∀ t ∈ Icc (-b) b, ∀ d, d ≠ a → G t a d 0 = 0) →
      ∀ t ∈ Icc (-b) b, q t 0 a = 0) ∧
    (∀ a : τ, u 0 a = 0 → (∀ t ∈ Icc (-b) b, ∀ d, d ≠ a → ‖G t a d 0‖ ≤ l⁻¹) →
      ∀ t ∈ Icc (-b) b, ∀ h, l * ‖coeff h (q t 0 a)‖ ≤ K)) ∧
    ∀ t ∈ Icc (-b) b, ∃ g : ℕ → τ → 𝓢(Space3, ℂ),
      (∀ i ≤ k, ∀ d, (∀ x : Space3, g i d x = pilotGrazingEval (Z t) (q t i d) (fun j => x j)) ∧
        ∀ j, schwartzSeminormFamily ℝ Space3 ℂ j (g i d) ≤ S j) ∧
      ∀ a (z : Space3),
        let X := l • (z-y t)
        let phase := ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • p t) (z-y t)
        let op := phase * ∑ i ∈ Finset.range (k+1), ((l⁻¹:ℝ):ℂ)^i *
          pilotGrazingEnvelopeAction l (F t) (G t) (g i) a X
        let f := fun s => pilotGrazingSeries l (y s) (p s) (Z s) (q s) k a z
        DifferentiableAt ℝ f t ∧
          (1+‖X‖)^j * ‖Complex.I * deriv f t - op‖ ≤
            (l * Real.sqrt l) * (K * (l⁻¹)^(k+1)) := by
  let M := max R (max (T 0 + 3 * R / 2) (∑ i ∈ Finset.range (k+3), T i))
  have hRM : R ≤ M := le_max_left _ _
  have hConstantM : T 0 + 3 * R / 2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hCoeffM : (∑ i ∈ Finset.range (k+3), T i) ≤ M :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Kq, hKq, solve⟩ :=
    pilotGrazingHierarchy_signed (Fin 3) τ (PilotGrazingPair k) n (k+2) k hb (hR.trans hRM)
  obtain ⟨Kr, hKr, S, hS, residual⟩ :=
    pilotGrazingSeries_residual τ n k j hc (R := max R Kq) (hR.trans (le_max_left _ _)) m T hT
  obtain ⟨Ks, hKs, scalarBound⟩ :=
    pilotGrazingScalarBound τ hb (R := M) (K := Kq) (hR.trans hRM) hKq n
  let K := max (max Kq Kr) Ks
  have hQK : Kq ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hResK : Kr ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hScalarK : Ks ≤ K := le_max_right _ _
  refine ⟨K, hKs.trans hScalarK, S, hS, ?_⟩
  intro l hl y p v w F G A B C Z u hBC hd hD hData hu
  let d (t : ℝ) := pilotGrazingConstant (G t) (B t)
  let D (t : ℝ) := pilotGrazingCoefficients (k := k) (F t) (G t)
  have hCoeffs (t : ℝ) (ht : t ∈ Icc (-b) b) :=
    pilotGrazingCoefficients_bounds hc hT (F t) (G t) (hData t ht).2.2.1 (hData t ht).2.2.2.1
  have hCentral (t : ℝ) (ht : t ∈ Icc (-b) b) (a j : τ) : ‖d t a j‖ ≤ M := by
    obtain ⟨_, _, _, hG, _, _, _, hNorm, _, _⟩ := hData t ht
    have hG0 (a j : τ) : ‖G t a j 0‖ ≤ T 0 := by
      simpa only [norm_iteratedFDeriv_zero] using (hG a j).2.1 0 0 (by simpa using hc.le)
    exact (grazingSeries_constant_bound (zero_le_one.trans hR) (G t) (B t)
      hG0 (fun i => (hNorm i i).1) a j).trans hConstantM
  have hZero : (0 : ℝ) ∈ Icc (-b) b := ⟨neg_nonpos.mpr hb.le, hb.le⟩
  have hZContinuous (i j : Fin 3) : ContinuousOn (fun t => Z t i j) (Icc (-b) b) := by
    intro t ht
    obtain ⟨_, _, _, _, _, _, _, _, hZ, _⟩ := hData t ht
    exact (hZ i j).continuousAt.continuousWithinAt
  obtain ⟨q, hq⟩ := solve A B C Z d pilotGrazingPairX pilotGrazingPairP D u
    (fun i j => ⟨(hBC i j).1, (hBC i j).2, hZContinuous i j⟩) hd
    (fun i hi h => ⟨(hCoeffs 0 hZero i h).1, hD i hi h⟩)
    (fun t ht => by
      obtain ⟨_, _, _, _, _, hCs, hZs, hNorm, _, _⟩ := hData t ht
      refine ⟨hCs, hZs, fun i j => ?_, hCentral t ht, fun i _ h a d => ?_⟩
      · obtain ⟨hB, hC, hZ⟩ := hNorm i j
        exact ⟨hB.trans hRM, hC.trans hRM, hZ.trans hRM⟩
      · exact ((hCoeffs t ht i h).2 a d).trans hCoeffM)
    (fun i hi a => ⟨(hu i hi a).1, fun h => ((hu i hi a).2 h).trans hRM⟩)
  refine ⟨q, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hInit, hDegree, hTime⟩ := hq i hi
    refine ⟨hInit, hDegree, fun t ht a h => ?_⟩
    obtain ⟨hBound, hDeriv⟩ := hTime t ht a h
    exact ⟨hBound.trans hQK, hDeriv.differentiableAt⟩
  · constructor
    · intro a hInit hRow
      obtain ⟨hStart,hDegree,hDeriv⟩ := hq 0 (Nat.zero_le k)
      apply pilotGrazingScalarZero hb n A B C Z (fun t => d t a a) (fun t => q t 0 a)
        (fun i j => ⟨(hBC i j).1,(hBC i j).2,hZContinuous i j⟩) (hd a a)
      · intro t ht
        obtain ⟨_,_,_,_,_,hC,hZ,_⟩ := hData t ht
        exact ⟨hC,hZ⟩
      · intro t
        simpa only [zero_mul,add_zero] using hDegree t a
      · rw [hStart,hInit]
      · intro t ht h
        have hs : (∑ j, d t a j • q t 0 j) = d t a a • q t 0 a := by
          apply Finset.sum_eq_single a
          · intro j _ hj
            simp only [d,pilotGrazingConstant,Matrix.of_apply,hRow t ht j hj,
              ite_eq_right (Ne.symm hj),add_zero,zero_smul]
          · simp
        simpa only [pilotGrazingForcing,Finset.range_zero,Finset.sum_empty,hs,add_zero] using
          (hDeriv t ht a h).2
    · intro a hInit hRow
      obtain ⟨hStart, hDegree, hDeriv⟩ := hq 0 (Nat.zero_le k)
      have hSmall := scalarBound hl A B C Z d (fun t => q t 0) a
        (fun t ht => by
          obtain ⟨_, _, _, _, _, hCs, hZs, hNorm, _, _⟩ := hData t ht
          refine ⟨hCs, hZs, fun i j => ?_, hCentral t ht a a, ?_, ?_⟩
          · obtain ⟨hB, hC, hZ⟩ := hNorm i j
            exact ⟨hB.trans hRM, hC.trans hRM, hZ.trans hRM⟩
          · intro j hj
            simpa only [d, pilotGrazingConstant, Matrix.of_apply, ite_eq_right (Ne.symm hj), add_zero]
              using hRow t ht j hj
          · exact fun j h => (hDeriv t ht j h).1)
        (fun t => by simpa only [zero_mul, add_zero] using hDegree t a)
        (by rw [hStart, hInit])
        (fun t ht h => by
          simpa only [pilotGrazingForcing, Finset.range_zero, Finset.sum_empty, add_zero] using
            (hDeriv t ht a h).2)
      exact fun t ht h => (hSmall t ht h).trans hScalarK
  · intro t ht
    obtain ⟨hy, hp, hF, hG, hJets, _, hZs, hNorm, hZ, hImag⟩ := hData t ht
    obtain ⟨g, hg, hRes⟩ := residual hl hy hp (F t) (G t) hF hG (A t) (B t) (C t) hJets Z q hZs
      (fun i j => (hNorm i j).2.2.trans (le_max_left _ _)) hImag hZ
      (fun i hi => (hq i hi).2.1)
      (fun i hi a h => ((hq i hi).2.2 t ht a h).1.trans (le_max_right _ _))
      (fun i hi a h => ((hq i hi).2.2 t ht a h).2)
    refine ⟨g, hg, ?_⟩
    intro a z X phase op f
    obtain ⟨hDiff, hBound⟩ := hRes a z
    refine ⟨hDiff, hBound.trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hResK (by positivity)) (by positivity)

theorem pilotGrazingSeries_path (τ : Type) [Fintype τ] [DecidableEq τ]
    (n k j : ℕ) {c R b : ℝ} (hc : 0 < c) (hR : 1 ≤ R) (hb : 0 < b) (m : ℕ → ℕ)
    (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) :
    ∃ K ≥ (1:ℝ), ∃ S : ℕ × ℕ → ℝ, (∀ q, 0 ≤ S q) ∧
    ∀ {l : ℝ}, 1 ≤ l → ∀ (y p v w : ℝ → Space3)
      (F : ℝ → Phase → ℂ) (G : ℝ → τ → τ → Phase → ℂ) (A B C Z : ℝ → Mat)
      (u : ℕ → τ → Poly),
    (∀ i j, ContinuousOn (fun t => B t i j) (Icc (-b) b) ∧
      ContinuousOn (fun t => C t i j) (Icc (-b) b)) →
    (∀ a d, ContinuousOn (fun t => pilotGrazingConstant (G t) (B t) a d) (Icc (-b) b)) →
    (∀ i < k, ∀ h : PilotGrazingPair k, ∀ a d,
      ContinuousOn (fun t => pilotGrazingCoefficients (F t) (G t) i h a d) (Icc (-b) b)) →
    (∀ t ∈ Icc (-b) b, HasDerivAt y (v t) t ∧ HasDerivAt p (w t) t ∧
      PilotGrazingSymbolBounds l c k 2 m T (F t) ∧
      (∀ a d, PilotGrazingSymbolBounds l c k 0 m T (G t a d)) ∧
      PilotGrazingHamiltonJets (F t) (p t) (v t) (w t) (A t) (B t) (C t) ∧
      (C t)ᵀ = C t ∧ (Z t)ᵀ = Z t ∧
      (∀ i j, ‖B t i j‖ ≤ R ∧ ‖C t i j‖ ≤ R ∧ ‖Z t i j‖ ≤ R) ∧
      (∀ i j, HasDerivAt (fun s => Z s i j) (grazingGaussianRate (A t) (B t) (C t) (Z t) i j) t) ∧
      (∀ x : Space3, (1/2:ℝ)*‖x‖^2 ≤ grazingGaussianImag (Z t) x)) →
    (∀ i ≤ k, ∀ a, (u i a).totalDegree ≤ n+i*(k+2) ∧ ∀ h, ‖coeff h (u i a)‖ ≤ R) →
    ∃ q : ℝ → ℕ → τ → Poly, (∀ i ≤ k, q 0 i = u i ∧
      (∀ t a, (q t i a).totalDegree ≤ n+i*(k+2)) ∧
      ∀ t ∈ Icc (-b) b, ∀ a h, ‖coeff h (q t i a)‖ ≤ K ∧
        DifferentiableAt ℝ (fun s => coeff h (q s i a)) t) ∧
    ∀ t ∈ Icc (-b) b, ∃ g : ℕ → τ → 𝓢(Space3, ℂ),
      (∀ i ≤ k, ∀ d, (∀ x : Space3, g i d x = pilotGrazingEval (Z t) (q t i d) (fun j => x j)) ∧
        ∀ j, schwartzSeminormFamily ℝ Space3 ℂ j (g i d) ≤ S j) ∧
      ∀ a (z : Space3),
        let X := l • (z-y t)
        let phase := ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • p t) (z-y t)
        let op := phase * ∑ i ∈ Finset.range (k+1), ((l⁻¹:ℝ):ℂ)^i *
          pilotGrazingEnvelopeAction l (F t) (G t) (g i) a X
        let f := fun s => pilotGrazingSeries l (y s) (p s) (Z s) (q s) k a z
        DifferentiableAt ℝ f t ∧
          (1+‖X‖)^j * ‖Complex.I * deriv f t - op‖ ≤
            (l * Real.sqrt l) * (K * (l⁻¹)^(k+1)) := by
  obtain ⟨K,hK,S,hS,solve⟩ := pilotGrazingSeries_path_row τ n k j hc hR hb m T hT
  refine ⟨K,hK,S,hS,?_⟩
  intro l hl y p v w F G A B C Z u hBC hd hD hData hu
  obtain ⟨q,hq,_,hPath⟩ := solve hl y p v w F G A B C Z u hBC hd hD hData hu
  exact ⟨q,hq,hPath⟩

end QG.Scalar.Measurements.Stations
