import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingMatrixSymbol
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSchwartz

/-! Uniform weighted residual for the moving grazing series and its Fourier action. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open private phase_norm from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope

set_option autoImplicit false
set_option maxHeartbeats 1200000

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission MvPolynomial
open scoped Classical ContDiff Matrix InnerProductSpace SchwartzMap
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Phase" => Space3 × Space3
local notation "Poly" => MvPolynomial (Fin 3) ℂ
local notation "coeff " m:arg p:arg => AddMonoidAlgebra.coeff p m

private theorem grazingSeries_order (ε : ℂ) (k : ℕ) (L : ℕ → ℂ) (H : ℕ → ℕ → ℂ) :
    (∑ i ∈ Finset.range (k+1), ε^i * L i) +
      (∑ h ∈ Finset.range k, ∑ i ∈ Finset.range (k+1), ε^(h+1+i) * H h i) =
    ∑ i ∈ Finset.range (k+1), ε^i * (L i + ∑ h ∈ Finset.range k, ε^(h+1) * H h i) := by
  rw [Finset.sum_comm]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => ?_
  rw [pow_add]
  ac_rfl

theorem pilotGrazingSeries_residual (τ : Type) [Fintype τ] [DecidableEq τ]
    (n k j : ℕ) {c R : ℝ} (hc : 0 < c) (hR : 1 ≤ R) (m : ℕ → ℕ)
    (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) :
    ∃ K ≥ (1:ℝ), ∃ S : ℕ × ℕ → ℝ, (∀ q, 0 ≤ S q) ∧
    ∀ {l t : ℝ}, 1 ≤ l → ∀ {y p : ℝ → Space3} {v w : Space3},
    HasDerivAt y v t → HasDerivAt p w t →
    ∀ (F : Phase → ℂ) (G : τ → τ → Phase → ℂ), PilotGrazingSymbolBounds l c k 2 m T F →
    (∀ a b, PilotGrazingSymbolBounds l c k 0 m T (G a b)) →
    ∀ (A B C : Mat), PilotGrazingHamiltonJets F (p t) v w A B C →
    ∀ (Z : ℝ → Mat) (q : ℝ → ℕ → τ → Poly),
    (Z t)ᵀ = Z t → (∀ i j, ‖Z t i j‖ ≤ R) →
    (∀ x : Space3, (1/2:ℝ)*‖x‖^2 ≤ grazingGaussianImag (Z t) x) →
    (∀ i j, HasDerivAt (fun s => Z s i j) (grazingGaussianRate A B C (Z t) i j) t) →
    (∀ i ≤ k, ∀ s a, (q s i a).totalDegree ≤ n+i*(k+2)) →
    (∀ i ≤ k, ∀ a h, ‖coeff h (q t i a)‖ ≤ R) →
    let D := pilotGrazingCoefficients (k := k) F G
    let d := pilotGrazingConstant G B
    (∀ i ≤ k, ∀ a h, HasDerivAt (fun s => coeff h (q s i a)) (coeff h ((-Complex.I) •
      (pilotGrazingH₂ A B C (Z t) (q t i a) +
        pilotGrazingQuadratic (grazingGaussianRate A B C (Z t)) (q t i a) +
        (∑ b, d a b • q t i b) +
          pilotGrazingForcing (Z t) pilotGrazingPairX pilotGrazingPairP D (q t) i a))) t) →
    ∃ g : ℕ → τ → 𝓢(Space3, ℂ),
      (∀ i ≤ k, ∀ b, (∀ x : Space3, g i b x = pilotGrazingEval (Z t) (q t i b) (fun j => x j)) ∧
        ∀ j, schwartzSeminormFamily ℝ Space3 ℂ j (g i b) ≤ S j) ∧
      ∀ a (z : Space3),
        let X := l • (z-y t)
        let phase := ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • p t) (z-y t)
        let op := phase * ∑ i ∈ Finset.range (k+1), ((l⁻¹:ℝ):ℂ)^i *
          pilotGrazingEnvelopeAction l F G (g i) a X
        let f := fun s => pilotGrazingSeries l (y s) (p s) (Z s) (q s) k a z
        DifferentiableAt ℝ f t ∧
          (1+‖X‖)^j * ‖Complex.I * deriv f t - op‖ ≤
            (l * Real.sqrt l) * (K * (l⁻¹)^(k+1)) := by
  let R' := max R (∑ h ∈ Finset.range (k+3), T h)
  have hRR' : R ≤ R' := le_max_left _ _
  obtain ⟨S, hS, hSchwartz⟩ := pilotGrazingSchwartz (n+k*(k+2)) hR
  obtain ⟨Ks, hKs, symbolBound⟩ := pilotGrazingMatrixSymbol τ S hS k j hc m T hT
  obtain ⟨Kt, hKt, tailBound⟩ :=
    pilotGrazingTail_bound (Fin 3) τ (PilotGrazingPair k) n (k+2) k j 0 (hR.trans hRR')
  refine ⟨(↑(k+1) : ℝ)*Ks + Kt,
    hKt.trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hKs)), S, hS, ?_⟩
  intro l t hl y p v w hy hp F G hF hG A B C hJets Z q hs hZBound hImag hZ hDegree hCoeff D d hd
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  have hInv₀ : 0 ≤ l⁻¹ := inv_nonneg.mpr hl₀
  have hInv₁ : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  let u (i : ℕ) (b : τ) := pilotGrazingEval (Z t) (q t i b)
  have hFamilies (i : ℕ) (b : τ) : ∃ g : 𝓢(Space3, ℂ), i ≤ k →
      (∀ x : Space3, g x = u i b (fun j => x j)) ∧
        ∀ j, schwartzSeminormFamily ℝ Space3 ℂ j g ≤ S j := by
    by_cases hi : i ≤ k
    · have hDeg := (hDegree i hi t b).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right (k+2) hi) n)
      obtain ⟨g, hg⟩ := hSchwartz (Z t) (q t i b) hs hZBound hImag hDeg (hCoeff i hi b)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose g hg using hFamilies
  refine ⟨g, fun i hi b => hg i b hi, ?_⟩
  intro a z X phase op f
  let x := fun i => X i
  let ε := ((l⁻¹:ℝ):ℂ)
  let L (i : ℕ) := pilotGrazingLeading l (p t) v w X A B C d (u i) a
  let H (h i : ℕ) := ∑ w : PilotGrazingPair k, ∑ b,
    D h w a b * ((pilotGrazingPairX h w).map (fun m => (x m:ℂ))).prod *
      (pilotGrazingPairP h w).foldr pilotGrazingMomentum (u i b) x
  let approx (i : ℕ) := L i + ∑ h ∈ Finset.range k, ε^(h+1) * H h i
  let act (i : ℕ) := pilotGrazingEnvelopeAction l F G (g i) a X
  let tail := pilotGrazingTail (Z t) pilotGrazingPairX pilotGrazingPairP D (q t) k l⁻¹ a
  let tailEval := pilotGrazingEval (Z t) tail x
  let E := ∑ i ∈ Finset.range (k+1), ε^i * (approx i - act i)
  have hTime := pilotGrazingSeries_time (l := l) (r := k+2) hy hp hs hDegree hZ hd a z
  change HasDerivAt f (-Complex.I * (phase * ((∑ i ∈ Finset.range (k+1), ε^i * L i) +
    (∑ h ∈ Finset.range k, ∑ i ∈ Finset.range (k+1), ε^(h+1+i) * H h i)) -
      ε^(k+1) * (phase * tailEval))) t at hTime
  rw [grazingSeries_order ε k L H] at hTime
  change HasDerivAt f (-Complex.I * (phase * (∑ i ∈ Finset.range (k+1), ε^i * approx i) -
    ε^(k+1) * (phase * tailEval))) t at hTime
  have hResidual : Complex.I * deriv f t - op = phase * (E - ε^(k+1) * tailEval) := by
    have hSum : (∑ i ∈ Finset.range (k+1), ε^i * approx i) -
        (∑ i ∈ Finset.range (k+1), ε^i * act i) = E := by
      simp only [E, mul_sub, Finset.sum_sub_distrib]
    rw [hTime.deriv, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, ← hSum]
    change phase * (∑ i ∈ Finset.range (k+1), ε^i * approx i) - ε^(k+1) * (phase * tailEval) -
      phase * (∑ i ∈ Finset.range (k+1), ε^i * act i) = _
    ring
  have hEach (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
      (1+‖X‖)^j * ‖approx i - act i‖ ≤ Ks * (l⁻¹)^(k+1) := by
    have hik := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h := symbolBound hl (g i) (u i) (fun b => (hg i b hik).1) (fun b => (hg i b hik).2)
      F G hF hG (p t) v w A B C hJets a X
    change (1+‖X‖)^j * ‖act i - approx i‖ ≤ _ at h
    simpa only [norm_sub_rev] using h
  have hε (i : ℕ) : ‖ε^i‖ = (l⁻¹)^i := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hInv₀]
  have hE : (1+‖X‖)^j * ‖E‖ ≤ (↑(k+1) : ℝ)*Ks * (l⁻¹)^(k+1) := by
    calc
      _ ≤ (1+‖X‖)^j * ∑ i ∈ Finset.range (k+1), ‖approx i - act i‖ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [norm_mul, hε]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hInv₀ hInv₁)
      _ = ∑ i ∈ Finset.range (k+1), (1+‖X‖)^j * ‖approx i - act i‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ Finset.range (k+1), Ks * (l⁻¹)^(k+1) := Finset.sum_le_sum hEach
      _ = _ := by simp [mul_assoc]
  have hDBound := pilotGrazingCoefficients_bounds hc hT F G hF hG
  have hTail := (tailBound (Z t) pilotGrazingPairX pilotGrazingPairP D (q t) hs
    (fun i j => (hZBound i j).trans hRR') hImag (fun i _ h => (hDBound i h).1)
    (fun i _ h a b => ((hDBound i h).2 a b).trans (le_max_right _ _))
    (fun i hi b => ⟨hDegree i hi t b, fun h => (hCoeff i hi b h).trans hRR'⟩)
    l⁻¹ ⟨hInv₀, hInv₁⟩ a).2.2 [] (by simp) X
  change (1+‖X‖)^j * ‖tailEval‖ ≤ Kt at hTail
  have hTail' : (1+‖X‖)^j * ‖ε^(k+1) * tailEval‖ ≤ Kt * (l⁻¹)^(k+1) := by
    rw [norm_mul, hε, mul_left_comm, mul_comm Kt]
    exact mul_le_mul_of_nonneg_left hTail (pow_nonneg hInv₀ _)
  have hEnvelope : (1+‖X‖)^j * ‖E - ε^(k+1) * tailEval‖ ≤
      ((↑(k+1) : ℝ)*Ks + Kt) * (l⁻¹)^(k+1) := by
    calc
      _ ≤ (1+‖X‖)^j * (‖E‖ + ‖ε^(k+1) * tailEval‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ _ := by
        rw [mul_add, add_mul]
        exact add_le_add hE hTail'
  have hPhase : ‖phase‖ = l * Real.sqrt l := by
    dsimp only [phase]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), phase_norm, mul_one]
  refine ⟨hTime.differentiableAt, ?_⟩
  rw [hResidual, norm_mul, hPhase, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hEnvelope (by positivity)

end QG.Scalar.Measurements.Stations
