import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickAttainedPowers
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickNormalizedGate
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickPositionExterior
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickExteriorReconstruction

noncomputable section

open Filter MeasureTheory QG.Boson QG.ScalarModel
open scoped ContDiff
open QG.Scalar.Evaporation.TerminalContractedShell QG.Scalar.Evaporation.TerminalActualShearSymbol

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 1000000

/-- The original component of the physical two-position potential before the
two installed compact masks. -/
def whiteWickCauchyPair_actualGatePosition (c : Constants) (cut : ShearCut)
    (a : Spins 3) (i₁ i₂ j : Component) (u L K ℓ : ℝ) (g : Space3 → ℂ) : Plane → ℂ :=
  whiteWickPlanePosition (whiteWickSumInput (-ℓ)
    (whiteWickCauchyPair_actualGateSymbol c cut a i₁ i₂ j u L K ℓ) g)

/-- Both full position-derivative envelopes hold at the attained length and
moving lower cutoff. For each prescribed power `N`, the exterior order `n`
is fixed before the attained parameters, and the spectator order is four. -/
theorem whiteWickCauchyPair_attained_exterior (c : Constants) (cut : ShearCut)
    (a : Spins 3) (i₁ i₂ j : Component) (u : ℝ) (hu : 0 ≤ u)
    {c₀ c₁ ν R ρ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hν : 0 < ν) (hR : 0 ≤ R) (hρ : 0 < ρ)
    (N : ℕ) :
    ∃ n : ℕ, 3 < n ∧ ∃ A : ℕ → ℝ, (∀ k, 0 ≤ A k) ∧
      ∀ᶠ K : ℝ in atTop, 1 ≤ K ∧ ∀ {ℓ L : ℝ},
        c₀*K^(3/2 : ℝ) ≤ ℓ → ℓ ≤ c₁*K^(3/2 : ℝ) → ν*K^(-1/4 : ℝ) ≤ L → L ≤ 1 →
        ∀ {g : Space3 → ℂ}, MemLp g 2 volume → (∀ᵐ z ∂volume, R < ‖z‖ → g z = 0) →
          let U := whiteWickCauchyPair_actualGatePosition c cut a i₁ i₂ j u L K ℓ g
          let B := K^(-(N : ℝ)) * (eLpNorm g 2 volume).toReal
          1 ≤ ℓ ∧ ContDiff ℝ ∞ U ∧
          (∀ k (x : Plane), ℓ*(R+ρ) ≤ ‖x.1‖ → ‖iteratedFDeriv ℝ k U x‖ ≤
            A k * (B * (‖x.1‖/ℓ)^(-(n : ℝ)) * (max 1 (‖x.2‖/ℓ))^(-(4 : ℝ)))) ∧
          (∀ k (x : Plane), ℓ*(R+ρ) ≤ ‖x.2‖ → ‖iteratedFDeriv ℝ k U x‖ ≤
            A k * (B * (‖x.2‖/ℓ)^(-(n : ℝ)) * (max 1 (‖x.1‖/ℓ))^(-(4 : ℝ)))) := by
  let n := 2*(17+N)
  obtain ⟨D, hD, E, hE, hArithmetic⟩ := whiteWickAttained_powers hc₀ hc₁ hν
  obtain ⟨J, hJ, hGate⟩ := whiteWickCauchyPair_normalizedGate_fderiv_le c cut a i₁ i₂ j u hu
  choose C hC hTail using fun k => whiteWickPlanePosition_sumInput_exterior_fderiv hR hρ k n 4 hJ
  let W := ((volume : Measure Space3).real (Metric.closedBall 0 R))^(1/2 : ℝ)
  let A := fun k => C k * E * D^n * W
  refine ⟨n, by dsimp [n]; omega, A, fun k => by dsimp [A]; have := hC k; positivity, ?_⟩
  filter_upwards [hArithmetic] with K hK
  refine ⟨hK.1, ?_⟩
  intro ℓ L hℓLo hℓHi hLLo hLHi g hg hgR U B
  have hK₀ : 0 < K := zero_lt_one.trans_le hK.1
  let s := ℓ/K
  let S := 2/((L/2)/s)
  let Q := S * Real.sqrt (Real.log (2+S))
  let P := max (2*Q) (2*s * ((L/2)^2)⁻¹)
  let V := (ℓ / (2*Real.pi))^(3/2 : ℝ) *
    ((Q^5 * Q^5) * ((S^(1/2 : ℝ) * Real.log (2+S)) * (L/2)^(-9/2 : ℝ)))
  obtain ⟨hℓ₁, hL, hQ, hP, hPℓ, hRatio, hV, hVHi⟩ := hK.2 hℓLo hℓHi hLLo hLHi
  have hℓ : 0 < ℓ := zero_lt_one.trans_le hℓ₁
  let M := whiteWickCauchyPair_actualGateSymbol c cut a i₁ i₂ j u L K ℓ
  obtain ⟨hM, hSupp, hJets⟩ := hGate hℓ hK₀ hL hLHi hQ
  obtain ⟨hgI, hgL1⟩ := whiteWickCompactLift_l1 R hg hgR
  have hMc : HasCompactSupport M := (isCompact_closedBall (0 : Plane) 2).of_isClosed_subset
    (isClosed_tsupport _) hSupp
  have hUc : ContDiff ℝ ∞ U := whiteWickPlanePosition_contDiff
    (whiteWickSumInput_continuous hM.continuous (-ℓ) hgI)
    (whiteWickSumInput_hasCompactSupport hMc (-ℓ) g)
  have hRate : K^17 * (K^(-1/2 : ℝ))^n = K^(-(N : ℝ)) := by
    rw [← Real.rpow_natCast K 17, ← Real.rpow_mul_natCast hK₀.le, ← Real.rpow_add hK₀]
    congr 1
    dsimp [n]
    push_cast
    ring
  have hBudget (k : ℕ) : C k * (V*(P/ℓ)^n*(∫ z, ‖g z‖)) ≤ A k * B := by
    calc
      _ ≤ C k * ((E*K^17)*(D*K^(-1/2 : ℝ))^n*(W*(eLpNorm g 2 volume).toReal)) := by
        have hRatio₀ : 0 ≤ P/ℓ := div_nonneg (zero_le_one.trans hP) hℓ.le
        have hInt : 0 ≤ ∫ z, ‖g z‖ := integral_nonneg fun _ => norm_nonneg _
        have hk := hC k
        gcongr
      _ = A k * B := by dsimp [A, B]; rw [← hRate, mul_pow]; ring
  refine ⟨hℓ₁, hUc, ?_, ?_⟩
  · intro k x hx
    have ht := (hTail k hℓ hP hPℓ hV M hM hSupp hJets hgI hgR).1 x hx
    refine ht.trans ?_
    change C k * (V*(P/ℓ)^n*(∫ z, ‖g z‖)) * (‖x.1‖/ℓ)^(-(n : ℝ)) *
      (max 1 (‖x.2‖/ℓ))^(-(4 : ℝ)) ≤ _
    have hr : 0 ≤ (‖x.1‖/ℓ)^(-(n : ℝ)) := by positivity
    have hs' : 0 ≤ (max 1 (‖x.2‖/ℓ))^(-(4 : ℝ)) := by positivity
    simpa only [mul_assoc, Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hBudget k) hr) hs'
  · intro k x hx
    have ht := (hTail k hℓ hP hPℓ hV M hM hSupp hJets hgI hgR).2 x hx
    refine ht.trans ?_
    change C k * (V*(P/ℓ)^n*(∫ z, ‖g z‖)) * (‖x.2‖/ℓ)^(-(n : ℝ)) *
      (max 1 (‖x.1‖/ℓ))^(-(4 : ℝ)) ≤ _
    have hr : 0 ≤ (‖x.2‖/ℓ)^(-(n : ℝ)) := by positivity
    have hs' : 0 ≤ (max 1 (‖x.1‖/ℓ))^(-(4 : ℝ)) := by positivity
    simpa only [mul_assoc, Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hBudget k) hr) hs'

/-- Rapid squared weighted Hilbert error after applying the two original
compact masks to the differentiated physical component. -/
theorem whiteWickCauchyOmitted_attained_weighted (c : Constants) (cut : ShearCut)
    (a : Spins 3) (i₁ i₂ j : Component) (u : ℝ) (hu : 0 ≤ u)
    {c₀ c₁ ν R ρ R' : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hν : 0 < ν)
    (hR : 0 ≤ R) (hρ : 0 < ρ) (hR' : R+ρ < R') (d e N : ℕ) :
    ∃ C ≥ 0, ∀ᶠ K : ℝ in atTop, ∀ {ℓ L : ℝ}
        (hℓ : 0 < ℓ), c₀*K^(3/2 : ℝ) ≤ ℓ → ℓ ≤ c₁*K^(3/2 : ℝ) →
        ν*K^(-1/4 : ℝ) ≤ L → L ≤ 1 →
        ∀ {g : Space3 → ℂ}, MemLp g 2 volume → (∀ᵐ z ∂volume, R < ‖z‖ → g z = 0) →
        ∀ (w₁ w₂ : Space3 → ℝ), Measurable w₁ → Measurable w₂ →
        (∀ x, 0 ≤ w₁ x) → (∀ x, 0 ≤ w₂ x) →
        (∀ x, ‖x‖ ≤ 1 → w₁ x ≤ ‖x‖ ^ (-(5/2) : ℝ)) →
        (∀ x, ‖x‖ ≤ 1 → w₂ x ≤ ‖x‖ ^ (-(5/2) : ℝ)) →
        (∀ x, 1 < ‖x‖ → w₁ x ≤ (‖x‖^d)^2) → (∀ x, 1 < ‖x‖ → w₂ x ≤ (‖x‖^e)^2) →
        let U := whiteWickCauchyPair_actualGatePosition c cut a i₁ i₂ j u L K ℓ g
        let f := whiteWickOmittedPair
          (oneDateCauchyMask (mul_pos hℓ (show 0 < R+ρ by linarith)) (mul_lt_mul_of_pos_left hR' hℓ)) U
        let G := fun q : Plane => w₁ q.1 * w₂ q.2 * ‖whiteWickPlaneMomentum f q‖^2
        Integrable G whiteWickPlaneVolume ∧
          (∫ q, G q ∂whiteWickPlaneVolume) ≤ C * (K^(-(N : ℝ)) * (eLpNorm g 2 volume).toReal)^2 := by
  have hGap : 0 < R+ρ := by linarith
  obtain ⟨n, hn, A, hA, hExt⟩ := whiteWickCauchyPair_attained_exterior c cut a i₁ i₂ j u hu
    hc₀ hc₁ hν hR hρ (N+9)
  obtain ⟨B₀, hB₀, hRec⟩ := whiteWickCauchyOmitted_weighted_of_exterior_jets
    hGap hR' hn (by norm_num : 3 < (4:ℕ)) d e A hA
  refine ⟨B₀*(c₁^6)^2, by positivity, ?_⟩
  filter_upwards [hExt] with K hK
  intro ℓ L hℓ hℓLo hℓHi hLLo hLHi g hg hgR w₁ w₂ hw₁ hw₂ h₁ h₂ hlo₁ hlo₂ hhi₁ hhi₂ U f G
  obtain ⟨hℓ₁, hU, hLeft, hRight⟩ := hK.2 hℓLo hℓHi hLLo hLHi hg hgR
  have hK₀ : 0 < K := zero_lt_one.trans_le hK.1
  let B := K^(-((N+9 : ℕ) : ℝ)) * (eLpNorm g 2 volume).toReal
  have hB : 0 ≤ B := by positivity
  obtain ⟨hInt, hEst⟩ := hRec hℓ U hU hB
    (fun k _ => hLeft k) (fun k _ => hRight k) w₁ w₂ hw₁ hw₂ h₁ h₂ hlo₁ hlo₂ hhi₁ hhi₂
  refine ⟨hInt, hEst.trans ?_⟩
  have hMax : max 1 ℓ⁻¹ = 1 := max_eq_left (inv_le_one_of_one_le₀ hℓ₁)
  rw [hMax, one_pow, mul_one]
  have hSix : ℓ^6 ≤ c₁^6 * K^(9 : ℝ) := by
    refine (pow_le_pow_left₀ hℓ.le hℓHi 6).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast hK₀.le]
    norm_num
  have hProd : ℓ^6*B ≤ c₁^6*(K^(-(N : ℝ))*(eLpNorm g 2 volume).toReal) := by
    refine (mul_le_mul_of_nonneg_right hSix hB).trans_eq ?_
    dsimp [B]
    have hExp : (9:ℝ) - ((N+9 : ℕ) : ℝ) = -(N : ℝ) := by push_cast; ring
    rw [mul_assoc, ← mul_assoc (K^(9 : ℝ)), ← Real.rpow_add hK₀, ← sub_eq_add_neg, hExp]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hProd 2) hB₀).trans_eq ?_
  rw [mul_pow, mul_assoc]

end QG.Scalar.Laboratory
