import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchSite
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchWeight
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesPropagation
import QG.Scalar.Measurements.Survey.Estimation.PilotRiskRates

/-! The fixed physical launch supplies the initial data for the full component hierarchy. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Scalar.Geometry QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Canonical
open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Matrix SchwartzMap

open private faceFlatComplexFourier_eq_grazing
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFourier

set_option autoImplicit false
set_option maxHeartbeats 2500000

private def launchPath_coefficients (u : ℕ → Axis × Axis → MvPolynomial (Fin 3) ℂ) :
    ℕ → Component → MvPolynomial (Fin 3) ℂ :=
  fun e d => match d with
    | Sum.inl d => u e d
    | Sum.inr _ => 0

private theorem launchPath_margin {N : ℕ} (hN : 0 < (N:ℝ)) {l α K H : ℝ}
    (hScale : (N:ℝ)^(1/8:ℝ) ≤ l*(N:ℝ)⁻¹) (hα : 0 < α) (hK : 0 ≤ K)
    (q : ℕ) (hH : K/α^(8*q) ≤ H) :
    (K/(α*(l*(N:ℝ)⁻¹))^(8*q))^2 ≤ (H*((N:ℝ)⁻¹)^q)^2 := by
  have hPos : 0 < l*(N:ℝ)⁻¹ := (Real.rpow_pos_of_pos hN _).trans_le hScale
  have hPow : (N:ℝ)^q ≤ (l*(N:ℝ)⁻¹)^(8*q) := by
    calc
      _ = ((N:ℝ)^(1/8:ℝ))^(8*q) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast ((N:ℝ)^(1/8:ℝ)), ← Real.rpow_mul hN.le]
        congr 1
        push_cast
        ring
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hN.le _) hScale _
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  rw [mul_pow, div_mul_eq_div_div, inv_pow, ← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right hH (pow_nonneg hPos.le _)).trans
    (div_le_div_of_nonneg_left ((div_nonneg hK (pow_nonneg hα.le _)).trans hH) (pow_pos hN _) hPow)

/-- One normalized compact launch also gives uniform inverse-frame rates. -/
theorem pilotGrazingLaunchPath_rates (C : Constants) (D : PilotSettings.Design) {b : ℝ} (hb : 0 < b)
    (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i) (A₀ : ℝ) (hA₀ : 1 ≤ A₀) :
    ∃ χ : ContDiffBump (0 : Space3), ∃ a : Space3 → ℂ,
    ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ (∀ x ∈ tsupport a, χ.rOut < ‖x‖) ∧
    (∀ x, ‖x‖ ∈ Set.Icc (3*b/4) (5*b/4) → a x = 1) ∧
    ∃ A > (0:ℝ), ∃ K ≥ (1:ℝ), ∃ S ≥ (1:ℝ), ∃ n : ℕ → ℕ, ∃ R : ℕ → ℕ → ℝ, (∀ r j, 1 ≤ R r j) ∧
    ∃ M ≥ (1:ℝ),
    ∀ {c R₁ b₀ : ℝ}, 0 < c → 1 ≤ R₁ → 0 < b₀ →
    ∀ (order : ℕ → ℕ) (T : ℕ → ℝ), (∀ e, 0 ≤ T e) →
    ∀ {V α : ℝ}, 0 ≤ V → 0 < α →
    ∃ H : ℕ → ℕ → ℕ → ℝ, (∀ r j q, 1 ≤ H r j q) ∧
    ∃ S₁ : ℕ → ℕ → ℕ → ℕ × ℕ → ℝ, (∀ r j q e, 0 ≤ S₁ r j q e) ∧
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val → ∀ y p : Space3,
    b - ‖y‖ = D.depth/N → ‖p‖ = 1 → 1 - (⟪y,p⟫_ℝ / ‖y‖)^2 = D.grazingSine^2/N →
    let l := Real.sqrt (κ i * ScalarModel.Stations.frequency N i)
    let w := (N:ℝ)⁻¹
    1 ≤ l ∧ (N:ℝ)^(1/8:ℝ) ≤ l*w ∧
    let f := pilotGrazingLaunchTensor χ a (A:ℂ) l y p
    let m := Real.sqrt (∑ i, ∑ j, ∫ z, ‖f i j z‖^2)
    w/K ≤ m ∧ m ≤ K*w ∧
    ∃ (U W : TT) (g : Axis × Axis → 𝓢(Space3, ℂ)) (z : Amp),
      (∀ i j x, g (i,j) x = ((m⁻¹:ℝ):ℂ) * f i j x ∧
        (U.val i j x : ℂ) + Complex.I * (W.val i j x : ℂ) = g (i,j) x) ∧
      (∀ i j x, x ∉ tsupport a → U.val i j x = 0 ∧ W.val i j x = 0) ∧
      z = fourierSlice (U,0) + Complex.I • fourierSlice (W,0) ∧
      (∀ k, z k sc = 0 ∧ ∀ i j, z k (tt i j) = faceFlatComplexFourier (g (i,j)) k) ∧
      SmoothEnergy z ∧ Amplitude z ∧ normAmp z = 1 ∧
      AmpCore C z ∧ normAmp (toAmp C z) ≤ S*l⁻¹ ∧
      Amplitude (toAmp C (toAmp C z)) ∧ normAmp (toAmp C (toAmp C z)) ≤ S*(l⁻¹)^2 ∧
      (∀ a₀ h : ℝ, |a₀| + |h| ≤ A₀*l →
        let f := a₀ • z + h • realMate z
        AmpCore C f ∧ normAmp f ≤ M*pilotDecay N (-(9/8)) ∧ normAmp (toAmp C f) ≤ M ∧
        Amplitude (toAmp C (toAmp C f)) ∧ normAmp (toAmp C (toAmp C f)) ≤ M*pilotDecay N (-(9/8)) ∧
        Amplitude (weightedAmp (toAmp C f) (fun v => 1+b*‖v‖)) ∧
        normAmp (weightedAmp (toAmp C f) (fun v => 1+b*‖v‖)) ≤ M*pilotDecay N (-(9/4))) ∧
      ∀ r : ℕ,
      (∀ d, (∫ v in {v : Space3 | 1/2*l^2 ≤ ‖v-l^2 • p‖}, ‖z v d‖^2) ≤ (R r 0*(l⁻¹)^r)^2) ∧
      ‖pairAmp z (realMate z)‖ ≤ R r 0*(l⁻¹)^r ∧
      ∃ u : ℕ → Component → MvPolynomial (Fin 3) ℂ,
      (∀ e, u e sc = 0) ∧
      (∀ e ≤ 2*r, ∀ d, (u e d).totalDegree ≤ n r+e*(2*r+2) ∧
        ∀ h, ‖AddMonoidAlgebra.coeff (u e d) h‖ ≤ R r 0) ∧
      ∀ j q : ℕ, ∀ (Y P v w' : ℝ → Space3)
        (F : ℝ → Space3 × Space3 → ℂ) (G : ℝ → Component → Component → Space3 × Space3 → ℂ)
        (A B C' Z : ℝ → Matrix (Fin 3) (Fin 3) ℂ),
      (∀ t ∈ Icc (-b₀) b₀, ‖P t‖ ≤ V) →
      (∀ i j, ContinuousOn (fun t => B t i j) (Icc (-b₀) b₀) ∧
        ContinuousOn (fun t => C' t i j) (Icc (-b₀) b₀)) →
      (∀ a d, ContinuousOn (fun t => pilotGrazingConstant (G t) (B t) a d) (Icc (-b₀) b₀)) →
      (∀ e < 2*r, ∀ h : PilotGrazingPair (2*r), ∀ a d,
        ContinuousOn (fun t => pilotGrazingCoefficients (F t) (G t) e h a d) (Icc (-b₀) b₀)) →
      (∀ t ∈ Icc (-b₀) b₀, HasDerivAt Y (v t) t ∧ HasDerivAt P (w' t) t ∧
        PilotGrazingSymbolBounds l c (2*r) 2 order T (F t) ∧
        (∀ a d, PilotGrazingSymbolBounds l c (2*r) 0 order T (G t a d)) ∧
        PilotGrazingHamiltonJets (F t) (P t) (v t) (w' t) (A t) (B t) (C' t) ∧
        (C' t)ᵀ = C' t ∧ (Z t)ᵀ = Z t ∧
        (∀ i j, ‖B t i j‖ ≤ R₁ ∧ ‖C' t i j‖ ≤ R₁ ∧ ‖Z t i j‖ ≤ R₁) ∧
        (∀ i j, HasDerivAt (fun s => Z s i j) (grazingGaussianRate (A t) (B t) (C' t) (Z t) i j) t) ∧
        (∀ x : Space3, (1/2:ℝ)*‖x‖^2 ≤ grazingGaussianImag (Z t) x)) →
      Y 0 = y → P 0 = p → Z 0 = Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ) →
      ∃ Q : ℝ → ℕ → Component → MvPolynomial (Fin 3) ℂ,
        (∀ e ≤ 2*r, Q 0 e = u e ∧ Q 0 e sc = 0 ∧
          (∀ t d, (Q t e d).totalDegree ≤ n r+e*(2*r+2)) ∧
          ∀ t ∈ Icc (-b₀) b₀, ∀ d h, ‖AddMonoidAlgebra.coeff (Q t e d) h‖ ≤ H r j q ∧
            DifferentiableAt ℝ (fun s => AddMonoidAlgebra.coeff (Q s e d) h) t) ∧
      ∃ U' W' : Component → ℝ → Lp ℂ 2 (volume : Measure Space3),
      ∀ t ∈ Ioo (-b₀) b₀, ∃ g' : ℕ → Component → 𝓢(Space3, ℂ),
        (∀ e ≤ 2*r, ∀ d, (∀ x : Space3, g' e d x = pilotGrazingEval (Z t) (Q t e d) (fun i => x i)) ∧
          ∀ a, schwartzSeminormFamily ℝ Space3 ℂ a (g' e d) ≤ S₁ r j q a) ∧
        ∀ d, HasDerivAt (U' d) (W' d t) t ∧
        (∃ D' : Lp ℂ 2 (volume : Measure Space3),
          (⇑D' =ᵐ[volume] fun x =>
            ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • P t) (x-Y t) *
              ∑ e ∈ Finset.range (2*r+1), ((l⁻¹:ℝ):ℂ)^e *
                pilotGrazingEnvelopeAction l (F t) (G t) (g' e) d (l • (x-Y t))) ∧
          ‖Complex.I • W' d t - D'‖ ≤ H r j q * (l⁻¹)^(2*r+1)) ∧
        ∃ f : 𝓢(Space3, ℂ), (⇑(U' d t) =ᵐ[volume] f) ∧
          (∀ x, f x = pilotGrazingSeries l (Y t) (P t) (Z t) (Q t) (2*r) d x) ∧
          (∀ x, faceFlatComplexFourier f x =
            (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-x) (Y t) *
              ∑ e ∈ Finset.range (2*r+1), ((l⁻¹:ℝ):ℂ)^e * faceFlatComplexFourier (g' e d) (l⁻¹ • (x-l^2 • P t))) ∧
          (t = 0 → (∫ v, ((1+‖v‖/l^2)^j * ‖z v d - faceFlatComplexFourier f v‖)^2) ≤ (H r j q*(l⁻¹)^r)^2) ∧
          (∫ x in {x : Space3 | α*w ≤ ‖x-Y t‖}, ((1+l * ‖x-Y t‖)^j * ‖f x‖)^2) ≤ (H r j q*((N:ℝ)⁻¹)^q)^2 ∧
          (∫ v in {v : Space3 | α*w*l^2 ≤ ‖v-l^2 • P t‖}, ((1+‖v‖/l^2)^j * ‖faceFlatComplexFourier f v‖)^2) ≤
            (H r j q*((N:ℝ)⁻¹)^q)^2 := by
  obtain ⟨χ, a, ha, hc, hs, hOne, A, hA, K, hK, S, hS, n, R, hR, hSite⟩ :=
    pilotGrazingLaunchSite C D hb κ hκ
  obtain ⟨M₀, hM₀, hWeight⟩ := pilotGrazingLaunchWeight C hb hS hA₀ (hR 0 1)
  let Bκ := ∑ i, κ i
  have hκB (i : Fin 6) : κ i ≤ Bκ :=
    Finset.single_le_sum (fun j _ => zero_le_one.trans (hκ j)) (Finset.mem_univ i)
  have hBκ : 1 ≤ Bκ := (hκ 0).trans (hκB 0)
  let M := M₀*Bκ
  have hM : M₀ ≤ M := le_mul_of_one_le_right (zero_le_one.trans hM₀) hBκ
  refine ⟨χ, a, ha, hc, hs, hOne, A, hA, K, hK, S, hS, n, R, hR, M, hM₀.trans hM, ?_⟩
  intro c R₁ b₀ hc' hR₁ hb₀ order T hT V α hV hα
  let cap (r : ℕ) := max R₁ (R r 0)
  have hCap₁ (r : ℕ) : R₁ ≤ cap r := le_max_left _ _
  have hCap₂ (r : ℕ) : R r 0 ≤ cap r := le_max_right _ _
  choose Kp hKp S₁ hS₁ hProp using fun r j q : ℕ =>
    pilotGrazingSeries_propagation Component (n r) (2*r) j (8*q)
      hc' (hR₁.trans (hCap₁ r)) hb₀ order hV T hT
  let H (r j q : ℕ) := max (R r j) (max (Kp r j q) (Kp r j q/α^(8*q)))
  have hHR (r j q : ℕ) : R r j ≤ H r j q := le_max_left _ _
  have hHK (r j q : ℕ) : Kp r j q ≤ H r j q :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hHα (r j q : ℕ) : Kp r j q/α^(8*q) ≤ H r j q :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨H, fun r j q => (hR r j).trans (hHR r j q), S₁, hS₁, ?_⟩
  filter_upwards [hSite, eventually_gt_atTop (0 : ℕ)] with N hSiteN hN
  intro i hi y p hy hp hAngle l w
  obtain ⟨hl, hScale, hLow, hHigh, U, W, g, z, hg, hSupport, hzEq, hz, hSmooth, hAmp, hNorm,
    hCore, hInfra₁, hAmp₂, hInfra₂, hSiteAll⟩ := hSiteN i hi y p hy hp hAngle
  refine ⟨hl, hScale, hLow, hHigh, U, W, g, z, hg, hSupport, hzEq, hz, hSmooth, hAmp, hNorm,
    hCore, hInfra₁, hAmp₂, hInfra₂, ?_, ?_⟩
  · have hMoment (d : Component) : (∫ v, ((1+‖v‖/l^2)*‖z v d‖)^2) ≤ (R 0 1)^2 := by
      rcases d with ⟨i',j'⟩ | ⟨⟩
      · obtain ⟨_, _, _, _, hApprox⟩ := hSiteAll 0
        obtain ⟨_, _, _, hGraph⟩ := hApprox (i',j')
        change (∫ v, ((1+‖v‖/l^2)*‖z v (tt i' j')‖)^2) ≤ _
        simpa only [fun v => (hz v).2 i' j', pow_one] using (hGraph 1).1
      · have hz₀ (v : Space3) : z v (Sum.inr ()) = 0 := (hz v).1
        simp only [hz₀, norm_zero, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero]
        exact sq_nonneg _
    have hFreq : ScalarModel.Stations.frequency N i = pilotDecay N (-(9/4)) := by
      rw [ScalarModel.Stations.frequency, ite_eq_right (not_lt.mpr hi), pilotDecay, neg_neg]
    have hSq : l^2 = κ i * pilotDecay N (-(9/4)) := by
      change (Real.sqrt (κ i * ScalarModel.Stations.frequency N i))^2 = _
      rw [hFreq, Real.sq_sqrt (mul_nonneg (zero_le_one.trans (hκ i)) (pilotDecay_pos hN _).le)]
    have hLsq : l^2 ≤ Bκ*pilotDecay N (-(9/4)) :=
      hSq.le.trans (mul_le_mul_of_nonneg_right (hκB i) (pilotDecay_pos hN _).le)
    have hL : l ≤ Bκ*pilotDecay N (-(9/8)) := by
      apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0)
        (mul_nonneg (zero_le_one.trans hBκ) (pilotDecay_pos hN _).le)
      rw [mul_pow, pilotDecay_pow]
      have hExp : (-(9/8) : ℝ) * (2:ℕ) = -(9/4) := by norm_num
      rw [hExp]
      exact hLsq.trans (mul_le_mul_of_nonneg_right
        (by rw [pow_two]; exact le_mul_of_one_le_right (zero_le_one.trans hBκ) hBκ)
        (pilotDecay_pos hN _).le)
    intro a₀ h hSize
    obtain ⟨hCore', hSize', hInverse, hTwice, hInverse₂, hWeighted, hWeightedSize⟩ :=
      hWeight hl hCore hAmp hNorm hInfra₁ hAmp₂ hInfra₂ hMoment a₀ h hSize
    have hLInv : l⁻¹ ≤ Bκ*pilotDecay N (-(9/8)) := ((inv_le_one_of_one_le₀ hl).trans hl).trans hL
    exact ⟨hCore', hSize'.trans ((mul_le_mul_of_nonneg_left hL (zero_le_one.trans hM₀)).trans_eq
      (mul_assoc _ _ _).symm), hInverse.trans hM, hTwice,
      hInverse₂.trans ((mul_le_mul_of_nonneg_left hLInv (zero_le_one.trans hM₀)).trans_eq
        (mul_assoc _ _ _).symm), hWeighted,
      hWeightedSize.trans ((mul_le_mul_of_nonneg_left hLsq (zero_le_one.trans hM₀)).trans_eq
        (mul_assoc _ _ _).symm)⟩
  intro r
  obtain ⟨hTail, hMate, u, hu, hApprox⟩ := hSiteAll r
  let u₀ := launchPath_coefficients u
  have hScalar (e : ℕ) : u₀ e sc = 0 := rfl
  have hInit (e : ℕ) (he : e ≤ 2*r) (d : Component) :
      (u₀ e d).totalDegree ≤ n r+e*(2*r+2) ∧
        ∀ h, ‖AddMonoidAlgebra.coeff (u₀ e d) h‖ ≤ R r 0 := by
    rcases d with ⟨i,j⟩ | ⟨⟩
    · exact hu e he (i,j)
    · change (0 : MvPolynomial (Fin 3) ℂ).totalDegree ≤ n r+e*(2*r+2) ∧
        ∀ h, ‖AddMonoidAlgebra.coeff (0 : MvPolynomial (Fin 3) ℂ) h‖ ≤ R r 0
      simp [zero_le_one.trans (hR r 0)]
  refine ⟨hTail, hMate, u₀, hScalar, hInit, ?_⟩
  intro j q Y P v w' F G A B C' Z hpV hBC hConstant hCoeff hData hY₀ hP₀ hZ₀
  obtain ⟨Q, hPoly, U', W', hPath⟩ := hProp r j q hl Y P v w' F G A B C' Z u₀ hpV
    hBC hConstant hCoeff (fun t ht => by
      obtain ⟨hY, hP, hF, hG, hJets, hCS, hZS, hSize, hDZ, hImag⟩ := hData t ht
      refine ⟨hY, hP, hF, hG, hJets, hCS, hZS, fun i j => ?_, hDZ, hImag⟩
      exact ⟨(hSize i j).1.trans (hCap₁ r), (hSize i j).2.1.trans (hCap₁ r),
        (hSize i j).2.2.trans (hCap₁ r)⟩)
    (fun e he d => ⟨(hInit e he d).1, fun h => ((hInit e he d).2 h).trans (hCap₂ r)⟩)
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hN₀ : 0 < (N:ℝ) := by exact_mod_cast hN
  have hw₀ : 0 < w := inv_pos.mpr hN₀
  have hInv : 0 ≤ l⁻¹ := inv_nonneg.mpr hl₀.le
  have hSq (a b s : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hs : 0 ≤ s) :
      (a*s)^2 ≤ (b*s)^2 :=
    pow_le_pow_left₀ (mul_nonneg ha hs) (mul_le_mul_of_nonneg_right hab hs) 2
  let L := α*(l*w)
  have hL : 0 < L := mul_pos hα (mul_pos hl₀ hw₀)
  have hExterior : (Kp r j q/L^(8*q))^2 ≤ (H r j q*w^q)^2 :=
    launchPath_margin hN₀ hScale hα (zero_le_one.trans (hKp r j q)) q (hHα r j q)
  refine ⟨Q, ?_, U', W', ?_⟩
  · intro e he
    obtain ⟨hZero, hDegree, hTime⟩ := hPoly e he
    refine ⟨hZero, by rw [hZero, hScalar], hDegree, fun t ht d h => ?_⟩
    exact ⟨((hTime t ht d h).1).trans (hHK r j q), (hTime t ht d h).2⟩
  · intro t ht
    obtain ⟨g', hg', hTime⟩ := hPath t ht
    refine ⟨g', hg', fun d => ?_⟩
    obtain ⟨hDeriv, ⟨D', hAction, hResidual⟩, f, hfLp, hf, hFourier, hOut⟩ := hTime d
    refine ⟨hDeriv, ⟨D', hAction, hResidual.trans
      (mul_le_mul_of_nonneg_right (hHK r j q) (pow_nonneg hInv _))⟩, f, hfLp, hf, hFourier, ?_, ?_, ?_⟩
    · intro ht₀
      subst t
      have hf₀ (x : Space3) : f x =
          pilotGrazingSeries l y p (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) u₀ (2*r) d x := by
        rw [hf, hY₀, hP₀, hZ₀, pilotGrazingSeries, pilotGrazingSeries]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [(hPoly e (Nat.le_of_lt_succ (Finset.mem_range.mp he))).1]
      rcases d with ⟨i,j'⟩ | val
      · obtain ⟨h, hh, _, hGraph⟩ := hApprox (i,j')
        have hEq : f = h := SchwartzMap.ext fun x => by
          rw [hf₀, hh]
          rfl
        have hSub (x : Space3) : faceFlatComplexFourier (g (i,j') - h) x =
            faceFlatComplexFourier (g (i,j')) x - faceFlatComplexFourier h x := by
          simp only [faceFlatComplexFourier_eq_grazing, map_sub, sub_apply]
        rw [hEq]
        change (∫ v, ((1+‖v‖/l^2)^j * ‖z v (tt i j') - faceFlatComplexFourier h v‖)^2) ≤ _
        simp_rw [fun x => (hz x).2 i j', ← hSub]
        exact (hGraph j).2.trans (hSq _ _ _ (zero_le_one.trans (hR r j)) (hHR r j q) (pow_nonneg hInv _))
      · cases val
        have hZero (e : ℕ) : u₀ e (Sum.inr ()) = 0 := rfl
        have hEq : f = 0 := SchwartzMap.ext fun x => by
          rw [hf₀, pilotGrazingSeries]
          refine Finset.sum_eq_zero fun e _ => ?_
          simp [hZero, pilotGrazingWave, pilotGrazingEval]
        have hz₀ (x : Space3) : z x (Sum.inr ()) = 0 := (hz x).1
        simp only [hEq, hz₀, faceFlatComplexFourier_eq_grazing, map_zero, zero_apply,
          sub_zero, norm_zero, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero]
        exact sq_nonneg _
    · let U := {x : Space3 | α*w ≤ ‖x-Y t‖}
      have hU : MeasurableSet U :=
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet
      have hSep (x : Space3) (hx : x ∈ U) : L ≤ l*‖x-Y t‖ := by
        calc
          _ = l*(α*w) := by dsimp only [L]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hx hl₀.le
      exact ((hOut L hL U hU).1 hSep).trans hExterior
    · let U := {x : Space3 | α*w*l^2 ≤ ‖x-l^2 • P t‖}
      have hU : MeasurableSet U :=
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet
      have hSep (x : Space3) (hx : x ∈ U) : L ≤ l⁻¹*‖x-l^2 • P t‖ := by
        calc
          _ = (α*w)*(l⁻¹*l*l) := by rw [inv_mul_cancel₀ hl₀.ne', one_mul]; dsimp only [L]; ring
          _ = l⁻¹*(α*w*l^2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hx hInv
      exact ((hOut L hL U hU).2 hSep).trans hExterior

/-- Propagation uses one normalized compact launch and all tensor and scalar components. -/
theorem pilotGrazingLaunchPath (C : Constants) (D : PilotSettings.Design) {b : ℝ} (hb : 0 < b)
    (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i) :
    ∃ χ : ContDiffBump (0 : Space3), ∃ a : Space3 → ℂ,
    ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ (∀ x ∈ tsupport a, χ.rOut < ‖x‖) ∧
    (∀ x, ‖x‖ ∈ Set.Icc (3*b/4) (5*b/4) → a x = 1) ∧
    ∃ A > (0:ℝ), ∃ K ≥ (1:ℝ), ∃ S ≥ (1:ℝ), ∃ n : ℕ → ℕ, ∃ R : ℕ → ℕ → ℝ, (∀ r j, 1 ≤ R r j) ∧
    ∀ {c R₁ b₀ : ℝ}, 0 < c → 1 ≤ R₁ → 0 < b₀ →
    ∀ (order : ℕ → ℕ) (T : ℕ → ℝ), (∀ e, 0 ≤ T e) →
    ∀ {V α : ℝ}, 0 ≤ V → 0 < α →
    ∃ H : ℕ → ℕ → ℕ → ℝ, (∀ r j q, 1 ≤ H r j q) ∧
    ∃ S₁ : ℕ → ℕ → ℕ → ℕ × ℕ → ℝ, (∀ r j q e, 0 ≤ S₁ r j q e) ∧
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val → ∀ y p : Space3,
    b - ‖y‖ = D.depth/N → ‖p‖ = 1 → 1 - (⟪y,p⟫_ℝ / ‖y‖)^2 = D.grazingSine^2/N →
    let l := Real.sqrt (κ i * ScalarModel.Stations.frequency N i)
    let w := (N:ℝ)⁻¹
    1 ≤ l ∧ (N:ℝ)^(1/8:ℝ) ≤ l*w ∧
    let f := pilotGrazingLaunchTensor χ a (A:ℂ) l y p
    let m := Real.sqrt (∑ i, ∑ j, ∫ z, ‖f i j z‖^2)
    w/K ≤ m ∧ m ≤ K*w ∧
    ∃ (U W : TT) (g : Axis × Axis → 𝓢(Space3, ℂ)) (z : Amp),
      (∀ i j x, g (i,j) x = ((m⁻¹:ℝ):ℂ) * f i j x ∧
        (U.val i j x : ℂ) + Complex.I * (W.val i j x : ℂ) = g (i,j) x) ∧
      (∀ i j x, x ∉ tsupport a → U.val i j x = 0 ∧ W.val i j x = 0) ∧
      z = fourierSlice (U,0) + Complex.I • fourierSlice (W,0) ∧
      (∀ k, z k sc = 0 ∧ ∀ i j, z k (tt i j) = faceFlatComplexFourier (g (i,j)) k) ∧
      SmoothEnergy z ∧ Amplitude z ∧ normAmp z = 1 ∧
      AmpCore C z ∧ normAmp (toAmp C z) ≤ S*l⁻¹ ∧
      Amplitude (toAmp C (toAmp C z)) ∧ normAmp (toAmp C (toAmp C z)) ≤ S*(l⁻¹)^2 ∧
      ∀ r : ℕ,
      (∀ d, (∫ v in {v : Space3 | 1/2*l^2 ≤ ‖v-l^2 • p‖}, ‖z v d‖^2) ≤ (R r 0*(l⁻¹)^r)^2) ∧
      ‖pairAmp z (realMate z)‖ ≤ R r 0*(l⁻¹)^r ∧
      ∃ u : ℕ → Component → MvPolynomial (Fin 3) ℂ,
      (∀ e, u e sc = 0) ∧
      (∀ e ≤ 2*r, ∀ d, (u e d).totalDegree ≤ n r+e*(2*r+2) ∧
        ∀ h, ‖AddMonoidAlgebra.coeff (u e d) h‖ ≤ R r 0) ∧
      ∀ j q : ℕ, ∀ (Y P v w' : ℝ → Space3)
        (F : ℝ → Space3 × Space3 → ℂ) (G : ℝ → Component → Component → Space3 × Space3 → ℂ)
        (A B C' Z : ℝ → Matrix (Fin 3) (Fin 3) ℂ),
      (∀ t ∈ Icc (-b₀) b₀, ‖P t‖ ≤ V) →
      (∀ i j, ContinuousOn (fun t => B t i j) (Icc (-b₀) b₀) ∧
        ContinuousOn (fun t => C' t i j) (Icc (-b₀) b₀)) →
      (∀ a d, ContinuousOn (fun t => pilotGrazingConstant (G t) (B t) a d) (Icc (-b₀) b₀)) →
      (∀ e < 2*r, ∀ h : PilotGrazingPair (2*r), ∀ a d,
        ContinuousOn (fun t => pilotGrazingCoefficients (F t) (G t) e h a d) (Icc (-b₀) b₀)) →
      (∀ t ∈ Icc (-b₀) b₀, HasDerivAt Y (v t) t ∧ HasDerivAt P (w' t) t ∧
        PilotGrazingSymbolBounds l c (2*r) 2 order T (F t) ∧
        (∀ a d, PilotGrazingSymbolBounds l c (2*r) 0 order T (G t a d)) ∧
        PilotGrazingHamiltonJets (F t) (P t) (v t) (w' t) (A t) (B t) (C' t) ∧
        (C' t)ᵀ = C' t ∧ (Z t)ᵀ = Z t ∧
        (∀ i j, ‖B t i j‖ ≤ R₁ ∧ ‖C' t i j‖ ≤ R₁ ∧ ‖Z t i j‖ ≤ R₁) ∧
        (∀ i j, HasDerivAt (fun s => Z s i j) (grazingGaussianRate (A t) (B t) (C' t) (Z t) i j) t) ∧
        (∀ x : Space3, (1/2:ℝ)*‖x‖^2 ≤ grazingGaussianImag (Z t) x)) →
      Y 0 = y → P 0 = p → Z 0 = Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ) →
      ∃ Q : ℝ → ℕ → Component → MvPolynomial (Fin 3) ℂ,
        (∀ e ≤ 2*r, Q 0 e = u e ∧ Q 0 e sc = 0 ∧
          (∀ t d, (Q t e d).totalDegree ≤ n r+e*(2*r+2)) ∧
          ∀ t ∈ Icc (-b₀) b₀, ∀ d h, ‖AddMonoidAlgebra.coeff (Q t e d) h‖ ≤ H r j q ∧
            DifferentiableAt ℝ (fun s => AddMonoidAlgebra.coeff (Q s e d) h) t) ∧
      ∃ U' W' : Component → ℝ → Lp ℂ 2 (volume : Measure Space3),
      ∀ t ∈ Ioo (-b₀) b₀, ∃ g' : ℕ → Component → 𝓢(Space3, ℂ),
        (∀ e ≤ 2*r, ∀ d, (∀ x : Space3, g' e d x = pilotGrazingEval (Z t) (Q t e d) (fun i => x i)) ∧
          ∀ a, schwartzSeminormFamily ℝ Space3 ℂ a (g' e d) ≤ S₁ r j q a) ∧
        ∀ d, HasDerivAt (U' d) (W' d t) t ∧
        (∃ D' : Lp ℂ 2 (volume : Measure Space3),
          (⇑D' =ᵐ[volume] fun x =>
            ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • P t) (x-Y t) *
              ∑ e ∈ Finset.range (2*r+1), ((l⁻¹:ℝ):ℂ)^e *
                pilotGrazingEnvelopeAction l (F t) (G t) (g' e) d (l • (x-Y t))) ∧
          ‖Complex.I • W' d t - D'‖ ≤ H r j q * (l⁻¹)^(2*r+1)) ∧
        ∃ f : 𝓢(Space3, ℂ), (⇑(U' d t) =ᵐ[volume] f) ∧
          (∀ x, f x = pilotGrazingSeries l (Y t) (P t) (Z t) (Q t) (2*r) d x) ∧
          (∀ x, faceFlatComplexFourier f x =
            (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-x) (Y t) *
              ∑ e ∈ Finset.range (2*r+1), ((l⁻¹:ℝ):ℂ)^e * faceFlatComplexFourier (g' e d) (l⁻¹ • (x-l^2 • P t))) ∧
          (t = 0 → (∫ v, ((1+‖v‖/l^2)^j * ‖z v d - faceFlatComplexFourier f v‖)^2) ≤ (H r j q*(l⁻¹)^r)^2) ∧
          (∫ x in {x : Space3 | α*w ≤ ‖x-Y t‖}, ((1+l * ‖x-Y t‖)^j * ‖f x‖)^2) ≤ (H r j q*((N:ℝ)⁻¹)^q)^2 ∧
          (∫ v in {v : Space3 | α*w*l^2 ≤ ‖v-l^2 • P t‖}, ((1+‖v‖/l^2)^j * ‖faceFlatComplexFourier f v‖)^2) ≤
            (H r j q*((N:ℝ)⁻¹)^q)^2 := by
  obtain ⟨χ, a, ha, hc, hs, hOne, A, hA, K, hK, S, hS, n, R, hR, _, _, hLaunch⟩ :=
    pilotGrazingLaunchPath_rates C D hb κ hκ 1 le_rfl
  refine ⟨χ, a, ha, hc, hs, hOne, A, hA, K, hK, S, hS, n, R, hR, ?_⟩
  intro c R₁ b₀ hc' hR₁ hb₀ order T hT V α hV hα
  obtain ⟨H, hH, S₁, hS₁, hAll⟩ := hLaunch hc' hR₁ hb₀ order T hT hV hα
  refine ⟨H, hH, S₁, hS₁, hAll.mono ?_⟩
  intro N hN i hi y p hy hp hAngle
  obtain ⟨hl, hScale, hLow, hHigh, U, W, g, z, hg, hSupport, hzEq, hz, hSmooth, hAmp, hNorm,
    hCore, hInfra₁, hAmp₂, hInfra₂, _, hRest⟩ := hN i hi y p hy hp hAngle
  exact ⟨hl, hScale, hLow, hHigh, U, W, g, z, hg, hSupport, hzEq, hz, hSmooth, hAmp, hNorm,
    hCore, hInfra₁, hAmp₂, hInfra₂, hRest⟩

end QG.Scalar.Measurements.Stations
