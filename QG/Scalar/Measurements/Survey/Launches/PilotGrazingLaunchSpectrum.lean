import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchPhysical
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesExterior
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingMate

/-! Rapid exterior Fourier decay for the normalized compact tensor launch. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace Matrix SchwartzMap

open private grazingGaussianImag_initial from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingGaussianRiccati
open private physical_complex_parseval_sq from QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchPhysical

set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem launch_spectrum_tail (g h : 𝓢(Space3, ℂ)) (E : Set Space3) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hTail : (∫ u in E, ‖faceFlatComplexFourier h u‖^2) ≤ A^2)
    (hRem : (∫ x, ‖g x-h x‖^2) ≤ B^2) :
    (∫ u in E, ‖faceFlatComplexFourier g u‖^2) ≤ (2*(A+B))^2 := by
  let G := faceFlatComplexFourier g
  let H := faceFlatComplexFourier h
  let D := faceFlatComplexFourier (g-h)
  have hD : D = G-H := by
    simp only [D, G, H, faceFlatComplexFourier, sub_eq_add_neg]
    rw [FourierTransform.fourier_add, FourierTransform.fourier_neg,
      map_add, map_neg, smul_add, smul_neg]
  have hInt (f : 𝓢(Space3, ℂ)) : Integrable (fun x => ‖f x‖^2) volume :=
    (f.memLp 2 volume).integrable_norm_pow (by decide)
  have hSmall : (∫ u in E, ‖D u‖^2) ≤ B^2 := by
    calc
      _ ≤ ∫ u, ‖D u‖^2 := setIntegral_le_integral (hInt D) (ae_of_all _ (fun _ => sq_nonneg _))
      _ = ∫ x, ‖g x - h x‖^2 := physical_complex_parseval_sq (g-h)
      _ ≤ _ := hRem
  have hSum (u : Space3) : ‖G u‖^2 ≤ 2*‖H u‖^2 + 2*‖D u‖^2 := by
    have hDec : G u = H u + D u := by rw [hD, sub_apply]; abel
    have hBound := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (H u) (D u)) 2
    rw [hDec]
    nlinarith only [hBound, sq_nonneg (‖H u‖ - ‖D u‖)]
  have hHI : IntegrableOn (fun u => 2*‖H u‖^2) E := ((hInt H).const_mul 2).integrableOn
  have hDI : IntegrableOn (fun u => 2*‖D u‖^2) E := ((hInt D).const_mul 2).integrableOn
  calc
    _ ≤ ∫ u in E, (2*‖H u‖^2 + 2*‖D u‖^2) :=
      integral_mono (hInt G).integrableOn (Integrable.fun_add hHI.integrable hDI.integrable) hSum
    _ = 2 * (∫ u in E, ‖H u‖^2) + 2 * (∫ u in E, ‖D u‖^2) := by
      rw [integral_add hHI hDI, integral_const_mul, integral_const_mul]
    _ ≤ 2*A^2 + 2*B^2 := add_le_add (mul_le_mul_of_nonneg_left hTail (by norm_num))
      (mul_le_mul_of_nonneg_left hSmall (by norm_num))
    _ ≤ _ := by nlinarith only [sq_nonneg A, sq_nonneg B, mul_nonneg hA hB]

/-- The Fourier tail and the pairing with the real mate are rapidly small
at every order, using the same mass-normalized compact launch. -/
theorem pilotGrazingLaunchSpectrum (χ : ContDiffBump (0 : Space3))
    (a : Space3 → ℂ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    {c β V : ℝ} (hc' : 0 < c) (hβ : 0 < β) (hV : 1 ≤ V) :
    ∃ b > (0:ℝ), ∃ K ≥ (1:ℝ), ∀ r : ℕ, ∃ n : ℕ, ∃ R ≥ (1:ℝ),
    ∀ (l w : ℝ) (y p : Space3),
      1 ≤ l → 0 < w → K ≤ l*w → χ.rOut ≤ ‖y‖ → ‖y‖ ≤ V → a y = 1 →
      c ≤ ‖p‖ → ‖p‖ ≤ V →
      (1 - (⟪y,p⟫_ℝ / (‖y‖ * ‖p‖))^2) ∈ Set.Icc (β*w) (V*w) →
      let f := pilotGrazingLaunchTensor χ a (b:ℂ) l y p
      let m := Real.sqrt (∑ i, ∑ j, ∫ z, ‖f i j z‖^2)
      w/K ≤ m ∧ m ≤ K*w ∧
      (∑ i, ∑ j, ∫ z, ‖((m⁻¹:ℝ):ℂ) * f i j z‖^2) = 1 ∧
      (∃ u : ℕ → (Axis × Axis) → MvPolynomial (Fin 3) ℂ,
        (∀ i ≤ r, ∀ d, (u i d).totalDegree ≤ n+i*(r+2) ∧
          ∀ h, ‖AddMonoidAlgebra.coeff (u i d) h‖ ≤ R) ∧
        ∀ d : Axis × Axis,
          let h := fun z => ((m⁻¹:ℝ):ℂ) * f d.1 d.2 z -
            pilotGrazingSeries l y p (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) u r d z
          Integrable (fun z => ‖h z‖^2) volume ∧ (∫ z, ‖h z‖^2) ≤ (R*(l⁻¹)^(r+1))^2) ∧
      ∀ g : Axis × Axis → 𝓢(Space3, ℂ), (∀ i j x, g (i,j) x = ((m⁻¹:ℝ):ℂ) * f i j x) →
      ∀ z : Amp, (∀ k, z k sc = 0 ∧ ∀ i j, z k (tt i j) = faceFlatComplexFourier (g (i,j)) k) →
      Amplitude z → normAmp z = 1 →
      (∀ d, (∫ u in {u : Space3 | c*l^2 ≤ ‖u-l^2 • p‖}, ‖z u d‖^2) ≤ (R*(l⁻¹)^r)^2) ∧
      ‖pairAmp z (realMate z)‖ ≤ R*(l⁻¹)^r := by
  let Z := Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  obtain ⟨b, hb, K, hK, hUnit⟩ := pilotGrazingLaunchUnit χ a ha hc hc' hβ hV
  refine ⟨b, hb, K, hK, fun r => ?_⟩
  obtain ⟨n, Q, hQ, hApprox⟩ := hUnit r
  obtain ⟨S, hS, hSchwartz⟩ := pilotGrazingSchwartz (n+r*(r+2)) hQ
  obtain ⟨A, hA, hExterior⟩ := pilotGrazingSeries_exterior (τ := Axis × Axis)
    r S hS (zero_le_one.trans hV) 0 r
  let D := A / c^r
  have hD : 0 ≤ D := div_nonneg hA (pow_nonneg hc'.le _)
  let T := 2*(D+Q)
  have hT : 1 ≤ T := by dsimp [T]; linarith
  let C : ℝ := 1 + 2 * Fintype.card Component
  have hC : 1 ≤ C := by dsimp [C]; exact le_add_of_nonneg_right (by positivity)
  let R := C*T
  have hTR : T ≤ R := le_mul_of_one_le_left (zero_le_one.trans hT) hC
  have hQR : Q ≤ R := le_trans (by dsimp [T]; linarith) hTR
  refine ⟨n, R, hT.trans hTR, fun l w y p hl hw hKw hy hyV ha₁ hp hpV hAngle => ?_⟩
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  obtain ⟨hLow, hHigh, hMass, u, huv, huApprox⟩ :=
    hApprox l w y p hl hw hKw hy hyV ha₁ hp hpV hAngle
  refine ⟨hLow, hHigh, hMass, ⟨u, ?_, ?_⟩, fun g hg z hz hAmp hNorm => ?_⟩
  · exact fun i hi d => ⟨(huv i hi d).1,fun h => ((huv i hi d).2 h).trans hQR⟩
  · intro d
    refine ⟨(huApprox d).1,(huApprox d).2.trans ?_⟩
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hQR (by positivity)) 2
  have hSym : Zᵀ = Z := by simp [Z, Matrix.transpose_smul]
  have hEntry (i j : Fin 3) : ‖Z i j‖ ≤ Q := by
    apply le_trans _ hQ
    by_cases hij : i = j <;> simp [Z, Matrix.smul_apply, hij, smul_eq_mul]
  have hImag (x : Space3) : (1/2 : ℝ) * ‖x‖^2 ≤ grazingGaussianImag Z x := by
    change (1/2 : ℝ) * ‖x‖^2 ≤ grazingGaussianImag (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) x
    rw [grazingGaussianImag_initial]
    exact mul_le_of_le_one_left (sq_nonneg _) (by norm_num)
  have hMake (i : ℕ) (hi : i ≤ r) (d : Axis × Axis) :
      ∃ f : 𝓢(Space3, ℂ), (∀ x : Space3, f x = pilotGrazingEval Z (u i d) (fun j => x j)) ∧
        (∀ q, schwartzSeminormFamily ℝ Space3 ℂ q f ≤ S q) :=
    hSchwartz Z (u i d) hSym hEntry hImag
      ((huv i hi d).1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)) (huv i hi d).2
  choose env hEnv hEnvS using hMake
  let envs (i : ℕ) (d : Axis × Axis) : 𝓢(Space3, ℂ) :=
    if hi : i ≤ r then env i hi d else 0
  have hEnvs (i : ℕ) (hi : i ≤ r) (d : Axis × Axis) :
      (∀ x : Space3, envs i d x = pilotGrazingEval Z (u i d) (fun j => x j)) ∧
      ∀ q, schwartzSeminormFamily ℝ Space3 ℂ q (envs i d) ≤ S q := by
    simpa only [envs, dite_eq_left hi] using And.intro (hEnv i hi d) (hEnvS i hi d)
  let E : Set Space3 := {v | c*l^2 ≤ ‖v-l^2 • p‖}
  have hE : MeasurableSet E :=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet
  have hOn (v : Space3) (hv : v ∈ E) : c*l ≤ l⁻¹ * ‖v-l^2 • p‖ := by
    change c*l^2 ≤ ‖v-l^2 • p‖ at hv
    have h := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hl₀.le)
    calc
      _ = l⁻¹ * (c*l^2) := by field_simp
      _ ≤ _ := h
  have hGain : A / (c*l)^r = D*(l⁻¹)^r := by
    rw [mul_pow, inv_pow, div_mul_eq_div_div]
    rfl
  have hTail (d : Component) :
      (∫ v in E, ‖z v d‖^2) ≤ (T*(l⁻¹)^r)^2 := by
    rcases d with ⟨i,j⟩ | ⟨⟩
    · obtain ⟨h, hh, _, hTails⟩ := hExterior hl y p Z u envs hpV hEnvs (i,j)
      have h₁ : (∫ v in E, ‖faceFlatComplexFourier h v‖^2) ≤ (D*(l⁻¹)^r)^2 := by
        simpa only [pow_zero, one_mul, hGain] using
          ((hTails (c*l) (mul_pos hc' hl₀) E hE).2 hOn).2
      have hInv : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
      have hPow : (l⁻¹)^r ≥ 0 := pow_nonneg (inv_nonneg.mpr hl₀.le) r
      have h₂ : (∫ x, ‖g (i,j) x - h x‖^2) ≤ (Q*(l⁻¹)^r)^2 := by
        calc
          _ ≤ (Q*(l⁻¹)^(r+1))^2 := by simpa only [hg, hh] using (huApprox (i,j)).2
          _ ≤ _ := by
            have hm : Q*(l⁻¹)^(r+1) ≤ Q*(l⁻¹)^r := by
              rw [pow_succ, ← mul_assoc]
              exact mul_le_of_le_one_right (mul_nonneg (zero_le_one.trans hQ) hPow) hInv
            exact pow_le_pow_left₀ (by positivity) hm 2
      have hFT := launch_spectrum_tail (g (i,j)) h E
        (mul_nonneg hD hPow) (mul_nonneg (zero_le_one.trans hQ) hPow) h₁ h₂
      have hBound : 2*(D*(l⁻¹)^r + Q*(l⁻¹)^r) = T*(l⁻¹)^r := by dsimp [T]; ring
      simp only [hBound] at hFT
      change (∫ v in E, ‖z v (tt i j)‖^2) ≤ _
      simpa only [fun v => (hz v).2 i j] using hFT
    · have hz₀ (v : Space3) : z v sc = 0 := (hz v).1
      change (∫ v in E, ‖z v sc‖^2) ≤ _
      simp only [hz₀, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero]
      exact sq_nonneg _
  have hp' : c*l^2 ≤ ‖l^2 • p‖ := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg l), mul_comm c]
    exact mul_le_mul_of_nonneg_left hp (sq_nonneg l)
  have hP : 0 ≤ (l⁻¹)^r := pow_nonneg (inv_nonneg.mpr hl₀.le) _
  have hMate := pilotGrazingMate z hAmp (l^2 • p) (mul_pos hc' (sq_pos_of_pos hl₀)) hp'
    (mul_nonneg (zero_le_one.trans hT) hP) hTail
  refine ⟨fun d => (hTail d).trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hTR hP) 2), ?_⟩
  rw [hNorm] at hMate
  apply hMate.trans
  dsimp [R, C]
  nlinarith only [mul_nonneg (zero_le_one.trans hT) hP]

end QG.Scalar.Measurements.Stations
