import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchGraph
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchInfra
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchSpectrum

/-! A single compact TT launch supplies the infrared and graph estimates at all orders. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Scalar.Geometry QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission MeasureTheory
open scoped ContDiff InnerProductSpace Matrix SchwartzMap

open private grazingGaussianImag_initial from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingGaussianRiccati

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem launchReady_series {V Q : ℝ} {l : ℝ} (hV : 0 ≤ V) (hQ : 1 ≤ Q) (hl : 1 ≤ l)
    (n k : ℕ) (y p : Space3) (hp : ‖p‖ ≤ V) (u : ℕ → Axis × Axis → MvPolynomial (Fin 3) ℂ)
    (hu : ∀ e ≤ k, ∀ d, (u e d).totalDegree ≤ n+e*(k+2) ∧
      ∀ v, ‖AddMonoidAlgebra.coeff (u e d) v‖ ≤ Q) (d : Axis × Axis) :
    ∃ h : 𝓢(Space3, ℂ), ∀ v, h v =
      pilotGrazingSeries l y p (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) u k d v := by
  let Z := Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  obtain ⟨B, hB, hSchwartz⟩ := pilotGrazingSchwartz (n+k*(k+2)) hQ
  obtain ⟨_, _, hExterior⟩ := pilotGrazingSeries_exterior (τ := Axis × Axis) k B hB hV 0 0
  have hSym : Zᵀ = Z := by simp [Z, Matrix.transpose_smul]
  have hEntry (i j : Fin 3) : ‖Z i j‖ ≤ Q := by
    apply le_trans _ hQ
    by_cases hij : i = j <;> simp [Z, Matrix.smul_apply, hij, smul_eq_mul]
  have hImag (x : Space3) : (1/2 : ℝ) * ‖x‖^2 ≤ grazingGaussianImag Z x := by
    change (1/2 : ℝ) * ‖x‖^2 ≤
      grazingGaussianImag (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) x
    rw [grazingGaussianImag_initial]
    exact mul_le_of_le_one_left (sq_nonneg _) (by norm_num)
  have hMake (e : ℕ) (he : e ≤ k) (d : Axis × Axis) :=
    hSchwartz Z (u e d) hSym hEntry hImag
      ((hu e he d).1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _)) (hu e he d).2
  choose env hEnv hEnvB using hMake
  let envs (e : ℕ) (d : Axis × Axis) : 𝓢(Space3, ℂ) :=
    if he : e ≤ k then env e he d else 0
  have hEnvs (e : ℕ) (he : e ≤ k) (d : Axis × Axis) :
      (∀ x : Space3, envs e d x = pilotGrazingEval Z (u e d) (fun j => x j)) ∧
      ∀ q, schwartzSeminormFamily ℝ Space3 ℂ q (envs e d) ≤ B q := by
    simpa only [envs, dite_eq_left he] using And.intro (hEnv e he d) (hEnvB e he d)
  obtain ⟨h, hh, _, _⟩ := hExterior hl y p Z u envs hp hEnvs d
  exact ⟨h, hh⟩

private theorem launchReady_sq_le {A B t : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (ht : 0 ≤ t) :
    (A*t)^2 ≤ (B*t)^2 :=
  pow_le_pow_left₀ (mul_nonneg hA ht) (mul_le_mul_of_nonneg_right hAB ht) 2

/-- The mass, support and all Fourier bounds hold for the same physical launch. -/
theorem pilotGrazingLaunchReady (C : Constants) (χ : ContDiffBump (0 : Space3))
    (a : Space3 → ℂ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hs : ∀ x ∈ tsupport a, χ.rOut < ‖x‖)
    {c β V : ℝ} (hc' : 0 < c) (hβ : 0 < β) (hV : 1 ≤ V) :
    ∃ b > (0:ℝ), ∃ K ≥ (1:ℝ), ∃ S ≥ (1:ℝ), ∃ n : ℕ → ℕ, ∃ R : ℕ → ℕ → ℝ, (∀ r j, 1 ≤ R r j) ∧
    ∀ (l w : ℝ) (y p : Space3),
      1 ≤ l → 0 < w → K ≤ l*w → χ.rOut ≤ ‖y‖ → ‖y‖ ≤ V → a y = 1 →
      c ≤ ‖p‖ → ‖p‖ ≤ V →
      (1 - (⟪y,p⟫_ℝ / (‖y‖ * ‖p‖))^2) ∈ Set.Icc (β*w) (V*w) →
      let f := pilotGrazingLaunchTensor χ a (b:ℂ) l y p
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
        (∀ d, (∫ v in {v : Space3 | c/2*l^2 ≤ ‖v-l^2 • p‖}, ‖z v d‖^2) ≤ (R r 0*(l⁻¹)^r)^2) ∧
        ‖pairAmp z (realMate z)‖ ≤ R r 0*(l⁻¹)^r ∧
        ∃ u : ℕ → (Axis × Axis) → MvPolynomial (Fin 3) ℂ,
        (∀ i ≤ 2*r, ∀ d, (u i d).totalDegree ≤ n r+i*(2*r+2) ∧
          ∀ h, ‖AddMonoidAlgebra.coeff (u i d) h‖ ≤ R r 0) ∧
        ∀ d, ∃ h : 𝓢(Space3, ℂ),
          (∀ v, h v = pilotGrazingSeries l y p (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) u (2*r) d v) ∧
          (∫ v, ‖g d v-h v‖^2) ≤ (R r 0*(l⁻¹)^(2*r+1))^2 ∧
          ∀ j : ℕ, let weight := fun v : Space3 => (1+‖v‖/l^2)^j
          (∫ v, (weight v * ‖faceFlatComplexFourier (g d) v‖)^2) ≤ (R r j)^2 ∧
          (∫ v, (weight v * ‖faceFlatComplexFourier (g d-h) v‖)^2) ≤ (R r j*(l⁻¹)^r)^2 := by
  have hcHalf : 0 < c/2 := div_pos hc' (by norm_num)
  obtain ⟨b, hb, K, hK, hSpectrum⟩ := pilotGrazingLaunchSpectrum χ a ha hc hcHalf hβ hV
  choose N Q hQ hSpectrum using hSpectrum
  obtain ⟨S, hS, hInfra⟩ := pilotGrazingLaunchInfra C (tsupport a) hc hc' (hQ 6)
  choose B hB hGraph using fun r j : ℕ =>
    pilotGrazingLaunchGraph χ a ha hc (b : ℂ) hV (hQ (2*r)) (N (2*r)) r j
  let R (r j : ℕ) := max (max (Q r) (Q (2*r))) (B r j)
  have hR₁ (r j : ℕ) : Q r ≤ R r j := (le_max_left _ _).trans (le_max_left _ _)
  have hR₂ (r j : ℕ) : Q (2*r) ≤ R r j := (le_max_right _ _).trans (le_max_left _ _)
  have hR₃ (r j : ℕ) : B r j ≤ R r j := le_max_right _ _
  refine ⟨b, hb, K, hK, S, hS, fun r => N (2*r), R, fun r j => (hB r j).trans (hR₃ r j), ?_⟩
  intro l w y p hl hw hKw hy hyV hay hp hpV hAngle f m
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hpHalf : c/2 ≤ ‖p‖ := (by linarith only [hc'] : c/2 ≤ c).trans hp
  have hSpec (k : ℕ) := hSpectrum k l w y p hl hw hKw hy hyV hay hpHalf hpV hAngle
  obtain ⟨hLower, hUpper, hMass, _, hSix⟩ := hSpec 6
  have hm₀ : 0 < m := (div_pos hw hK₀).trans_le hLower
  have hRecip : m⁻¹ ∈ Set.Icc (0:ℝ) l := by
    refine ⟨(inv_pos.mpr hm₀).le, (inv_le_iff_one_le_mul₀ hm₀).2 ?_⟩
    have hMin : 1/l ≤ w/K := by
      apply (div_le_div_iff₀ hl₀ hK₀).2
      simpa only [one_mul, mul_comm w l] using hKw
    have hMinMass : 1/l ≤ m := hMin.trans hLower
    simpa only [mul_comm m l] using (div_le_iff₀ hl₀).mp hMinMass
  obtain ⟨U, W, g, z, hField, hSupport, hzEq, hz, hSmooth, hAmp, hNorm⟩ :=
    pilotGrazingLaunchPhysical χ a ha hc hs (b : ℂ) (m⁻¹ : ℝ) l y p hMass
  have hg (i j : Axis) (x : Space3) : g (i,j) x = ((m⁻¹ : ℝ) : ℂ) * f i j x :=
    (hField i j x).1
  have hCopies (i j : Axis) (x : Space3) :
      (U.val i j x : ℂ) + Complex.I * (W.val i j x : ℂ) = g (i,j) x :=
    (hField i j x).2.trans (hg i j x).symm
  have hgSupport (d : Axis × Axis) (x : Space3) (hx : x ∉ tsupport a) : g d x = 0 := by
    rw [← hCopies d.1 d.2 x]
    simp only [(hSupport d.1 d.2 x hx).1, (hSupport d.1 d.2 x hx).2,
      Complex.ofReal_zero, mul_zero, add_zero]
  have hgMass : (∑ i, ∑ j, ∫ x, ‖g (i,j) x‖^2) = 1 := by
    simpa only [hg] using hMass
  obtain ⟨hCore, hFirst, hAmp₂, hSecond⟩ :=
    hInfra l hl p hp g hgSupport hgMass z hz hSmooth hAmp hNorm (hSix g hg z hz hAmp hNorm).1
  refine ⟨hLower, hUpper, U, W, g, z, fun i j x => ⟨hg i j x, hCopies i j x⟩,
    hSupport, hzEq, hz, hSmooth, hAmp, hNorm, hCore, hFirst, hAmp₂, hSecond, ?_⟩
  intro r
  have hPow (k : ℕ) : 0 ≤ (l⁻¹)^k := pow_nonneg (inv_nonneg.mpr hl₀.le) k
  obtain ⟨hTail, hMate⟩ := (hSpec r).2.2.2.2 g hg z hz hAmp hNorm
  obtain ⟨u, hu, hApprox⟩ := (hSpec (2*r)).2.2.2.1
  refine ⟨fun d => (hTail d).trans (launchReady_sq_le (zero_le_one.trans (hQ r)) (hR₁ r 0) (hPow r)),
    hMate.trans (mul_le_mul_of_nonneg_right (hR₁ r 0) (hPow r)), u, ?_, ?_⟩
  · exact fun e he d => ⟨(hu e he d).1, fun v => ((hu e he d).2 v).trans (hR₂ r 0)⟩
  · intro d
    obtain ⟨h, hh⟩ := launchReady_series (zero_le_one.trans hV) (hQ (2*r)) hl
      (N (2*r)) (2*r) y p hpV u hu d
    have hClose : (∫ v, ‖g d v - h v‖^2) ≤ (Q (2*r)*(l⁻¹)^(2*r+1))^2 := by
      simpa only [hg, hh] using (hApprox d).2
    refine ⟨h, hh, hClose.trans
      (launchReady_sq_le (zero_le_one.trans (hQ (2*r))) (hR₂ r 0) (hPow (2*r+1))), ?_⟩
    intro j
    have hGraph' := hGraph r j l hl m⁻¹ hRecip y p hpV d.1 d.2 (g d) h (hg d.1 d.2) u hu hh hClose
    refine ⟨hGraph'.1.2.trans (pow_le_pow_left₀ (zero_le_one.trans (hB r j)) (hR₃ r j) 2),
      hGraph'.2.2.trans (launchReady_sq_le (zero_le_one.trans (hB r j)) (hR₃ r j) (hPow r))⟩

end QG.Scalar.Measurements.Stations
