import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingTaylorBound
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingTaylorWord

/-! Taylor coefficients and the Fourier remainder under phase-space rescaling. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped Classical ContDiff SchwartzMap

set_option autoImplicit false

local notation "Phase" => Space3 × Space3

def pilotGrazingScaledSymbol (l : ℝ) (d : ℕ) (F : Phase → ℂ) (p : Phase) : ℂ :=
  l^d • F (l⁻¹ • p)

/-- Each derivative contributes one inverse scale on the real phase space. -/
theorem pilotGrazingScaledSymbol_iteratedFDeriv (l : ℝ) (d n : ℕ)
    (F : Phase → ℂ) (hF : ContDiff ℝ ∞ F) (p : Phase) :
    iteratedFDeriv ℝ n (pilotGrazingScaledSymbol l d F) p =
      (l^d * (l⁻¹)^n) • iteratedFDeriv ℝ n F (l⁻¹ • p) := by
  have hComp : ContDiff ℝ n (fun q : Phase => F (l⁻¹ • q)) :=
    (hF.of_le (by simp)).comp (contDiff_id.const_smul _)
  unfold pilotGrazingScaledSymbol
  rw [iteratedFDeriv_const_smul_apply' hComp.contDiffAt,
    iteratedFDeriv_comp_const_smul l⁻¹ (hF.of_le (by simp)), smul_smul]

private theorem grazingScaledSymbol_factor {l : ℝ} (hl : l ≠ 0) (d i : ℕ) :
    l^d * (l⁻¹)^(d+i) = (l⁻¹)^i := by
  rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hl, one_pow, one_mul]

theorem pilotGrazingScaledSymbol_word {l : ℝ} (hl : 1 ≤ l) (d i : ℕ)
    (F : Phase → ℂ) (hF : ContDiff ℝ ∞ F) (X z : Space3) :
    let n := d+i
    (n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n (pilotGrazingScaledSymbol l d F) 0
      (fun _ => (X,z)) =
      ((l⁻¹:ℝ):ℂ)^i * ∑ v : Fin n → PilotGrazingCoordinate,
        pilotGrazingJet F n v * ((pilotGrazingXWord v).map (fun j => (X j:ℂ))).prod *
          ((pilotGrazingPWord v).map (fun j => (z j:ℂ))).prod := by
  dsimp only
  have hl₀ : l ≠ 0 := (zero_lt_one.trans_le hl).ne'
  rw [pilotGrazingScaledSymbol_iteratedFDeriv l d (d+i) F hF, smul_zero,
    grazingScaledSymbol_factor hl₀, smul_apply, smul_comm ((↑(d+i).factorial : ℝ)⁻¹),
    pilotGrazingTaylor_word, Complex.real_smul, Complex.ofReal_pow]

theorem pilotGrazingScaledSymbol_bound (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q)
    (d k j : ℕ) (hd : d ≤ 2) {c : ℝ} (hc : 0 < c) (m : ℕ → ℕ)
    (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) :
    ∃ K ≥ (0:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ (g : 𝓢(Space3, ℂ)),
    (∀ q, schwartzSeminormFamily ℝ Space3 ℂ q g ≤ S q) →
    ∀ (F : Phase → ℂ), ContDiff ℝ ∞ F →
    (∀ n, ∀ p : Phase, ‖p.2‖ ≤ c → ‖iteratedFDeriv ℝ n F p‖ ≤ T n) →
    (∀ n, ∀ p : Phase, c ≤ ‖p.2‖ →
      ‖iteratedFDeriv ℝ n F p‖ ≤ l^(m n) * T n * (1+‖p‖)^(d+k+1)) →
    ∀ X : Space3,
      let G := pilotGrazingScaledSymbol l d F
      let R := fun z : Space3 => G (X,z) - pilotGrazingTaylor G (d+k) (X,z)
      Function.HasTemperateGrowth R ∧
      (1+‖X‖)^j * ‖faceFlatComplexFourier
        (SchwartzMap.smulLeftCLM ℂ R (faceFlatComplexFourier g)) (-X)‖ ≤ K * (l⁻¹)^(k+1) := by
  obtain ⟨K, hK, hFourier⟩ :=
    pilotGrazingTaylor_bound S hS (d+k) (k+1) j hc (fun n => d + m n) T hT
  refine ⟨K, hK, ?_⟩
  intro l hl g hg F hF hNear hFar
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hInv₀ : 0 ≤ l⁻¹ := inv_nonneg.mpr hl₀.le
  have hInv₁ : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  let G := pilotGrazingScaledSymbol l d F
  have hG : ContDiff ℝ ∞ G := (hF.comp (contDiff_id.const_smul l⁻¹)).const_smul (l^d)
  have hNorm (n : ℕ) (p : Phase) : ‖iteratedFDeriv ℝ n G p‖ =
      l^d * (l⁻¹)^n * ‖iteratedFDeriv ℝ n F (l⁻¹ • p)‖ := by
    change ‖iteratedFDeriv ℝ n (pilotGrazingScaledSymbol l d F) p‖ = _
    rw [pilotGrazingScaledSymbol_iteratedFDeriv l d n F hF, norm_smul,
      Real.norm_of_nonneg (by positivity)]
  have hCoef (n : ℕ) : l^d * (l⁻¹)^n ≤ l^d :=
    mul_le_of_le_one_right (pow_nonneg hl₀.le d) (pow_le_one₀ hInv₀ hInv₁)
  have hCutNorm (p : Phase) : ‖(l⁻¹ • p).2‖ = l⁻¹ * ‖p.2‖ := by
    change ‖l⁻¹ • p.2‖ = _
    rw [norm_smul, Real.norm_of_nonneg hInv₀]
  have hCut : l⁻¹ * (c*l) = c := by
    rw [mul_left_comm, inv_mul_cancel₀ hl₀.ne', mul_one]
  apply hFourier hl g hg G hG
  · intro n _
    rw [hNorm, smul_zero]
    have hAtZero : ‖iteratedFDeriv ℝ n F 0‖ ≤ T n :=
      hNear n 0 (by simpa using hc.le)
    exact mul_le_mul ((hCoef n).trans (pow_le_pow_right₀ hl hd)) hAtZero
      (norm_nonneg _) (sq_nonneg _)
  · intro n hn p hp
    rw [hNorm]
    have hNear' : ‖(l⁻¹ • p).2‖ ≤ c := by
      rw [hCutNorm, ← hCut]
      exact mul_le_mul_of_nonneg_left hp hInv₀
    have hDecay : l^d * (l⁻¹)^n ≤ (l⁻¹)^(k+1) := by
      calc
        _ ≤ l^d * (l⁻¹)^(d+(k+1)) := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hInv₀ hInv₁ (by omega)) (pow_nonneg hl₀.le _)
        _ = _ := grazingScaledSymbol_factor hl₀.ne' d (k+1)
    exact mul_le_mul hDecay (hNear n _ hNear') (norm_nonneg _) (pow_nonneg hInv₀ _)
  · intro n p hp
    rw [hNorm]
    have hFar' : c ≤ ‖(l⁻¹ • p).2‖ := by
      rw [hCutNorm, ← hCut]
      exact mul_le_mul_of_nonneg_left hp hInv₀
    have hRadius : ‖l⁻¹ • p‖ ≤ ‖p‖ := by
      rw [norm_smul, Real.norm_of_nonneg hInv₀]
      exact mul_le_of_le_one_left (norm_nonneg _) hInv₁
    calc
      _ ≤ l^d * (l^(m n) * T n * (1+‖l⁻¹ • p‖)^(d+k+1)) :=
        mul_le_mul (hCoef n) (hFar n _ hFar') (norm_nonneg _) (pow_nonneg hl₀.le _)
      _ ≤ l^d * (l^(m n) * T n * (1+‖p‖)^(d+k+1)) := by
        have hTn := hT n
        gcongr
      _ = l^(d + m n) * T n * (1+‖p‖)^(d+k+1) := by rw [pow_add]; ring

end QG.Scalar.Measurements.Stations
