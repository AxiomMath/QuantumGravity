import QG.Scalar.Measurements.Stations.AngularModes.StationAngularWindow
import QG.Scalar.Measurements.Area.Multipoles.DipoleProfileGram

/-! Fourier decay away from both azimuthal carriers of a compact smooth window. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff SchwartzMap

set_option autoImplicit false

private theorem azimuth_cis_add (a b : ℝ) : cis (a+b) = cis a * cis b := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem azimuth_cos_cis (a : ℝ) : (Real.cos a : ℂ) = (cis a + cis (-a))/2 := by
  rw [Complex.ofReal_cos]
  simp only [Complex.cos, cis, Complex.ofReal_neg, mul_comm Complex.I]

/-- Multiplication by a phase-shifted cosine gives the two signed Fourier translates. -/
theorem stationAngularAzimuth_transform {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (μ m φ : ℝ) :
    transform1 (fun y => χ y * Real.cos (μ*y+φ)) m =
      (cis φ * transform1 χ (m-μ) + cis (-φ) * transform1 χ (m+μ))/2 := by
  have hCos : Continuous (fun y : ℝ => Real.cos (μ*y+φ)) := by fun_prop
  have hInput : Integrable χ := hχ.integrable_of_hasCompactSupport hc
  have hModulated : Integrable (fun y => χ y * Real.cos (μ*y+φ)) :=
    (hχ.mul hCos).integrable_of_hasCompactSupport hc.mul_right
  let K (k y : ℝ) := cis (-k*y) * (χ y : ℂ)
  have hK (k : ℝ) : Integrable (K k) := by
    have hContinuous : Continuous (K k) := by
      dsimp [K, cis]
      fun_prop
    have hCompact : HasCompactSupport (fun y => (χ y : ℂ)) :=
      hc.comp_left (g := fun a : ℝ => (a : ℂ)) Complex.ofReal_zero
    exact hContinuous.integrable_of_hasCompactSupport hCompact.mul_left
  have hSplit :
      (∫ y, cis (-m*y) * ((χ y * Real.cos (μ*y+φ) : ℝ) : ℂ)) =
        (cis φ * (∫ y, K (m-μ) y) + cis (-φ) * (∫ y, K (m+μ) y))/2 := by
    calc
      _ = ∫ y, (cis φ * K (m-μ) y + cis (-φ) * K (m+μ) y)/2 := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          have hPlus : cis (-m*y) * cis (μ*y+φ) = cis φ * cis (-(m-μ)*y) := by
            rw [← azimuth_cis_add, ← azimuth_cis_add]
            congr 1
            ring
          have hMinus : cis (-m*y) * cis (-(μ*y+φ)) = cis (-φ) * cis (-(m+μ)*y) := by
            rw [← azimuth_cis_add, ← azimuth_cis_add]
            congr 1
            ring
          dsimp only
          rw [Complex.ofReal_mul, azimuth_cos_cis]
          calc
            _ = ((cis (-m*y) * cis (μ*y+φ)) * (χ y : ℂ) +
                (cis (-m*y) * cis (-(μ*y+φ))) * (χ y : ℂ))/2 := by ring
            _ = _ := by rw [hPlus, hMinus]; dsimp only [K]; ring
      _ = _ := by
        rw [integral_div, integral_add ((hK (m-μ)).const_mul _) ((hK (m+μ)).const_mul _),
          integral_const_mul, integral_const_mul]
  rw [transform1_of_integrable hModulated m, hSplit,
    transform1_of_integrable hInput (m-μ), transform1_of_integrable hInput (m+μ)]
  change ((cis φ * (∫ y, K (m-μ) y) + cis (-φ) * (∫ y, K (m+μ) y))/2) /
      (Real.sqrt (2*Real.pi) : ℂ) =
    (cis φ * ((∫ y, K (m-μ) y) / (Real.sqrt (2*Real.pi) : ℂ)) +
      cis (-φ) * ((∫ y, K (m+μ) y) / (Real.sqrt (2*Real.pi) : ℂ)))/2
  ring

/-- Outside the signed window, the modulated transform has arbitrary power decay
in the inverse separation scale, uniformly in the phase and the rotation weight. -/
theorem stationAngularAzimuth {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (r : ℕ) : ∃ C > (0:ℝ), ∀ {s : ℕ} (i : Fin s) {u D N μ m : ℝ},
      0 < D → 0 < N → 0 ≤ μ →
      |μ/N - stationBandCentre u D i| ≤ D/(4*s) → m/N ∉ stationBandWindow u D i →
      ∀ φ : ℝ, ‖transform1 (fun y => χ y * Real.cos (μ*y+φ)) m‖ ≤
        C * (8*(s:ℝ)/(D*N))^r := by
  obtain ⟨F, hF⟩ := transform1_schwartz hχ hc
  let A := SchwartzMap.seminorm ℝ r 0 F
  have hA : 0 ≤ A := apply_nonneg _ _
  refine ⟨A+1, by linarith, ?_⟩
  intro s i u D N μ m hD hN hμ hCentre hOutside φ
  obtain ⟨hSub, hAdd⟩ := stationBandWindow_gap hD i (div_nonneg hμ hN.le) hCentre hOutside
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  let ε := D*N/(8*(s : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hSub' : ε < |m-μ| := by
    rw [← sub_div, abs_div, abs_of_pos hN] at hSub
    simpa only [ε, div_mul_eq_mul_div] using (lt_div_iff₀ hN).mp hSub
  have hAdd' : ε < |m+μ| := by
    rw [← add_div, abs_div, abs_of_pos hN] at hAdd
    simpa only [ε, div_mul_eq_mul_div] using (lt_div_iff₀ hN).mp hAdd
  have hBound {t : ℝ} (ht : ε ≤ |t|) : ‖transform1 χ t‖ ≤ (A+1) * (ε⁻¹)^r := by
    rw [← hF]
    have hPower : ε^r ≤ |t|^r := pow_le_pow_left₀ hε.le ht _
    have hWeighted : ε^r * ‖F t‖ ≤ A := calc
      _ ≤ |t|^r * ‖F t‖ := mul_le_mul_of_nonneg_right hPower (norm_nonneg _)
      _ ≤ A := by simpa only [Real.norm_eq_abs] using F.norm_pow_mul_le_seminorm ℝ r t
    have hDiv : ‖F t‖ ≤ (A+1)/ε^r :=
      (le_div_iff₀ (pow_pos hε r)).mpr (by linarith only [hWeighted])
    simpa only [div_eq_mul_inv, inv_pow] using hDiv
  have hNorm (θ : ℝ) : ‖cis θ‖ = 1 := Complex.norm_exp_I_mul_ofReal θ
  rw [stationAngularAzimuth_transform hχ.continuous hc]
  calc
    _ = ‖cis φ * transform1 χ (m-μ) + cis (-φ) * transform1 χ (m+μ)‖/2 := by
      rw [norm_div, Complex.norm_two]
    _ ≤ (‖cis φ * transform1 χ (m-μ)‖ + ‖cis (-φ) * transform1 χ (m+μ)‖)/2 :=
      div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ = (‖transform1 χ (m-μ)‖ + ‖transform1 χ (m+μ)‖)/2 := by
      simp only [norm_mul, hNorm, one_mul]
    _ ≤ (A+1) * (ε⁻¹)^r := by linarith only [hBound hSub'.le, hBound hAdd'.le]
    _ = _ := by rw [show ε⁻¹ = 8*(s : ℝ)/(D*N) from inv_div (D*N) (8*(s : ℝ))]


end QG.Scalar.Measurements.Stations
