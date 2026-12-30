import QG.Scalar.BlackHoles.Evaporation.Clock.ClockTaperedRetention
import Mathlib.Analysis.Fourier.Inversion

/-! Inverting the signed age transform leaves the original momentum
and field spectators untouched. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped FourierTransform InnerProductSpace

namespace QG.Scalar.Evaporation.ClockRecoilAge

variable {H : Hilbert}

private abbrev scale : ℝ := 2 * Real.pi

private theorem scale_pos : 0 < scale := by unfold scale; positivity

/-- Fourier analysis in the original spatial coordinates only. The
time coordinate stays equal to the original physical age. -/
def spatialAtAge (u : Four → H.E) (k : Space3) (t : ℝ) : H.E :=
  (Real.sqrt scale)⁻¹ ^ 3 • ∫ X : Space3, cis (-⟪k, X⟫_ℝ) • u (t, X)

private theorem spatialAtAge_integrable {u : Four → H.E} (hu : Integrable u) (k : Space3) :
    Integrable (spatialAtAge u k) := by
  rw [Measure.volume_eq_prod ℝ Space3] at hu
  have hp : Continuous (fun q : Four => cis (-⟪k, q.2⟫_ℝ)) := by unfold cis; fun_prop
  have h := hu.bdd_smul 1 hp.aestronglyMeasurable
    (ae_of_all _ fun q => le_of_eq (Complex.norm_exp_I_mul_ofReal _))
  exact (Integrable.integral_prod_left h).smul _

private theorem recoilFourier_factor {u : Four → H.E} (hu : Integrable u)
    (k : Space3) (η : ℝ) :
    recoilFourier (H := H) u η k =
      (Real.sqrt scale)⁻¹ • (𝓕 (spatialAtAge u k)) (η / scale) := by
  rw [Measure.volume_eq_prod ℝ Space3] at hu
  have hp : Continuous (fun q : Four => recoilPhase q.1 η q.2 k) := by
    unfold recoilPhase cis
    fun_prop
  have hpB : ∀ q : Four, ‖recoilPhase q.1 η q.2 k‖ ≤ ‖((2 : ℂ) * ↑Real.pi) ^ 2‖⁻¹ := by
    intro q
    simp only [recoilPhase, norm_div, cis, Complex.norm_exp_I_mul_ofReal, one_div, le_rfl]
  have hF : Integrable (fun q : Four => recoilPhase q.1 η q.2 k • u q)
      ((volume : Measure ℝ).prod (volume : Measure Space3)) :=
    hu.bdd_smul _ hp.aestronglyMeasurable (ae_of_all _ hpB)
  unfold recoilFourier
  rw [Measure.volume_eq_prod ℝ Space3, integral_prod _ hF,
    Real.fourier_real_eq_integral_exp_smul, ← integral_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    have hη : -2 * Real.pi * t * (η / scale) = -(η * t) := by
      dsimp only [scale]
      field_simp [Real.pi_ne_zero]
    dsimp only
    rw [hη]
    simp only [spatialAtAge, RCLike.real_smul_eq_coe_smul (K := ℂ), ← integral_smul]
    apply integral_congr_ae
    exact ae_of_all _ fun X => by
      simp only [smul_smul, recoilPhase, neg_add, cis, div_eq_mul_inv]
      congr 1
      have hnorm : (Real.sqrt scale)⁻¹ * (Real.sqrt scale)⁻¹ ^ 3 = scale⁻¹ ^ 2 := by
        rw [← pow_succ', show (3 + 1 : ℕ) = 2 * 2 by decide, pow_mul, inv_pow, Real.sq_sqrt scale_pos.le]
      have hnormC : (((Real.sqrt scale)⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt scale)⁻¹ ^ 3 : ℝ) : ℂ) = (scale : ℂ)⁻¹ ^ 2 := by
        exact_mod_cast hnorm
      rw [show (2 * (Real.pi : ℂ)) = (scale : ℂ) from by unfold scale; push_cast; rfl,
        ← inv_pow, ← hnormC]
      have hphase : Complex.I * (↑(-(η * t) + -⟪k, X⟫_ℝ) : ℂ) =
          (↑(-(η * t)) : ℂ) * Complex.I + Complex.I * ↑(-⟪k, X⟫_ℝ) := by
        push_cast
        ring
      rw [hphase, Complex.exp_add]
      ring_nf; rfl

/-- Undoing the age frequency of the original recoil transform
recovers the spatial momentum section at the original date. -/
theorem transform_recoilFourier {u : Four → H.E} (hu : Integrable u) (k : Space3)
    (hc : Continuous (spatialAtAge u k))
    (hI : Integrable (fun η => recoilFourier (H := H) u η k)) :
    TerminalSpectatorTail.transform (fun η => recoilFourier (H := H) u η k) = spatialAtAge u k := by
  let f := fun η => recoilFourier (H := H) u η k
  let g := spatialAtAge u k
  have hg : Integrable g := spatialAtAge_integrable hu k
  have hScale (η : ℝ) : (𝓕 g) η = Real.sqrt scale • f (scale * η) := by
    rw [show f (scale * η) = _ from recoilFourier_factor hu k (scale * η), smul_smul]
    rw [mul_div_cancel_left₀ η scale_pos.ne', mul_inv_cancel₀ (Real.sqrt_pos.mpr scale_pos).ne', one_smul]
  have hFg : Integrable (𝓕 g) := by
    rw [show 𝓕 g = fun η => Real.sqrt scale • f (scale * η) from funext hScale]
    exact (hI.comp_smul scale_pos.ne').smul _
  have hInv : 𝓕⁻ (𝓕 g) = g := hc.fourierInv_fourier_eq hg hFg
  funext t
  change TerminalSpectatorTail.transform f t = g t
  let F := fun η => cis (t * η) • f η
  have hChange : (∫ η : ℝ, F (scale * η)) = scale⁻¹ • ∫ η : ℝ, F η := by
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr scale_pos)]
  have hs : Real.sqrt scale * scale⁻¹ = (Real.sqrt scale)⁻¹ := by
    field_simp [scale_pos.ne', (Real.sqrt_pos.mpr scale_pos).ne']
    exact Real.sq_sqrt scale_pos.le
  calc
    TerminalSpectatorTail.transform f t = Real.sqrt scale • (∫ η : ℝ, F (scale * η)) := by
      rw [hChange, smul_smul, hs]
      rfl
    _ = (𝓕⁻ (𝓕 g)) t := by
      rw [Real.fourierInv_eq', ← integral_smul]
      apply integral_congr_ae
      exact ae_of_all _ fun η => by
        change Real.sqrt scale • (cis (t * (scale * η)) • f (scale * η)) =
          Complex.exp ((2 * Real.pi * ⟪η, t⟫_ℝ : ℝ) * Complex.I) • (𝓕 g) η
        have harg : t * (scale * η) = 2 * Real.pi * ⟪η, t⟫_ℝ := by
          rw [Real.inner_apply]
          unfold scale
          ring
        have hPhase : cis (t * (scale * η)) =
            Complex.exp ((2 * Real.pi * ⟪η, t⟫_ℝ : ℝ) * Complex.I) := by
          rw [harg, cis, mul_comm Complex.I]
        rw [hScale, hPhase, smul_comm (Real.sqrt scale)]
    _ = g t := congrFun hInv t

end QG.Scalar.Evaporation.ClockRecoilAge
