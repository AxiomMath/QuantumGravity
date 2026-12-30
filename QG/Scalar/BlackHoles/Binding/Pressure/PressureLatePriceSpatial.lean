import QG.Scalar.BlackHoles.Binding.Pressure.PressureLatePriceTail
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.RecoilTransform
import QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead
import QG.Spectral.Atoms
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Volume V, the added-leg exterior bound for the bare late-price insertion. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open scoped FourierTransform SchwartzMap InnerProductSpace

namespace QG.Scalar.Binding.PressureLatePriceSpatial

open PressureLatePriceJets PressureLatePriceTail
open private collarSchwartz from QG.Scalar.BlackHoles.Binding.Pressure.PressureLatePriceTail
open private scale_one_le from QG.Scalar.BlackHoles.Binding.Pressure.PressureLatePriceJets

variable {b : Radius}

/-- The normalized comoving time kernel for the literal fixed filling collar. -/
def kernel (p : Body.Calibration b) (a : Cell) (τ R : ℝ) (j : ℕ) (v : ℝ) : ℝ → ℂ :=
  comovingKernel a τ (collarProfile fixedFillingCollar p a τ R j v)

private theorem kernel_integrable (p : Body.Calibration b) (a : Cell) (ha : 0 < a.scaleIndex)
    (τ R : ℝ) (hw : relativeWidth p a τ ≤ 1 / 8) (j : ℕ) (v : ℝ) :
    Integrable (kernel p a τ R j v) := by
  have hd : 0 < timeScale a τ := by
    rw [timeScale_eq a ha]
    exact div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le (scale_one_le a ha)) _)
      (by positivity)
  let f := collarSchwartz fixedFillingCollar fixedFillingCollar_support p a ha τ R hw j v
  have hF : Integrable (𝓕 (f : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).integrable
  exact ((integrable_comp_mul_left_iff _ hd.ne').mpr hF).const_mul _

/-- Restore the polynomial price factor after the comoving-time superposition. -/
def latePriceFibre {H : Hilbert} (p : Body.Calibration b) (a : Cell) (τ R : ℝ)
    (j : ℕ) (v : ℝ) (w : ℝ → H.E) : H.E :=
  ((R : ℂ) ^ j) • ∫ t, kernel p a τ R j v t • w t

private theorem norm_integral_exterior {H G : Hilbert}
    {K : ℝ → ℂ} (hK : Integrable K) {w : ℝ → H.E}
    (hw : AEStronglyMeasurable w volume) (P : H.E →L[ℂ] G.E) (hP : ‖P‖ ≤ 1)
    {ρ ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hnear : ∀ t, |t| < ρ → ‖P (w t)‖ ≤ ε)
    (hglobal : ∀ t, ‖w t‖ ≤ M) :
    ‖P (∫ t, K t • w t)‖ ≤
      ε * (∫ t, ‖K t‖) + M * (∫ t in {t : ℝ | ρ ≤ |t|}, ‖K t‖) := by
  let S : Set ℝ := {t | ρ ≤ |t|}
  have hS : MeasurableSet S := (isClosed_le continuous_const continuous_abs).measurableSet
  have hWi : Integrable (fun t => K t • w t) := by
    apply (hK.norm.mul_const M).mono (hK.aestronglyMeasurable.smul hw)
    exact ae_of_all _ fun t => by
      change ‖K t • w t‖ ≤ ‖‖K t‖ * M‖
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hM)]
      exact mul_le_mul_of_nonneg_left (hglobal t) (norm_nonneg _)
  let f : ℝ → ℝ := fun t => ‖K t • P (w t)‖
  have hf : Integrable f := by
    have h := (P.integrable_comp hWi).norm
    simpa only [Function.comp_apply, map_smul] using h
  have hfar : ∀ t, f t ≤ M * ‖K t‖ := by
    intro t
    simp only [f, norm_smul, mul_comm M]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (P.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hP (norm_nonneg _)).trans (by simpa using hglobal t))
  have hclose : ∀ t ∈ Sᶜ, f t ≤ ε * ‖K t‖ := by
    intro t ht
    rw [mem_compl_iff, mem_ofPred_eq, not_le] at ht
    simp only [f, norm_smul, mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hnear t ht) (norm_nonneg _)
  rw [← P.integral_comp_comm hWi]
  calc
    _ ≤ ∫ t, f t := by
      simpa only [Function.comp_apply, map_smul] using
        (norm_integral_le_integral_norm (fun t => P (K t • w t)))
    _ = (∫ t in S, f t) + ∫ t in Sᶜ, f t := (integral_add_compl hS hf).symm
    _ ≤ (∫ t in S, M * ‖K t‖) + (∫ t in Sᶜ, ε * ‖K t‖) := by
      apply add_le_add
      · exact integral_mono hf.integrableOn (hK.norm.const_mul M).integrableOn hfar
      · exact setIntegral_mono_on hf.integrableOn (hK.norm.const_mul ε).integrableOn
          hS.compl hclose
    _ ≤ _ := by
      rw [integral_const_mul, integral_const_mul, add_comm]
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hK.norm (ae_of_all _ fun t => norm_nonneg (K t))) hε) _

/-- One fixed design and target order have a bound uniform in the occupied
cell, the energy price time, the recoil fibre and its whole coefficient vector. -/
theorem fixedCollar_fibre_exterior (p : Body.Calibration b) {A B τ ρ L : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (hτ : 0 < τ) (hτmax : τ ≤ 1 / 2048)
    (hρ : 0 < ρ) (hL : 0 ≤ L) (j N : ℕ) (hj : j ≤ 2) :
    ∃ C ≥ 0, ∀ (a : Cell), 0 < a.scaleIndex → ∀ R > 0,
      a.scale ≤ A * R → R ≤ B * a.scale → relativeWidth p a τ ≤ 1 / 8 →
      ∀ v ∈ Icc (0 : ℝ) 1,
      ∀ {H G : Hilbert} (P : H.E →L[ℂ] G.E), ‖P‖ ≤ 1 →
      ∀ (w : ℝ → H.E), AEStronglyMeasurable w volume → ∀ (M : ℝ), 0 ≤ M →
      (∀ t, ‖w t‖ ≤ M) →
      (∀ t, |t| < ρ → ‖P (w t)‖ ≤ L * R ^ (-((N + j : ℕ) : ℝ)) * M) →
      ‖P (latePriceFibre p a τ R j v w)‖ ≤ C * R ^ (-(N : ℝ)) * M := by
  obtain ⟨D, hD₀, hD⟩ :=
    collarFourier_moment_uniform fixedFillingCollar fixedFillingCollar_support p hA
  obtain ⟨T, hT₀, hT⟩ :=
    compensated_comovingTail fixedFillingCollar fixedFillingCollar_support p
      hA hB hτ hτmax hρ j N hj
  refine ⟨L * D 0 + T, add_nonneg (mul_nonneg hL (hD₀ 0)) hT₀, ?_⟩
  intro a ha R hR hscale hscale' hw v hv H G P hP w hmeas M hM hglobal hnear
  have hfull : (∫ t, ‖kernel p a τ R j v t‖) ≤ D 0 := by
    have hm := hD a ha τ hτmax R hR hscale hw j hj v hv 0
    have he := comovingKernel_tail_eq a ha τ 0 (collarProfile fixedFillingCollar p a τ R j v)
    simp only [mul_zero, abs_nonneg, Set.ofPred_true, Measure.restrict_univ] at he
    unfold kernel
    rw [he]
    simpa only [pow_zero, one_mul] using hm
  have htail : R ^ j * (∫ t in {t : ℝ | ρ ≤ |t|}, ‖kernel p a τ R j v t‖) ≤
      T * R ^ (-(N : ℝ)) := hT a ha R hR hscale hscale' hw v hv
  have hnearC : 0 ≤ L * R ^ (-((N + j : ℕ) : ℝ)) * M :=
    mul_nonneg (mul_nonneg hL (Real.rpow_nonneg hR.le _)) hM
  have hsplit := norm_integral_exterior (kernel_integrable p a ha τ R hw j v)
    hmeas P hP hnearC hM hnear hglobal
  have hrj : R ^ j * R ^ (-((N + j : ℕ) : ℝ)) = R ^ (-(N : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR, Nat.cast_add]
    congr 1
    ring
  rw [latePriceFibre, map_smul, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
  calc
    _ ≤ R ^ j * ((L * R ^ (-((N + j : ℕ) : ℝ)) * M) *
        (∫ t, ‖kernel p a τ R j v t‖) +
        M * (∫ t in {t : ℝ | ρ ≤ |t|}, ‖kernel p a τ R j v t‖)) :=
      mul_le_mul_of_nonneg_left hsplit (by positivity)
    _ ≤ R ^ j * ((L * R ^ (-((N + j : ℕ) : ℝ)) * M) * D 0) +
        M * (T * R ^ (-(N : ℝ))) := by
      rw [mul_add, mul_left_comm (R ^ j) M]
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfull hnearC)
        (by positivity)) (mul_le_mul_of_nonneg_left htail hM)
    _ = (L * D 0 + T) * R ^ (-(N : ℝ)) * M := by
      rw [show R ^ j * (L * R ^ (-((N + j : ℕ) : ℝ)) * M * D 0) =
        L * M * D 0 * (R ^ j * R ^ (-((N + j : ℕ) : ℝ))) from by ring, hrj]
      ring

/-- At occupied scales the physical recoil displacement fits together with
the comoving-time displacement in one fixed spare collar. -/
theorem recoil_time_fits_eventually {B ρ spare : ℝ} (hB : 0 < B) (hρ : ρ < spare) :
    ∀ᶠ R : ℝ in atTop, ∀ a > 0, R ≤ B * a →
      ∀ (X : Space3), ‖X‖ ≤ R ^ (1 / 4 : ℝ) →
      ∀ t : ℝ, |t| ≤ ρ → ‖X‖ / a + |t| ≤ spare := by
  have hd : 0 < spare - ρ := sub_pos.mpr hρ
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (show 0 < (3 / 4 : ℝ) by norm_num)).eventually_ge_atTop
      (B / (spare - ρ))] with R hR hlarge
  intro a ha hscale X hX t ht
  have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hlarge)
    (Real.rpow_nonneg hR.le (1 / 4 : ℝ))
  rw [mul_right_comm, ← Real.rpow_add hR, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num,
    Real.rpow_one] at hmul
  have hquarter : R ^ (1 / 4 : ℝ) ≤ a * (spare - ρ) := by
    apply (mul_le_mul_iff_right₀ hB).mp
    calc
      _ ≤ R * (spare - ρ) := hmul
      _ ≤ (B * a) * (spare - ρ) := mul_le_mul_of_nonneg_right hscale hd.le
      _ = _ := mul_assoc _ _ _
  have htrans := (div_le_iff₀ ha).mpr
    (hX.trans (by simpa only [mul_comm a] using hquarter))
  linarith

/-- The retained exterior field in signed recoil Fourier coordinates. -/
def recoilExteriorField {H G : Hilbert} (p : Body.Calibration b) (a : Cell)
    (τ R : ℝ) (j : ℕ) (v : ℝ) (P : H.E →L[ℂ] G.E) (w : Four → ℝ → H.E) :
    Four → G.E :=
  fun q => if ‖q.2‖ ≤ R ^ (1 / 4 : ℝ) then P (latePriceFibre p a τ R j v (w q)) else 0

/-- Transfer to the original recoil carrier by the canonical signed Lebesgue
Fourier isometry. The short-time hypothesis is on the propagated coherent
added-leg fibre with both displacements inside the same spare collar. -/
theorem fixedCollar_recoil_exterior (p : Body.Calibration b) {A B τ ρ spare L : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (hτ : 0 < τ) (hτmax : τ ≤ 1 / 2048)
    (hρ : 0 < ρ) (hspare : ρ < spare) (hL : 0 ≤ L) (j N : ℕ) (hj : j ≤ 2) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop, ∀ (a : Cell), 0 < a.scaleIndex →
      a.scale ≤ A * R → R ≤ B * a.scale → relativeWidth p a τ ≤ 1 / 8 →
      ∀ v ∈ Icc (0 : ℝ) 1, ∀ {H G J : Hilbert} (P : H.E →L[ℂ] G.E), ‖P‖ ≤ 1 →
      ∀ (u : QG.Canonical.BH.IdleLaw.RecoilSpace J) (w : Four → ℝ → H.E),
      AEStronglyMeasurable (fun z : Four × ℝ => w z.1 z.2) (volume.prod volume) →
      (∀ᵐ q : Four ∂volume, ∀ t, ‖w q t‖ ≤ ‖u q‖) →
      (∀ᵐ q : Four ∂volume, ∀ t, ‖q.2‖ / a.scale + |t| ≤ spare →
        ‖P (w q t)‖ ≤ L * R ^ (-((N + j : ℕ) : ℝ)) * ‖u q‖) →
      ∃ h₂ : MemLp (recoilExteriorField p a τ R j v P w) 2 volume,
        ‖(QG.Scalar.Microscopic.RecoilTransform.canonical G).fourier.symm (h₂.toLp _)‖ ≤
          C * R ^ (-(N : ℝ)) * ‖u‖ := by
  obtain ⟨C, hC₀, hC⟩ := fixedCollar_fibre_exterior p hA hB hτ hτmax hρ hL j N hj
  refine ⟨C, hC₀, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), recoil_time_fits_eventually hB hspare]
    with R hR hfit
  intro a ha hscale hscale' hw v hv H G J P hP u w hmeas hglobal hnear
  let F := recoilExteriorField p a τ R j v P w
  let c := C * R ^ (-(N : ℝ))
  have hc : 0 ≤ c := mul_nonneg hC₀ (Real.rpow_nonneg hR.le _)
  have hbound : ∀ᵐ q : Four ∂volume, ‖F q‖ ≤ c * ‖u q‖ := by
    filter_upwards [hglobal, hnear, hmeas.prodMk_left] with q hq hq' hm
    by_cases hg : ‖q.2‖ ≤ R ^ (1 / 4 : ℝ)
    · rw [show F q = recoilExteriorField p a τ R j v P w q from rfl, recoilExteriorField, ite_eq_left hg]
      exact hC a ha R hR hscale hscale' hw v hv P hP (w q) hm (‖u q‖) (norm_nonneg _) hq
        (fun t ht => hq' t (hfit a.scale (zero_lt_one.trans_le (scale_one_le a ha))
          hscale' q.2 hg t ht.le))
    · rw [show F q = recoilExteriorField p a τ R j v P w q from rfl, recoilExteriorField, ite_eq_right hg, norm_zero]
      exact mul_nonneg hc (norm_nonneg _)
  have hK := kernel_integrable p a ha τ R hw j v
  have hInt : AEStronglyMeasurable (fun q : Four => ∫ t, kernel p a τ R j v t • w q t)
      volume := (hK.aestronglyMeasurable.comp_snd.smul hmeas).integral_prod_right'
  have hF : AEStronglyMeasurable F volume := by
    have hg : MeasurableSet {q : Four | ‖q.2‖ ≤ R ^ (1 / 4 : ℝ)} :=
      measurableSet_le measurable_snd.norm measurable_const
    exact (P.continuous.comp_aestronglyMeasurable (hInt.const_smul ((R : ℂ) ^ j))).indicator
      hg
  have hcu := Lp.coeFn_smul (c : ℂ) u
  have hcmp : ∀ᵐ q : Four ∂volume, ‖F q‖ ≤ ‖((c : ℂ) • u) q‖ := by
    filter_upwards [hbound, hcu] with q hq he
    rw [he, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
    exact hq
  have h₂ : MemLp F 2 volume := (Lp.memLp ((c : ℂ) • u)).mono hF hcmp
  refine ⟨h₂, ?_⟩
  rw [LinearIsometryEquiv.norm_map]
  calc
    _ ≤ ‖(c : ℂ) • u‖ := Lp.norm_le_norm_of_ae_le (by
      filter_upwards [h₂.coeFn_toLp, hcmp] with q hq hq'
      rw [hq]
      exact hq')
    _ = _ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]

private def energyPhase (a : Cell) (τ t ξ : ℝ) : ℂ :=
  Complex.exp (↑(t * a.scale * (fillingWidth a τ * ξ)) * Complex.I)

private theorem norm_energyPhase (a : Cell) (τ t ξ : ℝ) : ‖energyPhase a τ t ξ‖ = 1 := by
  rw [energyPhase, mul_comm]
  exact Complex.norm_exp_I_mul_ofReal _

private theorem integral_energyPhase (p : Body.Calibration b) (a : Cell) (ha : 0 < a.scaleIndex)
    (τ R : ℝ) (hw : relativeWidth p a τ ≤ 1 / 8) (j : ℕ) (v ξ : ℝ) :
    (∫ t, kernel p a τ R j v t * energyPhase a τ t ξ) =
      collarProfile fixedFillingCollar p a τ R j v ξ := by
  simpa only [energyPhase, kernel, mul_comm] using
    (collarProfile_inverse fixedFillingCollar fixedFillingCollar_support p a ha τ R hw j v ξ)

/-- The restored Bochner integral gives the literal price multiplier in
any bounded sector read implementing the centered filling-energy phase. -/
private theorem latePriceFibre_read {H : Hilbert} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ]
    (p : Body.Calibration b) (a : Cell) (ha : 0 < a.scaleIndex) (τ R : ℝ)
    (hR : 0 < R) (hw : relativeWidth p a τ ≤ 1 / 8) (j : ℕ) (v : ℝ)
    (read : H.E →L[ℂ] Lp ℂ 2 μ) (f : Lp ℂ 2 μ)
    (ξ : Ω → ℝ) (hξ : Measurable ξ) (w : ℝ → H.E)
    (hI : Integrable (fun t => kernel p a τ R j v t • w t))
    (hphase : ∀ t, ∀ᵐ k ∂μ, read (w t) k = energyPhase a τ t (ξ k) * f k) :
    ∀ᵐ k ∂μ, read (latePriceFibre p a τ R j v w) k =
      fixedFillingCollar (ξ k) * (scaledPrice p a τ (ξ k) : ℂ) ^ j *
        Complex.exp (-(v : ℂ) * Complex.I * (scaledPrice p a τ (ξ k) : ℂ)) * f k := by
  let K := kernel p a τ R j v
  let F := collarProfile fixedFillingCollar p a τ R j v
  let φ := energyPhase a τ
  have hK : Integrable K := kernel_integrable p a ha τ R hw j v
  have hφ : Measurable (fun z : ℝ × Ω => φ z.1 (ξ z.2)) := by
    dsimp [φ, energyPhase]
    exact Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_fst.mul_const a.scale).mul
          ((hξ.comp measurable_snd).const_mul (fillingWidth a τ)))).mul_const _)
  have hF : Continuous F :=
    (collarSchwartz fixedFillingCollar fixedFillingCollar_support p a ha τ R hw j v).continuous
  have hFb (q : ℝ) : ‖F q‖ ≤ ∫ t, ‖K t‖ := by
    change ‖collarProfile fixedFillingCollar p a τ R j v q‖ ≤ ∫ t, ‖K t‖
    rw [← integral_energyPhase p a ha τ R hw j v q]
    simpa only [norm_mul, norm_energyPhase, mul_one] using
      norm_integral_le_integral_norm (μ := volume)
        (fun t => kernel p a τ R j v t * energyPhase a τ t q)
  let g (k : Ω) : ℂ := F (ξ k) * f k
  have hg : MemLp g 2 μ := by
    apply ((Lp.memLp f).norm.const_mul (∫ t, ‖K t‖)).mono'
      (((hF.measurable.comp hξ).aestronglyMeasurable).mul (Lp.aestronglyMeasurable f))
    exact ae_of_all _ fun k => by
      change ‖F (ξ k) * f k‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hFb (ξ k)) (norm_nonneg _)
  have he : read (∫ t, K t • w t) = hg.toLp g := by
    apply ext_inner_left ℂ
    intro y
    let d (k : Ω) := ⟪y k, f k⟫_ℂ
    let J (t : ℝ) (k : Ω) := (K t * φ t (ξ k)) * d k
    have hd : Integrable d μ := L2.integrable_inner y f
    have hJ : Integrable (Function.uncurry J) (volume.prod μ) := by
      apply (hK.mul_prod hd).mono
        ((hK.aestronglyMeasurable.comp_fst.mul hφ.aestronglyMeasurable).mul
          hd.aestronglyMeasurable.comp_snd)
      exact ae_of_all _ fun z => by
        change ‖(K z.1 * φ z.1 (ξ z.2)) * d z.2‖ ≤ ‖K z.1 * d z.2‖
        simp only [norm_mul, norm_energyPhase, mul_one, φ, le_refl]
    calc
      _ = ∫ t, K t * ⟪y, read (w t)⟫_ℂ := by
        have hs := ((innerSL ℂ y).comp read).integral_comp_comm hI
        simpa only [ContinuousLinearMap.comp_apply, map_smul, innerSL_apply_apply,
          smul_eq_mul, K] using hs.symm
      _ = ∫ t, ∫ k, J t k ∂μ := by
        apply integral_congr_ae (ae_of_all _ fun t => ?_)
        rw [L2.inner_def, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [hphase t] with k hk
        rw [hk]
        change K t * ⟪y k, φ t (ξ k) • f k⟫_ℂ = _
        rw [inner_smul_right, ← mul_assoc]
      _ = ∫ k, (∫ t, J t k) ∂μ := integral_integral_swap hJ
      _ = _ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hg.coeFn_toLp] with k hk
        rw [hk]
        change (∫ t, K t * φ t (ξ k) * d k) = ⟪y k, F (ξ k) • f k⟫_ℂ
        rw [integral_mul_const, integral_energyPhase p a ha τ R hw j v,
          inner_smul_right]
  rw [latePriceFibre, map_smul, he]
  filter_upwards [Lp.coeFn_smul ((R : ℂ) ^ j) (hg.toLp g), hg.coeFn_toLp] with k hk hk'
  rw [hk, Pi.smul_apply, hk', smul_eq_mul]
  change (R : ℂ) ^ j * (F (ξ k) * f k) = _
  rw [← mul_assoc, collarProfile_restore fixedFillingCollar p a τ R hR j v]

open QG.Canonical.ReserveFibre (Occupation occupationMeasure)

private def fillingEnergy (c : Constants) (a : Cell) (q : Occupation) : ℝ :=
  Body.bandSum c q.2.1 (Body.filling a.scale)

/-- The centered filling energy acts on the canonical occupation wave.
The unpropagated vector can already carry the recoil translation. -/
def FillingPropagation {c : Constants} (x : Realized c) (p : Body.Calibration b)
    (a : Cell) (u : x.H.E) (w : ℝ → x.H.E) : Prop :=
  ∀ t, ∀ᵐ q : Occupation ∂occupationMeasure,
    x.F.wave q.1 (w t) q.2.1 q.2.2 =
      Complex.exp (↑(t * a.scale * (fillingEnergy c a q - MovingFilling.target p a)) * Complex.I) *
        x.F.wave q.1 u q.2.1 q.2.2

/-- The all-time bound for the filling propagation on the Fock carrier
follows from its unit-modulus wave law on the full occupation read. -/
theorem FillingPropagation.norm_eq {c : Constants} {x : Realized c}
    {p : Body.Calibration b} {a : Cell} {u : x.H.E} {w : ℝ → x.H.E}
    (h : FillingPropagation x p a u w) (t : ℝ) : ‖w t‖ = ‖u‖ := by
  rw [← (OccupationRead.read x).norm_map (w t), ← (OccupationRead.read x).norm_map u]
  have hf : ∀ᵐ q ∂occupationMeasure, ‖OccupationRead.read x (w t) q‖ =
      ‖OccupationRead.read x u q‖ := by
    filter_upwards [OccupationRead.read_ae x (w t), OccupationRead.read_ae x u, h t]
      with q h₁ h₂ h₃
    rw [h₁, h₂, h₃, norm_mul, mul_comm (_ : ℂ) Complex.I,
      Complex.norm_exp_I_mul_ofReal, one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hf.mono fun _ he => he.le))
    (Lp.norm_le_norm_of_ae_le (hf.mono fun _ he => he.ge))

/-- On the physical occupation measure the superposition is the fixed cutoff times the
unnormalized late insertion at the actual filling band energy. -/
theorem FillingPropagation.latePrice_wave {c : Constants} {x : Realized c}
    {p : Body.Calibration b} {a : Cell} (ha : 0 < a.scaleIndex) {τ R : ℝ} (hR : 0 < R)
    (hw : relativeWidth p a τ ≤ 1 / 8) (j : ℕ) (v : ℝ) {u : x.H.E} {w : ℝ → x.H.E}
    (h : FillingPropagation x p a u w) (hmeas : AEStronglyMeasurable w volume) :
    ∀ᵐ q : Occupation ∂occupationMeasure,
      let D := Body.bandSum c q.2.1 (Body.filling a.scale)
      let F := Body.charge p true (a.scale * D)
      x.F.wave q.1 (latePriceFibre p a τ R j v w) q.2.1 q.2.2 =
        fixedFillingCollar ((D - MovingFilling.target p a) / fillingWidth a τ) *
          (F : ℂ) ^ j * Complex.exp (-(v : ℂ) * Complex.I * (F : ℂ)) *
            x.F.wave q.1 u q.2.1 q.2.2 := by
  let ξ (q : Occupation) := (fillingEnergy c a q - MovingFilling.target p a) / fillingWidth a τ
  have hξ : Measurable ξ := by
    apply Measurable.div_const (Measurable.sub_const ?_ _)
    rw [measurable_iff_comap_le]
    change _ ≤ ⨅ n, MeasurableSpace.map (Sigma.mk n) inferInstance
    refine le_iInf fun n => MeasurableSpace.comap_le_iff_le_map.mp ?_
    rw [MeasurableSpace.comap_comp]
    exact measurable_iff_comap_le.mp
      ((RowTablePrice.measurable_bandSum c (I := Body.filling a.scale) measurableSet_Icc).comp
        measurable_fst)
  have hwidth : fillingWidth a τ ≠ 0 :=
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le (scale_one_le a ha)) _).ne'
  have hcoord (q : Occupation) : fillingWidth a τ * ξ q =
      fillingEnergy c a q - MovingFilling.target p a := by
    dsimp only [ξ]
    field_simp
  have hK := kernel_integrable p a ha τ R hw j v
  have hI : Integrable (fun t => kernel p a τ R j v t • w t) := by
    apply (hK.norm.mul_const ‖u‖).mono (hK.aestronglyMeasurable.smul hmeas)
    exact ae_of_all _ fun t => by
      change ‖kernel p a τ R j v t • w t‖ ≤ ‖‖kernel p a τ R j v t‖ * ‖u‖‖
      rw [norm_smul, h.norm_eq t, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hp (t : ℝ) : ∀ᵐ q ∂occupationMeasure,
      OccupationRead.read x (w t) q = energyPhase a τ t (ξ q) * OccupationRead.read x u q := by
    filter_upwards [OccupationRead.read_ae x (w t), OccupationRead.read_ae x u, h t]
      with q h₁ h₂ h₃
    rw [h₁, h₂, h₃, energyPhase, hcoord]
  have he := latePriceFibre_read p a ha τ R hR hw j v (OccupationRead.read x).toContinuousLinearMap
    (OccupationRead.read x u) ξ hξ w hI hp
  filter_upwards [he, OccupationRead.read_ae x (latePriceFibre p a τ R j v w),
    OccupationRead.read_ae x u] with q heq h₁ h₂
  change OccupationRead.read x (latePriceFibre p a τ R j v w) q = _ at heq
  rw [h₁, h₂, scaledPrice, hcoord, add_sub_cancel] at heq
  exact heq

/-- Add the removed recoil field in the same Hilbert-valued L² norm.
A rapid comparison for the removed field transfers with its own constant. -/
theorem recoil_exterior_with_removed {G : Hilbert}
    (full retained : QG.Canonical.BH.IdleLaw.RecoilSpace G) {bound removed : ℝ}
    (hretained : ‖(QG.Scalar.Microscopic.RecoilTransform.canonical G).fourier.symm retained‖ ≤ bound)
    (hremoved : ‖full - retained‖ ≤ removed) :
    ‖(QG.Scalar.Microscopic.RecoilTransform.canonical G).fourier.symm full‖ ≤ bound + removed := by
  let T := (QG.Scalar.Microscopic.RecoilTransform.canonical G).fourier.symm
  calc
    ‖T full‖ = ‖full‖ := T.norm_map _
    _ = ‖retained + (full - retained)‖ := by rw [add_comm retained, sub_add_cancel]
    _ ≤ ‖retained‖ + ‖full - retained‖ := norm_add_le _ _
    _ ≤ bound + removed := add_le_add ((T.norm_map retained).symm.le.trans hretained) hremoved

open private bandSum_perm from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
open private ae_occupation_iff from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead

private def fillingObservable (c : Constants) (a : Cell) : QG.Boson.ShellObservable ℝ where
  value _ k := Body.bandSum c k (Body.filling a.scale)
  measurable _ := RowTablePrice.measurable_bandSum c measurableSet_Icc
  perm _ π k := bandSum_perm c k _ π

private def fillingPhaseSymbol (p : Body.Calibration b) (a : Cell) (t D : ℝ) : ℂ :=
  Complex.exp (↑(t * a.scale * (D - MovingFilling.target p a)) * Complex.I)

private theorem fillingPhaseSymbol_continuous (p : Body.Calibration b) (a : Cell) :
    Continuous (Function.uncurry (fillingPhaseSymbol p a)) := by
  unfold Function.uncurry fillingPhaseSymbol
  fun_prop

private theorem fillingPhaseSymbol_norm (p : Body.Calibration b) (a : Cell) (t D : ℝ) :
    ‖fillingPhaseSymbol p a t D‖ = 1 := by
  rw [fillingPhaseSymbol, mul_comm]
  exact Complex.norm_exp_I_mul_ofReal _

/-- Centered comoving filling-energy propagation on the ordinary Fock
sectors, defined by the canonical shell spectral resolution. -/
def propagateFilling {c : Constants} (x : Realized c) (p : Body.Calibration b) (a : Cell)
    (t : ℝ) : Op x.H :=
  ((fillingObservable c a).spectral (RowTableSpectrum.sectors x)).bounded
    (fillingPhaseSymbol p a t)

theorem propagateFilling_wave {c : Constants} (x : Realized c) (p : Body.Calibration b)
    (a : Cell) (u : x.H.E) : FillingPropagation x p a u (fun t => propagateFilling x p a t u) := by
  intro t
  have hf : IsBoundedBorel (fillingPhaseSymbol p a t) := by
    exact ⟨((fillingPhaseSymbol_continuous p a).comp
      (continuous_const.prodMk continuous_id)).measurable,
      1, fun D => (fillingPhaseSymbol_norm p a t D).le⟩
  apply ae_occupation_iff.mpr
  intro i
  filter_upwards [(fillingObservable c a).spectral_bounded (RowTableSpectrum.sectors x) hf i.1 u]
    with k hk
  exact congrFun hk i.2

theorem propagateFilling_continuous {c : Constants} (x : Realized c) (p : Body.Calibration b)
    (a : Cell) (u : x.H.E) : Continuous (fun t => propagateFilling x p a t u) := by
  let E := (fillingObservable c a).spectral (RowTableSpectrum.sectors x)
  have h := QG.Spectral.continuousMovingSymbol (A := fun _ : ℝ => E)
    (fun _ => continuous_const) (fillingPhaseSymbol_continuous p a) zero_le_one
      (fun t D => (fillingPhaseSymbol_norm p a t D).le) u
  exact h.comp (continuous_const.prodMk continuous_id : Continuous (fun t : ℝ => ((0 : ℝ), t)))

private theorem propagateFilling_jointContinuous {c : Constants} (x : Realized c)
    (p : Body.Calibration b) (a : Cell) :
    Continuous (fun z : x.H.E × ℝ => propagateFilling x p a z.2 z.1) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, ht⟩ := Metric.continuousAt_iff.mp
    ((propagateFilling_continuous x p a z.1).continuousAt (x := z.2)) (ε / 2) (by positivity)
  refine ⟨min (ε / 2) δ, lt_min (by positivity) hδ, ?_⟩
  intro y hy
  have hy' := max_lt_iff.mp (show max (dist y.1 z.1) (dist y.2 z.2) < min (ε / 2) δ from hy)
  have hx := hy'.1.trans_le (min_le_left _ _)
  have ht' := ht (hy'.2.trans_le (min_le_right _ _))
  calc
    _ ≤ dist (propagateFilling x p a y.2 y.1) (propagateFilling x p a y.2 z.1) +
        dist (propagateFilling x p a y.2 z.1) (propagateFilling x p a z.2 z.1) :=
      dist_triangle _ _ _
    _ = dist y.1 z.1 + dist (propagateFilling x p a y.2 z.1) (propagateFilling x p a z.2 z.1) := by
      rw [dist_eq_norm (propagateFilling x p a y.2 y.1), ← map_sub,
        (propagateFilling_wave x p a (y.1 - z.1)).norm_eq y.2, ← dist_eq_norm]
    _ < ε := by linarith

set_option maxHeartbeats 1200000 in
/-- The retained recoil estimate with the actual Fock filling propagation.
The contractive section embeds the whole translated added-leg coefficient
space. The short-time hypothesis is an operator-norm estimate on that space. -/
theorem addedLeg_recoil_exterior {c : Constants} (x : Realized c) (p : Body.Calibration b)
    {A B τ ρ spare L : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hτ : 0 < τ)
    (hτmax : τ ≤ 1 / 2048) (hρ : 0 < ρ) (hspare : ρ < spare)
    (hL : 0 ≤ L) (j N : ℕ) (hj : j ≤ 2) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop, ∀ (a : Cell), 0 < a.scaleIndex →
      a.scale ≤ A * R → R ≤ B * a.scale → relativeWidth p a τ ≤ 1 / 8 →
      ∀ v ∈ Icc (0 : ℝ) 1, ∀ {G J : Hilbert} (P : x.H.E →L[ℂ] G.E), ‖P‖ ≤ 1 →
      ∀ (S : Four → J.E →L[ℂ] x.H.E), (∀ᵐ q : Four ∂volume, ‖S q‖ ≤ 1) →
      (∀ᵐ q : Four ∂volume, ∀ t, ‖q.2‖ / a.scale + |t| ≤ spare →
        ‖P.comp ((propagateFilling x p a t).comp (S q))‖ ≤
          L * R ^ (-((N + j : ℕ) : ℝ))) →
      ∀ u : QG.Canonical.BH.IdleLaw.RecoilSpace J,
      AEStronglyMeasurable (fun q => S q (u q)) volume →
      ∃ h₂ : MemLp (recoilExteriorField p a τ R j v P
        (fun q t => propagateFilling x p a t (S q (u q)))) 2 volume,
        ‖(QG.Scalar.Microscopic.RecoilTransform.canonical G).fourier.symm (h₂.toLp _)‖ ≤
          C * R ^ (-(N : ℝ)) * ‖u‖ := by
  obtain ⟨C, hC₀, hC⟩ := fixedCollar_recoil_exterior p hA hB hτ hτmax hρ hspare hL j N hj
  refine ⟨C, hC₀, ?_⟩
  filter_upwards [hC] with R hR
  intro a ha hscale hscale' hw v hv G J P hP S hS hnear u hmu
  let w (q : Four) (t : ℝ) := propagateFilling x p a t (S q (u q))
  have hm : AEStronglyMeasurable (fun z : Four × ℝ => w z.1 z.2) (volume.prod volume) :=
    (propagateFilling_jointContinuous x p a).comp_aestronglyMeasurable
      (hmu.comp_fst.prodMk
        (continuous_snd.aestronglyMeasurable : AEStronglyMeasurable
          (Prod.snd : Four × ℝ → ℝ) (volume.prod volume)))
  have hg : ∀ᵐ q : Four ∂volume, ∀ t, ‖w q t‖ ≤ ‖u q‖ := by
    filter_upwards [hS] with q hq
    intro t
    change ‖propagateFilling x p a t (S q (u q))‖ ≤ ‖u q‖
    rw [(propagateFilling_wave x p a (S q (u q))).norm_eq t]
    exact ((S q).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans (by rw [one_mul]))
  have hn : ∀ᵐ q : Four ∂volume, ∀ t, ‖q.2‖ / a.scale + |t| ≤ spare →
      ‖P (w q t)‖ ≤ L * R ^ (-((N + j : ℕ) : ℝ)) * ‖u q‖ := by
    filter_upwards [hnear] with q hq
    intro t ht
    let T := P.comp ((propagateFilling x p a t).comp (S q))
    change ‖T (u q)‖ ≤ _
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right (hq t ht) (norm_nonneg _))
  exact hR a ha hscale hscale' hw v hv (H := x.H) (G := G) (J := J) P hP u w hm hg hn

end QG.Scalar.Binding.PressureLatePriceSpatial
