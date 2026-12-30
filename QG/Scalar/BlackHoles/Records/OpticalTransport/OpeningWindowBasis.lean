import QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningWindowKernel
import QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalTransport
import QG.Scalar.BlackHoles.Records.OpticalTransport.Optics

/-! Smooth canonical opening eigenfunctions on the full threshold space. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀}
local notation "WaveL2" => (ℝ →₂[volume] ℂ)

open private openingSpatial from QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningWindowSpectrum
open private openingProfile openingSpatial_ae from QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningWindowKernel
open private opticalBplusLp opticalBplusLp_norm opticalBplus_memLp from QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalTransport
open private positiveBandSubmodule from QG.Scalar.BlackHoles.Records.OpticalTransport.Optics

private theorem window_congr_ae (L : Route t) (y : ℝ) {f g : Wave}
    (h : f =ᵐ[volume] g) : QG.Canonical.RelayBank.window L y f = QG.Canonical.RelayBank.window L y g := by
  have heq : Bplus (fun k => (L.slit.η k : ℂ) * f k) = Bplus (fun k => (L.slit.η k : ℂ) * g k) := by
    funext x
    unfold Bplus
    congr 1
    apply integral_congr_ae
    filter_upwards [h] with k hk
    rw [hk]
  unfold QG.Canonical.RelayBank.window
  rw [heq]

private theorem slitWeighted_band (L : Route t) {f : Wave} (hf : positiveBand f) :
    positiveBand (fun k => (L.slit.η k : ℂ) * f k) := by
  have hs : tsupport (fun k => (L.slit.η k : ℂ) * f k) ⊆ tsupport f := by
    apply closure_mono
    intro k hk
    change (L.slit.η k : ℂ) * f k ≠ 0 at hk
    exact fun h => hk (by rw [h, mul_zero])
  refine ⟨fun n => ?_, hf.2.1.of_isClosed_subset isClosed_closure hs, hs.trans hf.2.2⟩
  exact (Complex.ofRealCLM.contDiff.comp (L.slit.band.1 n)).mul (hf.1 n)

private theorem openingSpatial_norm_le_positiveBand (L : Route t) (hR : 0 < R) {y : ℝ}
    (hy : y ∈ Icc (1 : ℝ) 4) {f : Wave} (hf : positiveBand f) :
    ‖openingSpatial L y (radialLp hf)‖ ≤ ‖radialLp hf‖ := by
  let g := fun k => (L.slit.η k : ℂ) * f k
  have hg : positiveBand g := slitWeighted_band L hf
  have heq : Bplus (fun k => (L.slit.η k : ℂ) * radialLp hf k) = Bplus g := by
    funext x
    unfold Bplus
    congr 1
    apply integral_congr_ae
    filter_upwards [radialLp_ae hf] with k hk
    rw [hk]
  have h₁ : ‖openingSpatial L y (radialLp hf)‖ ≤ ‖opticalBplusLp hg‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [openingSpatial_ae L hR hy (radialLp hf), (opticalBplus_memLp hg).coeFn_toLp]
      with z hz hG
    change ‖openingSpatial L y (radialLp hf) z‖ ≤ ‖opticalBplusLp hg z‖
    rw [hz, show opticalBplusLp hg z = Bplus g z from hG, openingProfile, heq]
    by_cases h : z ∈ openingDistanceWindow d R y
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, norm_zero]
      exact norm_nonneg _
  rw [opticalBplusLp_norm] at h₁
  refine h₁.trans (Lp.norm_le_norm_of_ae_le ?_)
  filter_upwards [radialLp_ae hf, radialLp_ae hg] with k hk hkg
  rw [hkg, hk]
  change ‖(L.slit.η k : ℂ) * f k‖ ≤ ‖f k‖
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (L.slit.band.2.1 k).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (L.slit.band.2.1 k).2

private theorem openingWindow_eigen_rep (L : Route t) (hR : 0 < R) {y : ℝ}
    (hy : y ∈ Icc (1 : ℝ) 4) {r : ℝ} (hr : 0 < r) {e : WaveL2}
    (he : openingWindowOperator L y e = (r : ℂ) • e) :
    ∃ (f : Wave) (hf : positiveBand f), radialLp hf = e ∧
      QG.Canonical.RelayBank.window L y f =ᵐ[volume] r • f := by
  let g := QG.Canonical.RelayBank.window L y e
  let f : Wave := (r : ℂ)⁻¹ • g
  have hg : positiveBand g := openingWindow_positiveBand L hR y (Lp.memLp e)
  have hf : positiveBand f := positiveBandSubmodule.smul_mem ((r : ℂ)⁻¹) hg
  have h: g =ᵐ[volume] (r : ℂ) • (e : Wave) := by
    have hA := (openingWindowOperator_apply_ae L hR hy e).symm
    rw [he] at hA
    exact hA.trans (Lp.coeFn_smul (r : ℂ) e)
  have hF : f =ᵐ[volume] (e : Wave) := by
    refine ((h.const_smul (r : ℂ)⁻¹)).trans ?_
    have hr₀ : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    rw [smul_smul, inv_mul_cancel₀ hr₀, one_smul]
  refine ⟨f, hf, Lp.ext ((radialLp_ae hf).trans hF), ?_⟩
  rw [window_congr_ae L y hF, ← algebraMap_smul ℂ r]
  exact h.trans (hF.const_smul _).symm

/-- A normalized eigenwave of the exact positive return has eigenvalue
at most one. This uses the literal slit mask and Fourier normalization. -/
theorem openingWindow_eigenvalue_le_one (L : Route t) (hR : 0 < R) {y : ℝ}
    (hy : y ∈ Icc (1 : ℝ) 4) {r : ℝ} (hr : 0 < r) {e : WaveL2}
    (hne : ‖e‖ = 1) (he : openingWindowOperator L y e = (r : ℂ) • e) : r ≤ 1 := by
  obtain ⟨f, hf, hfLp, _⟩ := openingWindow_eigen_rep L hR hy hr he
  have h := openingSpatial_norm_le_positiveBand L hR hy hf
  rw [hfLp, hne] at h
  have hq : (⟪e, openingWindowOperator L y e⟫_ℂ).re = ‖openingSpatial L y e‖ ^ 2 :=
    ((openingSpatial L y).apply_norm_sq_eq_inner_adjoint_right e).symm
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, hne] at hq
  simp only [one_pow, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_one, mul_one, Complex.ofReal_re] at hq
  nlinarith [norm_nonneg (openingSpatial L y e)]

/-- The exact spectral basis prescribed by the canonical opening, as
smooth radial representatives, including its completeness clause. -/
theorem sharpOpening_radialBasis (L : Route t) (hR : 0 < R) {y : ℝ} (hy : y ∈ Icc (1 : ℝ) 4) :
    ∃ (n : ℕ) (f : Fin n → Wave),
      (∀ i j, positiveBand (f i) ∧ waveGram (f i) (f j) = if i = j then 1 else 0) ∧
      (∀ i, ∃ r ∈ Icc (1 / 2 : ℝ) 1, QG.Canonical.RelayBank.window L y (f i) =ᵐ[volume] r • f i) ∧
      ∀ w, MemLp w 2 volume → ∀ r ∈ Icc (1 / 2 : ℝ) 1,
        QG.Canonical.RelayBank.window L y w =ᵐ[volume] r • w →
        ∃ g ∈ Submodule.span ℂ (range f), w =ᵐ[volume] g := by
  obtain ⟨n, e, hOrtho, hEig, hFull, _⟩ := openingWindow_eigenfamily L y
  choose r hr he using hEig
  have hrpos (j : Fin n) : 0 < r j := (by norm_num : (0 : ℝ) < 1 / 2) |>.trans_le (hr j)
  have hRep (j : Fin n) := openingWindow_eigen_rep L hR hy (hrpos j) (he j)
  choose f hf hfe hWin using hRep
  refine ⟨n, f, fun i j => ⟨hf i, ?_⟩, fun i => ⟨r i, ⟨hr i, ?_⟩, hWin i⟩, ?_⟩
  · rw [← radialLp_inner (hf i) (hf j), hfe i, hfe j]
    by_cases hij : i = j
    · subst j
      rw [inner_self_eq_norm_sq_to_K, hOrtho.1 i, ite_eq_left rfl]
      simp
    · rw [hOrtho.2 hij, ite_eq_right hij]
  · exact openingWindow_eigenvalue_le_one L hR hy (hrpos i) (hOrtho.1 i) (he i)
  · intro w hw r hr hWin
    let v := hw.toLp w
    have hv : (v : Wave) =ᵐ[volume] w := hw.coeFn_toLp
    have hEigV : openingWindowOperator L y v = (r : ℂ) • v := by
      apply Lp.ext
      have hA := openingWindowOperator_apply_ae L hR hy v
      rw [window_congr_ae L y hv] at hA
      rw [← algebraMap_smul ℂ r] at hWin
      exact hA.trans (hWin.trans (((Lp.coeFn_smul (r : ℂ) v).trans (hv.const_smul _)).symm))
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hFull v r hr.1 hEigV)
    refine ⟨∑ j, c j • f j, Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j)), ?_⟩
    refine hv.symm.trans ?_
    rw [← hc]
    exact (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun j _ =>
      (Lp.coeFn_smul _ _).trans (by rw [← hfe j]; exact (radialLp_ae (hf j)).const_smul _))

end QG.Scalar.Records
