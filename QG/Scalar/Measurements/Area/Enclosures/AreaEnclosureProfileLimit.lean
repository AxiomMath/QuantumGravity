import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralNorm
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Compact offset profiles persist under convergence of the physical
positive-frequency norm on the real chiral core. -/

noncomputable section

open Filter Function MeasureTheory Set QG.ScalarModel
open scoped ENNReal Topology

namespace QG.Scalar.Laboratory

open private enclosurePhase from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCompactFourier

private abbrev offsetMeasure (a b : ℝ) := (volume : Measure ℝ).restrict (Icc a b)
private abbrev positiveMeasure := (volume : Measure ℝ).restrict (Ioi 0)

private theorem enclosureProfile_norm {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} (u : Lp E 2 μ) :
    ‖u‖ = Real.sqrt (∫ x, ‖u x‖^2 ∂μ) := by
  rw [Lp.norm_def, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
      (Lp.aestronglyMeasurable u), Real.sqrt_eq_rpow]
  norm_num [Real.rpow_natCast]

private theorem compactFourier_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b : ℝ} {q : ℝ → E} (hq : Integrable q (offsetMeasure a b)) (z : ℂ) :
    Integrable (fun x => Complex.exp (enclosurePhase x * z) • q x) (offsetMeasure a b) := by
  let K := fun x : ℝ => Complex.exp (enclosurePhase x * z)
  have hK : Continuous K := by dsimp [K, enclosurePhase]; fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hK.continuousOn
  exact hq.bdd_smul M hK.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => hM x hx)

private theorem compactFourier_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b : ℝ} {f g : ℝ → E} (hf : Integrable f (offsetMeasure a b))
    (hg : Integrable g (offsetMeasure a b)) (z : ℂ) :
    areaEnclosureCompactFourier a b (f - g) z =
      areaEnclosureCompactFourier a b f z - areaEnclosureCompactFourier a b g z := by
  unfold areaEnclosureCompactFourier
  simp only [Pi.sub_apply, smul_sub, integral_sub (compactFourier_integrable hf z)
    (compactFourier_integrable hg z)]

private theorem compactFourier_congr {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {a b : ℝ} {f g : ℝ → E} (h : f =ᵐ[offsetMeasure a b] g) (z : ℂ) :
    areaEnclosureCompactFourier a b f z = areaEnclosureCompactFourier a b g z := by
  unfold areaEnclosureCompactFourier
  congr 1
  apply integral_congr_ae
  exact h.mono fun x hx => congrArg (fun y => Complex.exp (enclosurePhase x * z) • y) hx

private theorem compactFourier_map {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {a b : ℝ} {q : ℝ → E} (hq : Integrable q (offsetMeasure a b))
    (L : E →L[ℂ] F) (z : ℂ) :
    L (areaEnclosureCompactFourier a b q z) =
      areaEnclosureCompactFourier a b (fun x => L (q x)) z := by
  unfold areaEnclosureCompactFourier
  have hL (r : ℝ) (u : E) : L (r • u) = r • L u :=
    (L.restrictScalars ℝ).map_smul r u
  rw [hL, ← L.integral_comp_comm (compactFourier_integrable hq z)]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x => L.map_smul _ _)

/-- Evaluation of the compact Fourier transform is continuous on the
original interval Lebesgue L² space, at every complex parameter. -/
theorem areaEnclosureCompactFourier_tendsto {H : Hilbert} {a b : ℝ} (hab : a ≤ b)
    (z : ℂ) {u : ℕ → Lp H.E 2 (offsetMeasure a b)} {v : Lp H.E 2 (offsetMeasure a b)}
    (h : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => areaEnclosureCompactFourier a b (u n) z) atTop
      (𝓝 (areaEnclosureCompactFourier a b v z)) := by
  let D := max |a| |b|
  have ha : -D ≤ a := by
    have := le_max_left |a| |b|
    have := neg_le_abs a
    linarith
  have hb : b ≤ D := (le_abs_self b).trans (le_max_right _ _)
  let K := (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (b-a) * Real.exp (D * |z.im|)
  have hNorm (n : ℕ) :
      ‖areaEnclosureCompactFourier a b (u n) z - areaEnclosureCompactFourier a b v z‖ ≤
        K * ‖u n-v‖ := by
    rw [← compactFourier_sub ((Lp.memLp _).integrable (by norm_num))
      ((Lp.memLp _).integrable (by norm_num))]
    rw [← compactFourier_congr (Lp.coeFn_sub (u n) v) z]
    have he := areaEnclosureCompactFourier_L2_bound hab ha hb (Lp.memLp (u n-v)) z
    rw [← enclosureProfile_norm] at he
    convert he using 1
    dsimp [K]
    ring
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  have hZero : Tendsto (fun n => K * ‖u n - v‖) atTop (𝓝 0) := by
    simpa only [mul_zero, sub_self, norm_zero] using (h.sub (tendsto_const_nhds (x := v))).norm.const_mul K
  exact squeeze_zero (fun _ => norm_nonneg _) hNorm hZero

private theorem profile_norm_le_chiral {H : Hilbert} (c : Constants) {a b : ℝ} (hab : a ≤ b)
    (J : H.E →ₗᵢ[ℝ] H.E) (hJ : ∀ z : ℂ, ∀ y, J (z • y) = (star z) • J y)
    {q : ℝ → H.E} (hq : StronglyMeasurable q) (h₂ : MemLp q 2 volume)
    (hsupp : support q ⊆ Icc a b) (hReal : ∀ x, J (q x) = q x)
    (v : Lp H.E 2 positiveMeasure)
    (hRead : v =ᵐ[positiveMeasure] areaEnclosureChiral c a b q) :
    ‖(h₂.restrict (s := Icc a b)).toLp q‖ ≤
      (b+2-a) * Real.sqrt (2*Real.pi*c.hbar) * ‖v‖ := by
  have hqInt : Integrable q := by
    have h := (h₂.restrict (s := Icc a b)).integrable (by norm_num)
    exact (integrableOn_iff_integrable_of_support_subset hsupp).mp h
  let C := 2*Real.pi*c.hbar
  have hC : 0 < C := mul_pos (by positivity) c.quantum
  have hNorm : (∫⁻ p, ENNReal.ofReal (‖v p‖^2) ∂positiveMeasure) =
      ENNReal.ofReal (‖v‖^2) := by
    rw [enclosureProfile_norm, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v))
        (ae_of_all _ fun p => sq_nonneg ‖v p‖)]
  have hForm := areaEnclosureChiral_norm c J hJ hReal hq hqInt h₂ hsupp
  change _ = ENNReal.ofReal C⁻¹ * _ at hForm
  have heq : (∫⁻ p, ENNReal.ofReal (‖v p‖^2) ∂positiveMeasure) =
      (∫⁻ p, ENNReal.ofReal (‖areaEnclosureChiral c a b q p‖^2) ∂positiveMeasure) :=
    lintegral_congr_ae (hRead.mono fun _ hp =>
      congrArg (fun y : H.E => ENNReal.ofReal (‖y‖^2)) hp)
  rw [← heq, hNorm] at hForm
  have hEnergy : areaEnclosureFractionalEnergy q =
      ENNReal.ofReal ((Real.sqrt C * ‖v‖)^2) := by
    have hm := congrArg (fun t : ℝ≥0∞ => ENNReal.ofReal C * t) hForm.symm
    rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le, mul_inv_cancel₀ hC.ne',
      ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul hC.le] at hm
    simpa only [mul_pow, Real.sq_sqrt hC.le] using hm
  have hOutside (x) (hx : x ∈ Icc (b+1) (b+2)) : q x = 0 :=
    notMem_support.mp (fun h => by linarith [(hsupp h).2, hx.1])
  obtain ⟨_, hStrip⟩ := areaEnclosureFractionalStrip_L2 hab
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hq hOutside hEnergy.le
  rw [enclosureProfile_norm, mul_assoc]
  convert hStrip using 2
  apply integral_congr_ae
  exact ((h₂.restrict (s := Icc a b)).coeFn_toLp).mono fun _ h => congrArg (fun y : H.E => ‖y‖^2) h

/-- A real chiral L² limit has an actual compact L² profile, with the
same square-root momentum factor and the same bound as on the core.
The real structure persists almost everywhere on the offset interval. -/
theorem areaEnclosureChiral_realProfile_limit {H : Hilbert} (c : Constants)
    {a b : ℝ} (hab : a ≤ b) (J : H.E →ₗᵢ[ℝ] H.E)
    (hJ : ∀ z : ℂ, ∀ y, J (z • y) = (star z) • J y)
    {q : ℕ → ℝ → H.E} (hq : ∀ n, StronglyMeasurable (q n))
    (h₂ : ∀ n, MemLp (q n) 2 volume) (hs : ∀ n, support (q n) ⊆ Icc a b)
    (hReal : ∀ n x, J (q n x) = q n x)
    {u : ℕ → Lp H.E 2 positiveMeasure} {v : Lp H.E 2 positiveMeasure}
    (hu : ∀ n, u n =ᵐ[positiveMeasure] areaEnclosureChiral c a b (q n))
    (hv : Tendsto u atTop (𝓝 v)) :
    ∃ f : Lp H.E 2 (offsetMeasure a b),
      ‖f‖ ≤ (b+2-a) * Real.sqrt (2*Real.pi*c.hbar) * ‖v‖ ∧
      (∀ᵐ x ∂offsetMeasure a b, J (f x) = f x) ∧
      v =ᵐ[positiveMeasure] areaEnclosureChiral c a b f := by
  let f (n : ℕ) := ((h₂ n).restrict (s := Icc a b)).toLp (q n)
  let C := (b+2-a) * Real.sqrt (2*Real.pi*c.hbar)
  have hC : 0 < C := mul_pos (by linarith)
    (Real.sqrt_pos_of_pos (mul_pos (by positivity) c.quantum))
  have hBound (n m : ℕ) : ‖f n - f m‖ ≤ C * ‖u n - u m‖ := by
    have hSupp : support (q n - q m) ⊆ Icc a b := by
      intro x hx
      by_contra hn
      exact hx (sub_eq_zero.mpr
        ((notMem_support.mp (fun h => hn (hs n h))).trans
          (notMem_support.mp (fun h => hn (hs m h))).symm))
    have hRead : u n - u m =ᵐ[positiveMeasure] areaEnclosureChiral c a b (q n - q m) := by
      filter_upwards [Lp.coeFn_sub (u n) (u m), hu n, hu m] with p hp hn hm
      simp only [hp, Pi.sub_apply, hn, hm, areaEnclosureChiral]
      rw [compactFourier_sub (((h₂ n).restrict (s := Icc a b)).integrable (by norm_num))
        (((h₂ m).restrict (s := Icc a b)).integrable (by norm_num)), smul_sub]
    have h := profile_norm_le_chiral c hab J hJ ((hq n).sub (hq m))
      ((h₂ n).sub (h₂ m)) hSupp
      (fun x => by simp only [Pi.sub_apply, map_sub, hReal]) (u n-u m) hRead
    change ‖(((h₂ n).restrict (s := Icc a b)).sub
      ((h₂ m).restrict (s := Icc a b))).toLp (q n - q m)‖ ≤ _ at h
    rwa [MemLp.toLp_sub] at h
  have hCau : CauchySeq f := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq (ε/C) (div_pos hε hC)
    refine ⟨N,fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    exact (hBound n m).trans_lt (by
      rw [← dist_eq_norm]
      calc
        _ < C * (ε/C) := mul_lt_mul_of_pos_left (hN n hn m hm) hC
        _ = _ := by field_simp)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hCau
  refine ⟨g, ?_, ?_, ?_⟩
  · exact le_of_tendsto_of_tendsto hg.norm (hv.norm.const_mul C)
      (Eventually.of_forall fun n => profile_norm_le_chiral c hab J hJ
        (hq n) (h₂ n) (hs n) (hReal n) (u n) (hu n))
  · obtain ⟨φ, hφ, hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
    have hProfile : ∀ᵐ x ∂offsetMeasure a b, ∀ n, f n x = q n x :=
      ae_all_iff.mpr fun n => ((h₂ n).restrict (s := Icc a b)).coeFn_toLp
    filter_upwards [hAE,hProfile] with x hConv hx
    have hEq : (fun n => J (f (φ n) x)) = fun n => f (φ n) x :=
      funext fun n => by rw [hx, hReal]
    exact tendsto_nhds_unique
      ((J.continuous.continuousAt.tendsto.comp hConv).congr fun n => congrFun hEq n) hConv
  · obtain ⟨φ, hφ, hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
    have hRead : ∀ᵐ p ∂positiveMeasure, ∀ n, u n p = areaEnclosureChiral c a b (q n) p :=
      ae_all_iff.mpr hu
    filter_upwards [hAE,hRead] with p hConv hp
    have hFour := areaEnclosureCompactFourier_tendsto hab (p : ℂ) (hg.comp hφ.tendsto_atTop)
    have hImage : Tendsto (fun n => u (φ n) p) atTop
        (𝓝 (areaEnclosureChiral c a b g p)) := by
      apply (hFour.const_smul (Real.sqrt (2*p/c.hbar))).congr
      intro n
      rw [hp, areaEnclosureChiral]
      exact congrArg (fun y : H.E => Real.sqrt (2*p/c.hbar) • y)
        (compactFourier_congr (((h₂ (φ n)).restrict (s := Icc a b)).coeFn_toLp) p)
    exact tendsto_nhds_unique hConv hImage

end QG.Scalar.Laboratory
