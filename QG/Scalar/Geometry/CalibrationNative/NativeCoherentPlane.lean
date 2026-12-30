import QG.Scalar.Geometry.CalibrationNative.NativeCoherentAnalytic
import QG.Scalar.Geometry.CalibrationNative.NativeCountCutoff
import QG.Scalar.Geometry.CalibrationNative.VectorCauchyJets

/-! Complex extensions and number-cutoff leakage on finite coherent test planes. -/

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Geometry.NativeCoherentPlane
open ScalarModel ScalarModel.BH Boson NativeCountCutoff NativeCountJets
open NativeCountLaw NativePoissonTail NativeCoherentAnalytic

private def complexDirs {n : ℕ} (a : Fin n → Amp) : (Fin n → ℂ) →ₗ[ℂ] Amp where
  toFun w := ∑ i, w i • a i
  map_add' w z := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum, smul_smul]

def dirPrice {n : ℕ} (a : Fin n → Amp) : ℝ := ∑ i, normAmp (a i)

private theorem dirPrice_nonneg {n : ℕ} (a : Fin n → Amp) : 0 ≤ dirPrice a :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

private theorem amplitude_sum {ι : Type*} (s : Finset ι) (u : ι → Amp)
    (hu : ∀ i, Amplitude (u i)) : Amplitude (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_amplitude
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact amplitude_add (hu i) ih

private theorem ampLp_sum {ι : Type*} (s : Finset ι) (u : ι → Amp)
    (hu : ∀ i, Amplitude (u i)) : ampLp (∑ i ∈ s, u i) = ∑ i ∈ s, ampLp (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ampLp_add (hu i) (amplitude_sum t u hu), ih]

private theorem dirs_valid {n : ℕ} {a : Fin n → Amp} (ha : ∀ i, Amplitude (a i))
    (w : Fin n → ℂ) : Amplitude (complexDirs a w) :=
  amplitude_sum Finset.univ (fun i => w i • a i) (fun i => amplitude_smul _ (ha i))

private theorem dirs_Lp {n : ℕ} {a : Fin n → Amp} (ha : ∀ i, Amplitude (a i))
    (w : Fin n → ℂ) : ampLp (complexDirs a w) = ∑ i, w i • ampLp (a i) := by
  change ampLp (∑ i, w i • a i) = _
  rw [ampLp_sum _ _ (fun i => amplitude_smul _ (ha i))]
  simp_rw [ampLp_smul _ (ha _)]

private theorem dirs_norm {n : ℕ} {a : Fin n → Amp} (ha : ∀ i, Amplitude (a i))
    (w : Fin n → ℂ) : normAmp (complexDirs a w) ≤ dirPrice a * ‖w‖ := by
  rw [← ampLp_norm (dirs_valid ha w), dirs_Lp ha, dirPrice, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, ampLp_norm (ha i), mul_comm ‖w i‖]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w i) (Real.sqrt_nonneg _)

private def plane {n : ℕ} (f : Amp) (a : Fin n → Amp) (w : Fin n → ℂ) : Amp :=
  f + complexDirs a w

private def conjugate {n : ℕ} (w : Fin n → ℂ) : Fin n → ℂ := fun i => conj (w i)

private def normalPolynomial {n : ℕ} (f : Amp) (a : Fin n → Amp) (w : Fin n → ℂ) : ℂ :=
  pairAmp (plane f a (conjugate w)) (plane f a w)

private theorem plane_valid {n : ℕ} {f : Amp} {a : Fin n → Amp}
    (hf : Amplitude f) (ha : ∀ i, Amplitude (a i)) (w : Fin n → ℂ) :
    Amplitude (plane f a w) := amplitude_add hf (dirs_valid ha w)

private theorem plane_norm {n : ℕ} {f : Amp} {a : Fin n → Amp}
    (hf : Amplitude f) (ha : ∀ i, Amplitude (a i)) (w : Fin n → ℂ) :
    normAmp (plane f a w) ≤ normAmp f + dirPrice a * ‖w‖ := by
  rw [← ampLp_norm (plane_valid hf ha w), plane, ampLp_add hf (dirs_valid ha w)]
  exact (norm_add_le _ _).trans (by
    rw [ampLp_norm hf, ampLp_norm (dirs_valid ha w)]
    exact add_le_add (le_refl _) (dirs_norm ha w))

private theorem analytic_normalPolynomial {n : ℕ} {f : Amp} {a : Fin n → Amp}
    (hf : Amplitude f) (ha : ∀ i, Amplitude (a i)) : AnalyticOnNhd ℂ (normalPolynomial f a) univ := by
  have hExpr (w : Fin n → ℂ) : normalPolynomial f a w =
      ⟪ampLp f, ampLp f⟫_ℂ +
        (∑ i, w i * ⟪ampLp (a i), ampLp f⟫_ℂ) +
        ∑ j, (w j * ⟪ampLp f, ampLp (a j)⟫_ℂ +
          w j * ∑ i, w i * ⟪ampLp (a i), ampLp (a j)⟫_ℂ) := by
    rw [normalPolynomial, ← ampLp_inner (plane_valid hf ha _) (plane_valid hf ha _)]
    simp only [plane, ampLp_add hf (dirs_valid ha _), dirs_Lp ha, inner_add_left,
      inner_add_right, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
      conjugate, starRingEnd_self_apply, mul_add]
  rw [funext hExpr]
  intro p _
  have hProj (i : Fin n) : AnalyticAt ℂ (fun w : Fin n → ℂ => w i) p :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt p
  refine (analyticAt_const.add (Finset.analyticAt_fun_sum _ fun i _ =>
    (hProj i).mul analyticAt_const)).add (Finset.analyticAt_fun_sum _ fun j _ =>
      ((hProj j).mul analyticAt_const).add ((hProj j).mul
        (Finset.analyticAt_fun_sum _ fun i _ => (hProj i).mul analyticAt_const)))

private def realInclusion (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi (fun i => ofRealCLM.comp (ContinuousLinearMap.proj i))

private theorem realInclusion_norm (n : ℕ) (p : Fin n → ℝ) : ‖realInclusion n p‖ ≤ ‖p‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  change ‖(p i : ℂ)‖ ≤ ‖p‖
  rw [Complex.norm_real]
  exact norm_le_pi_norm p i

def complexColumn {H : Hilbert} {h : ℝ} (F : Fock H h) {n : ℕ}
    (f : Amp) (a : Fin n → Amp) (w : Fin n → ℂ) : H.E :=
  Complex.exp (-normalPolynomial f a w / 2) • F.expVec (plane f a w)

def column {H : Hilbert} {h : ℝ} (F : Fock H h) {n : ℕ}
    (f : Amp) (a : Fin n → Amp) (p : Fin n → ℝ) : H.E :=
  F.D (f + ∑ i, p i • a i) F.o

private theorem normalized {H : Hilbert} {h : ℝ} (F : Fock H h)
    {f : Amp} (hf : Amplitude f) :
    F.D f F.o = Complex.exp (-pairAmp f f / 2) • F.expVec f := by
  rw [Fock.o, F.ordinary f 0 hf zero_amplitude, show pairAmp f 0 = 0 by simp [pairAmp],
    sub_zero, add_zero]

private theorem complexColumn_real {H : Hilbert} {h : ℝ} (F : Fock H h)
    {n : ℕ} {f : Amp} {a : Fin n → Amp} (hf : Amplitude f) (ha : ∀ i, Amplitude (a i))
    (p : Fin n → ℝ) : complexColumn F f a (realInclusion n p) = column F f a p := by
  have hConj : conjugate (realInclusion n p) = realInclusion n p := by
    funext i
    exact Complex.conj_ofReal (p i)
  rw [complexColumn, normalPolynomial, hConj, ← normalized F (plane_valid hf ha _)]
  rfl

theorem analytic_complexColumn {H : Hilbert} {h : ℝ} (F : Fock H h)
    {n : ℕ} {f : Amp} {a : Fin n → Amp} (hf : Amplitude f) (ha : ∀ i, Amplitude (a i)) :
    AnalyticOnNhd ℂ (complexColumn F f a) univ := by
  have hE := analytic_expVec_affine (complexDirs a) (dirs_valid ha) (dirPrice_nonneg a)
    (dirs_norm ha) F hf
  intro w hw
  have hQ := analytic_normalPolynomial hf ha w hw
  exact ((hQ.neg.div_const (c := 2)).cexp).smul (hE w hw)

theorem contDiff_column {H : Hilbert} {h : ℝ} (F : Fock H h)
    {n : ℕ} {f : Amp} {a : Fin n → Amp} (hf : Amplitude f) (ha : ∀ i, Amplitude (a i)) (k : ℕ) :
    ContDiff ℝ k (column F f a) := by
  let g := complexColumn F f a
  have hh : ContDiff ℂ k g := (analytic_complexColumn F hf ha).contDiff
  have h := (hh.restrict_scalars (𝕜 := ℝ)).comp (realInclusion n).contDiff
  have hEq : g ∘ realInclusion n = column F f a := funext (complexColumn_real F hf ha)
  exact hEq ▸ h

private theorem conjugate_norm_le {n : ℕ} (w : Fin n → ℂ) : ‖conjugate w‖ ≤ ‖w‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  change ‖conj (w i)‖ ≤ ‖w‖
  rw [Complex.norm_conj]
  exact norm_le_pi_norm w i

private def correction {n : ℕ} (f : Amp) (a : Fin n → Amp) (w : Fin n → ℂ) : ℂ :=
  Complex.exp ((pairAmp (plane f a w) (plane f a w) - normalPolynomial f a w) / 2)

private theorem correction_norm_le {n : ℕ} {f : Amp} {a : Fin n → Amp}
    (hf : Amplitude f) (ha : ∀ i, Amplitude (a i)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (w : Fin n → ℂ) (hw : ‖w‖ ≤ ρ) :
    ‖correction f a w‖ ≤ Real.exp ((dirPrice a * ρ) * (normAmp f + dirPrice a * ρ)) := by
  let g := plane f a w
  let u := plane f a (conjugate w)
  have hg := plane_valid hf ha w
  have hu := plane_valid hf ha (conjugate w)
  have hDiff : ampLp g - ampLp u = ampLp (complexDirs a (w - conjugate w)) := by
    dsimp only [g, u, plane]
    rw [ampLp_add hf (dirs_valid ha _), ampLp_add hf (dirs_valid ha _),
      map_sub, ampLp_sub (dirs_valid ha _) (dirs_valid ha _)]
    abel
  have hAmp : ‖ampLp g - ampLp u‖ ≤ 2 * (dirPrice a * ρ) := by
    rw [hDiff, ampLp_norm (dirs_valid ha _)]
    have hDist := (norm_sub_le w (conjugate w)).trans
      (add_le_add hw ((conjugate_norm_le w).trans hw))
    exact (dirs_norm ha _).trans ((mul_le_mul_of_nonneg_left hDist (dirPrice_nonneg a)).trans_eq (by ring))
  have hgNorm : ‖ampLp g‖ ≤ normAmp f + dirPrice a * ρ := by
    rw [ampLp_norm hg]
    exact (plane_norm hf ha w).trans
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hw (dirPrice_nonneg a)))
  have hQ : pairAmp g g - normalPolynomial f a w = ⟪ampLp g - ampLp u, ampLp g⟫_ℂ := by
    rw [normalPolynomial, inner_sub_left, ampLp_inner hg hg, ampLp_inner hu hg]
  rw [correction, Complex.norm_exp, hQ]
  apply Real.exp_le_exp.mpr
  rw [Complex.div_ofNat_re]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  calc
    _ ≤ ‖⟪ampLp g - ampLp u, ampLp g⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ (2 * (dirPrice a * ρ)) * (normAmp f + dirPrice a * ρ) :=
      (norm_inner_le_norm _ _).trans
        (mul_le_mul hAmp hgNorm (norm_nonneg _) (by positivity [dirPrice_nonneg a]))
    _ = _ := by ring

private theorem complexColumn_eq {H : Hilbert} {h : ℝ} (F : Fock H h)
    {n : ℕ} {f : Amp} {a : Fin n → Amp} (hf : Amplitude f) (ha : ∀ i, Amplitude (a i))
    (w : Fin n → ℂ) :
    complexColumn F f a w = correction f a w • F.D (plane f a w) F.o := by
  rw [normalized F (plane_valid hf ha w), correction, complexColumn, smul_smul,
    ← Complex.exp_add]
  congr 2
  ring

private theorem normalized_norm {H : Hilbert} {h : ℝ} (F : Fock H h) (f : Amp) :
    ‖F.D f F.o‖ = 1 := by
  rw [(F.D f).norm_map]
  have he := congrArg Complex.re (vacuum_unit F)
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.one_re] at he
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using he)

theorem coherent_mean_eq {H : Hilbert} {h : ℝ} (F : Fock H h)
    {f : Amp} (hf : Amplitude f) :
    rawMean F.number (F.D f F.o) = normAmp f ^ 2 := by
  unfold rawMean ScalarModel.firstMoment
  rw [coherent_count_law F hf]
  exact poisson_count_mean (countRate f)

private theorem realJet_of_bound {H : Hilbert} {n : ℕ} {g : (Fin n → ℂ) → H.E}
    (hg : AnalyticOnNhd ℂ g univ) {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hG : ∀ w, ‖w‖ ≤ ρ → ‖g w‖ ≤ M) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (g ∘ realInclusion n) 0‖ ≤ M / (ρ / (k + 1)) ^ k := by
  have hd : 0 < ρ / ((k : ℝ) + 1) := by positivity
  have hx : (k : ℝ) * (ρ / ((k : ℝ) + 1)) ≤ ρ := by
    rw [← mul_div_assoc]
    refine (div_le_iff₀ (by positivity)).mpr ?_
    linarith
  refine (real_iteratedFDeriv_norm_le hg _ (realInclusion_norm n) k 0).trans ?_
  rw [map_zero]
  refine cauchy_iteratedFDeriv_le hg hd hM 0 (fun w hw => hG _ (by simpa using hw)) k 0 ?_
  simpa using hx

/-- Bounds for ordinary and cutoff-leakage vector derivatives on a finite real plane.
The radius is measured in the sup norm of the complex coefficients. -/
theorem plane_jets_le {H : Hilbert} {h : ℝ} (F : Fock H h) (b : Plateau) (j : ℕ)
    {n : ℕ} {f : Amp} {a : Fin n → Amp} (hf : Amplitude f) (ha : ∀ i, Amplitude (a i))
    {r η ρ : ℝ} (hr : 0 < r) (hη : 0 < η) (hρ : 0 < ρ)
    (hMean : (normAmp f + dirPrice a * ρ) ^ 2 ≤ r ^ 2 * (b.edge j - η))
    (hCorr : dirPrice a * ρ * (normAmp f + dirPrice a * ρ) ≤ 1) (k : ℕ) :
    let u := column F f a
    let T := b.window F.number j (r ^ 2)
    ‖iteratedFDeriv ℝ k u 0‖ ≤ Real.exp 1 / (ρ / (k + 1)) ^ k ∧
    ‖iteratedFDeriv ℝ k (fun p => T (u p) - u p) 0‖ ≤
      (Real.exp 1 / (ρ / (k + 1)) ^ k) * Real.exp (-(r ^ 2 * η ^ 2 / (8 * b.edge j))) := by
  let T := b.window F.number j (r ^ 2)
  let g := complexColumn F f a
  let u := column F f a
  let h := fun w => T (g w) - g w
  have hg : AnalyticOnNhd ℂ g univ := analytic_complexColumn F hf ha
  have hh : AnalyticOnNhd ℂ h univ :=
    fun w hw => ((T.analyticAt _).comp (hg w hw)).sub (hg w hw)
  have hReal : g ∘ realInclusion n = u := funext (complexColumn_real F hf ha)
  have hhReal : h ∘ realInclusion n = fun p => T (u p) - u p := by
    funext p
    have hp := congrFun hReal p
    change T (g (realInclusion n p)) - g (realInclusion n p) = _
    rw [show g (realInclusion n p) = u p from hp]
  have hW (w : Fin n → ℂ) (hw : ‖w‖ ≤ ρ) : ‖correction f a w‖ ≤ Real.exp 1 :=
    (correction_norm_le hf ha hρ.le _ hw).trans (Real.exp_le_exp.mpr hCorr)
  change ‖iteratedFDeriv ℝ k u 0‖ ≤ _ ∧
    ‖iteratedFDeriv ℝ k (fun p => T (u p) - u p) 0‖ ≤ _
  constructor
  · rw [← hReal]
    refine realJet_of_bound hg hρ (by positivity) (fun w hw => ?_) k
    change ‖complexColumn F f a w‖ ≤ _
    rw [complexColumn_eq F hf ha, norm_smul, normalized_norm F, mul_one]
    exact hW _ hw
  · rw [← hhReal]
    rw [div_mul_eq_mul_div]
    refine realJet_of_bound hh hρ (by positivity) (fun w hw => ?_) k
    have hcount : rawMean F.number (F.D (plane f a w) F.o) ≤ r ^ 2 * (b.edge j - η) := by
      rw [coherent_mean_eq F (plane_valid hf ha w)]
      refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 2).trans hMean
      exact (plane_norm hf ha w).trans
        (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hw (dirPrice_nonneg a)))
    have hTail := coherent_plateau_leak F b j (plane_valid hf ha w) hr hη hcount
    change ‖T (complexColumn F f a w) - complexColumn F f a w‖ ≤ _
    rw [complexColumn_eq F hf ha, map_smul, ← smul_sub, norm_smul, norm_sub_rev]
    exact mul_le_mul (hW _ hw) hTail (norm_nonneg _) (Real.exp_nonneg _)

end QG.Scalar.Geometry.NativeCoherentPlane
