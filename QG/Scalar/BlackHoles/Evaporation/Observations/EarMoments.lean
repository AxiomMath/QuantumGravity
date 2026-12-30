import QG.Canonical.BlackHoles.ClockReadings
import QG.Boson.AmpSpace
import QG.Scalar.BlackHoles.Barriers.Apertures.ThermalPointwise
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Simultaneous one-date quadratures and removal of their spectral cutoff. See
`sp:V:hear-cov` and `sp:V:factorial`. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace NNReal

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Boson

private theorem ampLp_finset_sum {ι : Type*} (s : Finset ι) (u : ι → Amp)
    (hu : ∀ i ∈ s, Amplitude (u i)) :
    Amplitude (∑ i ∈ s, u i) ∧ ampLp (∑ i ∈ s, u i) = ∑ i ∈ s, ampLp (u i) := by
  induction s using Finset.induction_on with
  | empty => simp [zero_amplitude]
  | @insert i s hi ih =>
    have h := ih (fun j hj => hu j (Finset.mem_insert_of_mem hj))
    have hi' := hu i (Finset.mem_insert_self i s)
    simp only [Finset.sum_insert hi]
    exact ⟨amplitude_add hi' h.1, (ampLp_add hi' h.1).trans (congrArg (_ + ·) h.2)⟩

private theorem norm_linearAxis_sq {n : ℕ} {g : Fin n → Amp}
    (hg : ∀ j, Amplitude (g j)) (ho : QG.Canonical.EarAccess.orthonormal g)
    (z : Phases n) :
    normAmp (linearAxis g z) ^ 2 = (∑ j, ‖z j‖ ^ 2) / 2 := by
  let u := fun j => ampLp (g j)
  have hu : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro i j
    exact (ampLp_inner (hg i) (hg j)).trans (ho i j)
  obtain ⟨hAmp, hSum⟩ := ampLp_finset_sum Finset.univ (fun j => z j • g j)
    (fun j _ => amplitude_smul (z j) (hg j))
  have he : ampLp (linearAxis g z) =
      ((Real.sqrt 2)⁻¹ : ℝ) • ∑ j, z j • u j := by
    change ampLp ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ∑ j, z j • g j) = _
    rw [ampLp_smul _ hAmp, hSum]
    simp only [ampLp_smul _ (hg _)]
    rfl
  have hv : ‖∑ j, z j • u j‖ ^ 2 = ∑ j, ‖z j‖ ^ 2 := by
    have hInner := hu.inner_sum z z Finset.univ
    apply_fun Complex.re at hInner
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_re, Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow] using hInner
  have hsg : Amplitude (linearAxis g z) :=
    amplitude_smul (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) hAmp
  rw [← ampLp_norm hsg, he, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt (by norm_num), hv]
  ring

/-- The canonical characteristic function agrees with the Gram-based one
on an orthonormal list, for every complex direction at the same date. -/
theorem gramCircular_eq_circular {n : ℕ} {g : Fin n → Amp}
    (hg : ∀ j, Amplitude (g j)) (ho : QG.Canonical.EarAccess.orthonormal g)
    (N : MatrixN n) (z : Phases n) :
    gramCircular g N z = circular N z := by
  unfold gramCircular circular
  rw [norm_linearAxis_sq hg ho]
  congr 1
  ring

/-- The orthonormal thermal test supplies the actual ordinary spectral
moment clause of the canonical ear on the reached column. -/
theorem heardMoments_of_thermal {c : Constants} {x : Realized c} (w : Field x)
    {n : ℕ} {g : Fin n → Amp} (hg : ∀ j, Amplitude (g j))
    (ho : QG.Canonical.EarAccess.orthonormal g) {N : MatrixN n}
    {V : Iso Letters x.H} {k : ℕ} {ε : ℝ} (ht : thermalTest w g N V k ε) :
    ∀ z : Phases n, ‖z‖ ≤ 1 → ∀ v, ‖v‖ = 1 →
      let μ := (w.freeΦ (linearAxis g z)).law (ordinary x (V v))
      Integrable (fun a => a ^ k) μ ∧
        ‖Complex.I ^ k * (∫ a, a ^ k ∂μ) -
          iteratedDeriv k (fun t : ℝ => gramCircular g N (t • z)) 0‖ ≤ ε := by
  intro z hz v hv
  have h : realMoments w true g N (ordinary x (V v)) k ε :=
    (ht true).choose_spec.2.2.1 v hv
  simpa only [detector, ite_true, gramCircular_eq_circular hg ho] using h z hz

private theorem linearAxis_real_smul {n : ℕ} (g : Fin n → Amp) (z : Phases n) (t : ℝ) :
    linearAxis g (t • z) = t • linearAxis g z := by
  have h : (∑ j, (t • z) j • g j) = t • ∑ j, z j • g j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun j _ => smul_assoc t (z j) (g j))
  simpa only [linearAxis, h] using
    (smul_comm ((Real.sqrt 2)⁻¹) t (∑ j, z j • g j))

private theorem normAmp_real_smul {g : Amp} (hg : Amplitude g) (t : ℝ) :
    normAmp (t • g) = |t| * normAmp g := by
  change normAmp ((t : ℂ) • g) = _
  rw [← ampLp_norm (amplitude_smul _ hg), ampLp_smul _ hg, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, ampLp_norm hg]

private theorem linearAxis_valid {n : ℕ} {g : Fin n → Amp}
    (hg : ∀ j, Amplitude (g j)) (z : Phases n) : Amplitude (linearAxis g z) :=
  amplitude_smul (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    (ampLp_finset_sum Finset.univ _ (fun j _ => amplitude_smul (z j) (hg j))).1

/-- The vacuum commutator and the full covariance both enter the variance
of the single real quadrature. The formula allows dependent wave rows. -/
def earVariance {n : ℕ} (g : Fin n → Amp) (N : MatrixN n) (z : Phases n) : ℝ :=
  normAmp (linearAxis g z) ^ 2 + ∑ i, ∑ j, (z i * conj (z j) * N i j).re

private theorem gramCircular_along {n : ℕ} {g : Fin n → Amp} (hg : ∀ j, Amplitude (g j))
    (N : MatrixN n) (z : Phases n) (t : ℝ) :
    gramCircular g N (t • z) = Real.exp (-(earVariance g N z) * t ^ 2 / 2) := by
  have hq : (∑ i, ∑ j, ((t • z) i * conj ((t • z) j) * N i j).re) =
      t ^ 2 * ∑ i, ∑ j, (z i * conj (z j) * N i j).re := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
    rw [show (t : ℂ) * z i * ((t : ℂ) * conj (z j)) * N i j =
      ((t ^ 2 : ℝ) : ℂ) * (z i * conj (z j) * N i j) by push_cast; ring, Complex.re_ofReal_mul]
  have hn : normAmp (linearAxis g (t • z)) ^ 2 = t ^ 2 * normAmp (linearAxis g z) ^ 2 := by
    rw [linearAxis_real_smul, normAmp_real_smul (linearAxis_valid hg z), mul_pow, sq_abs]
  rw [gramCircular, hn, hq, earVariance]
  congr 1
  ring

/-- Exact characteristic function on any direction of the measured list.
The zero-variance case uses the same formula and a point-mass model law. -/
theorem gramCircular_eq_gaussian {n : ℕ} {g : Fin n → Amp} (hg : ∀ j, Amplitude (g j))
    (N : MatrixN n) (z : Phases n) (hVar : 0 ≤ earVariance g N z) (t : ℝ) :
    (gramCircular g N (t • z) : ℂ) =
      charFun (ProbabilityTheory.gaussianReal 0 (earVariance g N z).toNNReal) t := by
  rw [ProbabilityTheory.charFun_gaussianReal, gramCircular_along hg, Complex.ofReal_exp]
  congr 1
  push_cast
  simp only [Real.coe_toNNReal _ hVar, mul_zero, zero_mul, zero_sub]
  ring

/-- Transfer an error against the signed Gaussian moment to the exact
iterated derivative in the canonical ear target. -/
theorem heardMoment_of_gaussian {n : ℕ} {g : Fin n → Amp} (hg : ∀ j, Amplitude (g j))
    (N : MatrixN n) (z : Phases n) (hVar : 0 ≤ earVariance g N z)
    {μ : Measure ℝ} {k : ℕ} {ε : ℝ}
    (h : |(∫ a, a ^ k ∂μ) -
      ∫ a, a ^ k ∂ProbabilityTheory.gaussianReal 0 (earVariance g N z).toNNReal| ≤ ε) :
    ‖Complex.I ^ k * (∫ a, a ^ k ∂μ) -
      iteratedDeriv k (fun t : ℝ => gramCircular g N (t • z)) 0‖ ≤ ε := by
  let ν := ProbabilityTheory.gaussianReal 0 (earVariance g N z).toNNReal
  have he : charFun ν = fun t : ℝ => (gramCircular g N (t • z) : ℂ) :=
    funext (fun t => (gramCircular_eq_gaussian hg N z hVar t).symm)
  have hi : MemLp id (k : ℕ) ν :=
    ProbabilityTheory.memLp_id_gaussianReal (k : ℝ≥0)
  have : IsProbabilityMeasure ν := by
    dsimp only [ν]
    infer_instance
  have hD := iteratedDeriv_charFun_zero hi
  have hs : ContDiff ℝ k (fun t : ℝ => gramCircular g N (t • z)) := by
    simp_rw [gramCircular_along hg]
    fun_prop
  rw [he] at hD
  have hc := Complex.ofRealCLM.iteratedFDeriv_comp_left
    (x := (0 : ℝ)) hs.contDiffAt (i := k) le_rfl
  have hc' : iteratedDeriv k (fun t : ℝ => (gramCircular g N (t • z) : ℂ)) 0 =
      (↑(iteratedDeriv k (fun t : ℝ => gramCircular g N (t • z)) 0 : ℝ) : ℂ) := by
    simpa only [iteratedDeriv, Function.comp_def,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, Complex.ofRealCLM_apply] using
      congrArg (fun A => A (fun _ => 1)) hc
  rw [hc'] at hD
  rw [hD, ← mul_sub, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
    ← Complex.ofReal_sub, Complex.norm_real]
  exact h

/-- A bounded window suffices for comparing signed spectral moments when
one higher absolute moment is controlled on each of the two actual laws. -/
theorem spectralMoment_le_of_window {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {H A B ε : ℝ} (hH : 1 ≤ H) (k : ℕ)
    (hμ : Integrable (fun a : ℝ => |a| ^ (k + 1)) μ)
    (hν : Integrable (fun a : ℝ => |a| ^ (k + 1)) ν)
    (hA : (∫ a, |a| ^ (k + 1) ∂μ) ≤ A)
    (hB : (∫ a, |a| ^ (k + 1) ∂ν) ≤ B)
    (hWindow : |(∫ a in Icc (-H) H, a ^ k ∂μ) -
      ∫ a in Icc (-H) H, a ^ k ∂ν| ≤ ε) :
    Integrable (fun a => a ^ k) μ ∧ Integrable (fun a => a ^ k) ν ∧
      |(∫ a, a ^ k ∂μ) - ∫ a, a ^ k ∂ν| ≤ ε + (A + B) / H := by
  have hHp : 0 < H := zero_lt_one.trans_le hH
  have finitePower (σ : Measure ℝ) [IsFiniteMeasure σ]
      (hm : Integrable (fun a : ℝ => |a| ^ (k + 1)) σ) :
      Integrable (fun a : ℝ => a ^ k) σ := by
    refine (integrable_const (1 : ℝ) |>.add hm).mono' (by fun_prop)
      (Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    by_cases ha : |a| ≤ 1
    · exact (pow_le_one₀ (abs_nonneg _) ha).trans (le_add_of_nonneg_right (by positivity))
    · have ha' := le_of_not_ge ha
      have hm : |a| ^ k ≤ |a| ^ (k + 1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (by positivity) ha'
      exact hm.trans (le_add_of_nonneg_left (by positivity))
  have hm := finitePower μ hμ
  have hn := finitePower ν hν
  have tail (σ : Measure ℝ) [IsFiniteMeasure σ]
      (hk : Integrable (fun a : ℝ => a ^ k) σ)
      (hl : Integrable (fun a : ℝ => |a| ^ (k + 1)) σ) {M : ℝ}
      (hM : (∫ a, |a| ^ (k + 1) ∂σ) ≤ M) :
      |(∫ a, a ^ k ∂σ) - ∫ a in Icc (-H) H, a ^ k ∂σ| ≤ M / H := by
    rw [← integral_add_compl measurableSet_Icc hk, add_sub_cancel_left]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [Real.norm_eq_abs, abs_pow]
    calc
      _ ≤ ∫ a in (Icc (-H) H)ᶜ, |a| ^ (k + 1) / H ∂σ := by
        apply setIntegral_mono_on
        · simpa only [Real.norm_eq_abs, abs_pow] using hk.norm.integrableOn
        · exact (hl.div_const H).integrableOn
        · exact measurableSet_Icc.compl
        · intro a ha
          have habs : H ≤ |a| := le_of_lt (lt_of_not_ge (fun h => ha (abs_le.mp h)))
          apply (le_div_iff₀ hHp).2
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_left habs (by positivity)
      _ ≤ ∫ a, |a| ^ (k + 1) / H ∂σ :=
        setIntegral_le_integral (hl.div_const H) (Eventually.of_forall fun _ => by positivity)
      _ ≤ M / H := by rw [integral_div]; exact div_le_div_of_nonneg_right hM hHp.le
  refine ⟨hm, hn, ?_⟩
  have hμ' := tail μ hm hμ hA
  have hν' := tail ν hn hν hB
  have hsplit : (∫ a, a ^ k ∂μ) - ∫ a, a ^ k ∂ν =
      ((∫ a, a ^ k ∂μ) - ∫ a in Icc (-H) H, a ^ k ∂μ) +
        (((∫ a in Icc (-H) H, a ^ k ∂μ) - ∫ a in Icc (-H) H, a ^ k ∂ν) -
          ((∫ a, a ^ k ∂ν) - ∫ a in Icc (-H) H, a ^ k ∂ν)) := by ring
  rw [hsplit, add_div]
  linarith only [abs_add_le ((∫ a, a ^ k ∂μ) - ∫ a in Icc (-H) H, a ^ k ∂μ)
    (((∫ a in Icc (-H) H, a ^ k ∂μ) - ∫ a in Icc (-H) H, a ^ k ∂ν) -
      ((∫ a, a ^ k ∂ν) - ∫ a in Icc (-H) H, a ^ k ∂ν)),
    abs_sub ((∫ a in Icc (-H) H, a ^ k ∂μ) - ∫ a in Icc (-H) H, a ^ k ∂ν)
      ((∫ a, a ^ k ∂ν) - ∫ a in Icc (-H) H, a ^ k ∂ν), hWindow, hμ', hν']

end QG.Scalar.Evaporation
