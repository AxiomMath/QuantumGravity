import QG.Scalar.Fields.Energy.Traces.RegularCoherentIntegral
import QG.Scalar.Geometry.CalibrationNative.NativeGaussianKernel
import QG.Boson.Coordinates
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! Exact compact-symbol anti-Wick quantization on the installed Fock space. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Geometry.NativeAntiWickOperator
open ScalarModel Boson Recognition QG.Scalar.Fields QG.Scalar.Geometry.PriorGaussian NativeGaussianKernel
open private spectatorSpan from QG.Scalar.Fields.Energy.Traces.RegularCoherentProjection

private def phaseEquiv (n : ℕ) : PhaseLabel n ≃ᵐ EuclideanSpace ℂ (Fin n) where
  toFun := complexLabel
  invFun := realLabel
  left_inv z := by funext i; cases i <;> rfl
  right_inv := complexLabel_realLabel
  measurable_toFun := by
    apply (MeasurableEquiv.toLp 2 (Fin n → ℂ)).measurable.comp
    apply Measurable.of_eval
    intro i
    change Measurable (fun z : PhaseLabel n =>
      Complex.measurableEquivRealProd.symm (z (.inl i), z (.inr i)))
    exact Complex.measurableEquivRealProd.symm.measurable.comp
      ((measurable_pi_apply (Sum.inl i : PhaseIndex n)).prodMk
        (measurable_pi_apply (Sum.inr i : PhaseIndex n)))
  measurable_invFun := by
    apply Measurable.of_eval
    intro i
    cases i with
    | inl j => exact Complex.measurable_re.comp (PiLp.continuous_apply 2 _ j).measurable
    | inr j => exact Complex.measurable_im.comp (PiLp.continuous_apply 2 _ j).measurable

private theorem phaseEquiv_preserving (n : ℕ) : MeasurePreserving (phaseEquiv n) := by
  let a : (Fin n → ℂ) → Fin n → ℝ × ℝ := fun z i => Complex.measurableEquivRealProd (z i)
  let b := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  let c := (MeasurableEquiv.sumPiEquivProdPi (fun _ : PhaseIndex n => ℝ)).symm
  have ha : MeasurePreserving a :=
    volume_preserving_pi (fun _ : Fin n => Complex.volume_preserving_equiv_real_prod)
  have hb : MeasurePreserving b := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have hc : MeasurePreserving c :=
    volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : PhaseIndex n => ℝ)
  have he := (complex_volume_preserving_toLp (Fin n)).symm (MeasurableEquiv.toLp 2 _)
  have h := hc.comp (hb.comp (ha.comp he))
  have heq : ⇑(phaseEquiv n).symm =
      c ∘ b ∘ a ∘ (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm := by
    funext z i
    cases i <;> rfl
  have hInv : MeasurePreserving (phaseEquiv n).symm := by
    simpa only [heq, Function.comp_assoc] using h
  simpa only [MeasurableEquiv.symm_symm] using hInv.symm (phaseEquiv n).symm

def sectors {H : Hilbert} {h : ℝ} (F : Fock H h) : Sectors H :=
  ⟨F.wave, F.valid, F.inner, F.full⟩

private theorem expVec_eq {H : Hilbert} {h : ℝ} (F : Fock H h) {f : Amp} (hf : Amplitude f) :
    (sectors F).expVec f = F.expVec f := by
  apply (sectors F).ext
  intro n
  exact ((sectors F).exponential hf n).trans (F.exponential f hf n).symm

variable {H : Hilbert} (F : Fock H 1) (P : DS.Modes)

def operator (s : EuclideanSpace ℂ (Fin P.d) → ℝ)
    (hs : Continuous s) (hc : HasCompactSupport s) : Op H :=
  regularCoherentIntegral (sectors F) P (regularCoherentWeight P 1 s)
    (regularCoherentWeight_integrable P one_ne_zero hs hc)

def coefficients (f : Amp) : EuclideanSpace ℂ (Fin P.d) :=
  WithLp.toLp 2 fun i => pairAmp (P.b i) f

private theorem project_eq_vector (f : Amp) : P.project f = P.vector (coefficients P f) := rfl

private theorem vector_valid (z : EuclideanSpace ℂ (Fin P.d)) : Amplitude (P.vector z) :=
  QG.Scalar.Geometry.DifferenceProof.amplitudeSum Finset.univ
    fun i _ => amplitude_smul (z i) (P.valid i)

private theorem pair_vector_right {f : Amp} (hf : Amplitude f) (z : EuclideanSpace ℂ (Fin P.d)) :
    pairAmp f (P.vector z) = ⟪coefficients P f, z⟫_ℂ := by
  unfold DS.Modes.vector
  rw [QG.Scalar.Geometry.DifferenceProof.pairSumRight _ (fun i _ => amplitude_smul _ (P.valid i)) hf,
    PiLp.inner_apply]
  simp only [pair_smul_right, ← pair_conj (P.b _) f, coefficients, PiLp.toLp_apply,
    RCLike.inner_apply]

private theorem pair_vector_left {f : Amp} (hf : Amplitude f) (z : EuclideanSpace ℂ (Fin P.d)) :
    pairAmp (P.vector z) f = ⟪z, coefficients P f⟫_ℂ := by
  rw [← pair_conj, pair_vector_right P hf, inner_conj_symm]

def kernel (f g : Amp) (z : EuclideanSpace ℂ (Fin P.d)) : ℂ :=
  Complex.exp (pairAmp f (P.vector z) + pairAmp (P.vector z) g - (‖z‖ ^ 2 : ℝ))

private theorem kernel_integrable {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    Integrable (kernel P f g) := by
  convert (gaussian_reproducing (coefficients P f) (coefficients P g)).1 using 1
  funext z
  simp only [kernel, pair_vector_right P hf, pair_vector_left P hg]
  congr 1
  ring

private theorem kernel_continuous {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    Continuous (kernel P f g) := by
  change Continuous (fun z : EuclideanSpace ℂ (Fin P.d) =>
    Complex.exp (pairAmp f (P.vector z) + pairAmp (P.vector z) g - (‖z‖ ^ 2 : ℝ)))
  simp_rw [pair_vector_right P hf, pair_vector_left P hg]
  fun_prop

private theorem weighted_kernel_integrable (s : EuclideanSpace ℂ (Fin P.d) → ℝ)
    (hs : Continuous s) (hc : HasCompactSupport s) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    Integrable (fun z => (s z : ℂ) * kernel P f g z / (Real.pi : ℂ) ^ P.d) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact ((Complex.continuous_ofReal.comp hs).mul (kernel_continuous P hf hg)).div_const _
  · simp only [div_eq_mul_inv]
    exact ((hc.comp_left Complex.ofReal_zero).mul_right (f' := kernel P f g)).mul_right
      (f' := fun _ => ((Real.pi : ℂ) ^ P.d)⁻¹)

/-- Exact entries on the original coherent vectors and the DS Lebesgue normalization. -/
theorem exact_entries (s : EuclideanSpace ℂ (Fin P.d) → ℝ)
    (hs : Continuous s) (hc : HasCompactSupport s) (symbol : Amp → ℝ)
    (hSymbol : ∀ z, symbol (P.vector z) = s z) :
    DS.antiWick F P symbol (operator F P s hs hc) := by
  refine ⟨regularCoherentIntegral_selfAdjoint _ _ _, ?_⟩
  intro f g hf hg
  simp only [hSymbol]
  refine ⟨weighted_kernel_integrable P s hs hc hf hg, ?_⟩
  rw [← expVec_eq F hf, ← expVec_eq F hg]
  unfold operator
  rw [regularCoherentIntegral_entry _ _ _ hf hg]
  have hM := phaseEquiv_preserving P.d
  have hI : (∫ z : PhaseLabel P.d, regularCoherentWeight P 1 s z •
      (Complex.exp (pairAmp f (g - P.project g)) * kernel P f g (complexLabel z))) =
      ∫ z : EuclideanSpace ℂ (Fin P.d), (s z / Real.pi ^ P.d) •
        (Complex.exp (pairAmp f (g - P.project g)) * kernel P f g z) := by
    rw [← hM.integral_comp (phaseEquiv P.d).measurableEmbedding]
    simp only [regularCoherentWeight, inv_one, one_smul]
    rfl
  change (∫ z : PhaseLabel P.d, regularCoherentWeight P 1 s z •
      (Complex.exp (pairAmp f (g - P.project g)) * kernel P f g (complexLabel z))) = _
  rw [hI, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [kernel, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow]
  ring

theorem operator_norm_le_l1 (s : EuclideanSpace ℂ (Fin P.d) → ℝ)
    (hs : Continuous s) (hc : HasCompactSupport s) :
    ‖operator F P s hs hc‖ ≤ ∫ z, ‖s z / Real.pi ^ P.d‖ := by
  unfold operator
  refine (regularCoherentIntegral_norm_le_l1 _ _ _).trans_eq ?_
  rw [← (phaseEquiv_preserving P.d).integral_comp (phaseEquiv P.d).measurableEmbedding]
  simp only [regularCoherentWeight, inv_one, one_smul]
  rfl

private theorem operator_pair {s : EuclideanSpace ℂ (Fin P.d) → ℝ}
    (hs : Continuous s) (hc : HasCompactSupport s) (u v : H.E) :
    ⟪u, operator F P s hs hc v⟫_ℂ =
      ∫ z, (s z / Real.pi ^ P.d) • ⟪u, regularCoherentProjection (sectors F) P z v⟫_ℂ := by
  unfold operator
  rw [regularCoherentIntegral_pair, ← (phaseEquiv_preserving P.d).integral_comp
    (phaseEquiv P.d).measurableEmbedding]
  simp only [regularCoherentWeight, inv_one, one_smul]
  rfl

private theorem kernel_integral {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    (∫ z, kernel P f g z) =
      (Real.pi : ℂ) ^ P.d * Complex.exp ⟪coefficients P f, coefficients P g⟫_ℂ := by
  have hEq : kernel P f g = fun z =>
      Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) +
        ⟪coefficients P f,z⟫_ℂ + ⟪z,coefficients P g⟫_ℂ) := by
    funext z
    simp only [kernel, pair_vector_right P hf, pair_vector_left P hg]
    congr 1
    ring
  rw [hEq]
  simpa only [Fintype.card_fin] using (gaussian_reproducing (coefficients P f) (coefficients P g)).2

private def expSpan : Submodule ℂ H.E :=
  Submodule.span ℂ (F.expVec '' {f | Amplitude f})

private def resolution (u v : H.E) : Prop :=
  let g := fun z => ⟪u, regularCoherentProjection (sectors F) P z v⟫_ℂ
  Integrable g ∧ (∫ z, g z) = (Real.pi : ℂ) ^ P.d * ⟪u,v⟫_ℂ

private theorem resolution_pair {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    resolution F P (F.expVec f) (F.expVec g) := by
  have hPair :
      (fun z => ⟪F.expVec f, regularCoherentProjection (sectors F) P z (F.expVec g)⟫_ℂ) =
      fun z => Complex.exp (pairAmp f (g - P.project g)) * kernel P f g z := by
    funext z
    rw [← expVec_eq F hf, ← expVec_eq F hg, regularCoherentProjection_entry _ _ _ hf hg]
    rfl
  unfold resolution
  rw [hPair]
  refine ⟨(kernel_integrable P hf hg).const_mul _, ?_⟩
  have hProj : Amplitude (P.project g) := project_eq_vector P g ▸ vector_valid P (coefficients P g)
  have hSum : pairAmp f (g - P.project g) + ⟪coefficients P f, coefficients P g⟫_ℂ =
      pairAmp f g := by
    rw [← pair_vector_right P hf, ← project_eq_vector,
      ← pair_add_right (amplitude_sub hg hProj) hProj hf, sub_add_cancel]
  rw [integral_const_mul, kernel_integral P hf hg, ← expVec_eq F hf, ← expVec_eq F hg,
    (sectors F).coherent_pair hf hg, mul_left_comm, ← Complex.exp_add, hSum]

private theorem resolution_span (u v : H.E) (hu : u ∈ expSpan F) (hv : v ∈ expSpan F) :
    resolution F P u v := by
  refine Submodule.span_induction (p := fun u _ => resolution F P u v)
    (fun u hu => ?_) (by simp [resolution]) (fun u w _ _ h₁ h₂ => ?_)
    (fun a u _ h => ?_) hu
  · obtain ⟨f, hf, rfl⟩ := hu
    refine Submodule.span_induction (p := fun v _ => resolution F P (F.expVec f) v)
      (fun v hv => ?_) (by simp [resolution]) (fun v w _ _ h₁ h₂ => ?_)
      (fun a v _ h => ?_) hv
    · obtain ⟨g, hg, rfl⟩ := hv
      exact resolution_pair F P hf hg
    · unfold resolution at *
      simp only [map_add, inner_add_right]
      exact ⟨h₁.1.add h₂.1, by rw [integral_add h₁.1 h₂.1, h₁.2, h₂.2, mul_add]⟩
    · unfold resolution at *
      simp only [map_smul, inner_smul_right]
      exact ⟨h.1.const_mul a, by rw [integral_const_mul, h.2, mul_left_comm]⟩
  · unfold resolution at *
    simp only [inner_add_left]
    exact ⟨h₁.1.add h₂.1, by rw [integral_add h₁.1 h₂.1, h₁.2, h₂.2, mul_add]⟩
  · unfold resolution at *
    simp only [inner_smul_left]
    exact ⟨h.1.const_mul _, by rw [integral_const_mul, h.2, mul_left_comm]⟩

private theorem projection_idem (z : EuclideanSpace ℂ (Fin P.d)) (u : H.E) :
    regularCoherentProjection (sectors F) P z (regularCoherentProjection (sectors F) P z u) =
      regularCoherentProjection (sectors F) P z u := by
  let D := (sectors F).displacement (P.vector z)
  let V := (spectatorSpan (sectors F) P).topologicalClosure
  have hD : (unitaryOp D).adjoint = unitaryOp D.symm := D.adjoint_eq_symm
  have h (w : H.E) : regularCoherentProjection (sectors F) P z w =
      D (V.starProjection (D.symm w)) := by
    change D (V.starProjection ((unitaryOp D).adjoint w)) = _
    rw [hD]
    rfl
  rw [h u, h, D.symm_apply_apply]
  congr 1
  exact DFunLike.congr_fun V.isIdempotentElem_starProjection _

private theorem projection_diag (z : EuclideanSpace ℂ (Fin P.d)) (u : H.E) :
    ⟪u, regularCoherentProjection (sectors F) P z u⟫_ℂ =
      (‖regularCoherentProjection (sectors F) P z u‖ ^ 2 : ℝ) := by
  let T := regularCoherentProjection (sectors F) P z
  have hT : T.adjoint = T := (regularCoherentProjection_selfAdjoint (sectors F) P z).adjoint_eq
  rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K]
  change ⟪u, T u⟫_ℂ = ⟪T u, T u⟫_ℂ
  rw [← T.adjoint_inner_right, hT, projection_idem F P]

private theorem diag_integral (u : H.E) (hu : u ∈ expSpan F) :
    (Integrable (fun z => ‖regularCoherentProjection (sectors F) P z u‖ ^ 2)) ∧
    (∫ z, ‖regularCoherentProjection (sectors F) P z u‖ ^ 2) = Real.pi ^ P.d * ‖u‖ ^ 2 := by
  obtain ⟨hi, he⟩ := resolution_span F P u u hu hu
  simp only [projection_diag F P, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow] at hi he
  exact ⟨by simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hi.re, by exact_mod_cast he⟩

private theorem diagonal_le {s : EuclideanSpace ℂ (Fin P.d) → ℝ}
    (hs : Continuous s) (hc : HasCompactSupport s) {C : ℝ}
    (hS : ∀ z, |s z| ≤ C) (u : H.E) (hu : u ∈ expSpan F) :
    ‖⟪u, operator F P s hs hc u⟫_ℂ‖ ≤ C * ‖u‖ ^ 2 := by
  let k : ℝ := Real.pi ^ P.d
  have hk : 0 < k := by dsimp only [k]; positivity
  rw [operator_pair F P hs hc]
  simp_rw [projection_diag F P]
  let p := fun z => ‖regularCoherentProjection (sectors F) P z u‖ ^ 2
  have hp := diag_integral F P u hu
  change ‖∫ z, (s z / k) • (p z : ℂ)‖ ≤ _
  calc
    _ ≤ ∫ z, ‖(s z / k) • (p z : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (C / k) * p z := by
      apply integral_mono_of_nonneg (Eventually.of_forall (fun z => norm_nonneg _))
        (hp.1.const_mul _)
      refine Eventually.of_forall fun z => ?_
      change ‖(s z / k) • (p z : ℂ)‖ ≤ (C / k) * p z
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hk, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hS z) hk.le) (sq_nonneg _)
    _ = _ := by
      rw [integral_const_mul, hp.2]
      change C / k * (k * ‖u‖ ^ 2) = _
      field_simp

/-- The exact compact-symbol quantization is contractive in the symbol's
supremum norm. The resolution is proved with Lebesgue measure on the actual mesh
and holds first on the dense coherent span of the original Fock space. -/
theorem operator_norm_le_sup {s : EuclideanSpace ℂ (Fin P.d) → ℝ}
    (hs : Continuous s) (hc : HasCompactSupport s) {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ z, |s z| ≤ C) : ‖operator F P s hs hc‖ ≤ C := by
  let M := operator F P s hs hc
  have hAdj : IsSelfAdjoint M := regularCoherentIntegral_selfAdjoint _ _ _
  have hClosed : IsClosed {u : H.E | ‖⟪u, M u⟫_ℂ‖ ≤ C * ‖u‖ ^ 2} := by
    exact isClosed_le ((continuous_id.inner M.continuous).norm) (by fun_prop)
  have hAll (u : H.E) : ‖⟪u, M u⟫_ℂ‖ ≤ C * ‖u‖ ^ 2 := by
    have hd : Dense (expSpan F : Set H.E) := F.total
    exact hClosed.closure_subset_iff.mpr (fun u hu => diagonal_le F P hs hc hS u hu)
      (hd u)
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient M hAdj.isSymmetric]
  apply ciSup_le
  intro u
  dsimp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
  rw [abs_div, abs_sq]
  by_cases hU : ‖u‖ = 0
  · simpa [hU] using hC
  · have hp : 0 < ‖u‖ ^ 2 := sq_pos_of_ne_zero hU
    apply (div_le_iff₀ hp).mpr
    change |(⟪M u, u⟫_ℂ).re| ≤ _
    rw [← inner_conj_symm (M u) u, Complex.conj_re]
    exact (Complex.abs_re_le_norm _).trans (hAll u)

/-- An existence form with the same operator in the entry and norm conclusions. -/
theorem exists_with_norm (s : EuclideanSpace ℂ (Fin P.d) → ℝ)
    (hs : Continuous s) (hc : HasCompactSupport s) (symbol : Amp → ℝ)
    (hSymbol : ∀ z, symbol (P.vector z) = s z) {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ z, |s z| ≤ C) :
    ∃ M : Op H, DS.antiWick F P symbol M ∧ ‖M‖ ≤ C :=
  ⟨operator F P s hs hc, exact_entries F P s hs hc symbol hSymbol,
    operator_norm_le_sup F P hs hc hC hS⟩

private theorem coefficients_vector (z : EuclideanSpace ℂ (Fin P.d)) :
    coefficients P (P.vector z) = z := by
  ext i
  change pairAmp (P.b i) (P.vector z) = z i
  unfold DS.Modes.vector
  rw [QG.Scalar.Geometry.DifferenceProof.pairSumRight _ (fun j _ => amplitude_smul _ (P.valid j)) (P.valid i)]
  simp [pair_smul_right, P.ortho, mul_ite]

/-- The version in the scaled symbol coordinates used by the Gaussian jet comparison.
Its bound is by the supremum of the original symbol, independently of scale. -/
theorem exists_scaled (s : EuclideanSpace ℂ (Fin P.d) → ℝ)
    (hs : Continuous s) (hc : HasCompactSupport s) {ε : ℝ} (hε : ε ≠ 0)
    {C : ℝ} (hC : 0 ≤ C) (hS : ∀ z, |s z| ≤ C) :
    ∃ M : Op H, DS.antiWick F P (fun w => s (ε • coefficients P w)) M ∧ ‖M‖ ≤ C := by
  let u : EuclideanSpace ℂ (Fin P.d) ≃ₜ EuclideanSpace ℂ (Fin P.d) :=
    Homeomorph.smulOfNeZero ε hε
  have hSu : Continuous (s ∘ u) := hs.comp u.continuous
  have hCu : HasCompactSupport (s ∘ u) := hc.comp_homeomorph u
  refine exists_with_norm F P (s ∘ u) hSu hCu _ (fun z => ?_) hC (fun z => hS (u z))
  change s (ε • coefficients P (P.vector z)) = s (ε • z)
  rw [coefficients_vector]

end QG.Scalar.Geometry.NativeAntiWickOperator
