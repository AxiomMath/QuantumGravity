import QG.Scalar.BlackHoles.Records.Outgoing.PhysicalRecord
import QG.Scalar.BlackHoles.Records.Outgoing.ClockRay
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Isometric Fourier realization of the installed dial and its physical environment. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate ENNReal
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Recognition Witness
open Canonical.BH.Driven
open Canonical.GuideOffset (Window)

variable {R : ℝ}

/-- A positive-phase mode on a single period. In offset coordinates `ρ`, the
physical phase is evaluated at `ρ + shift`. Outside this period the mode is zero. -/
def dialFourierMode (ξ : Dial R) (center shift : ℝ) (j : Fin (dimension R ξ.T)) : ℝ → ℂ :=
  (Ioc (center - ξ.T / 2) (center + ξ.T / 2)).indicator fun ρ =>
    (Real.sqrt ξ.T : ℂ)⁻¹ * cis (modePrice ξ.T j.val * (ρ + shift))

private theorem dialFourierMode_memLp (ξ : Dial R) (center shift : ℝ)
    (j : Fin (dimension R ξ.T)) : MemLp (dialFourierMode ξ center shift j) 2 volume := by
  let a := center - ξ.T / 2
  let b := center + ξ.T / 2
  change MemLp ((Ioc a b).indicator _) 2 volume
  apply (memLp_indicator_iff_restrict (μ := volume)
    (measurableSet_Ioc (a := a) (b := b)).nullMeasurableSet).mpr
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc a b)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  refine MemLp.of_bound ?_ ‖(Real.sqrt ξ.T : ℂ)⁻¹‖ (ae_of_all _ fun ρ => ?_)
  · exact (show Continuous (fun ρ : ℝ =>
      (Real.sqrt ξ.T : ℂ)⁻¹ * cis (modePrice ξ.T j.val * (ρ + shift))) by
        unfold cis
        fun_prop).aestronglyMeasurable
  · rw [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, mul_one]

/-- The zero-extended mode with Lebesgue normalization, as a Bochner vector. -/
def dialFourierModeL2 (ξ : Dial R) (center shift : ℝ) (j : Fin (dimension R ξ.T)) :
    (ClockL2 (.mk ℂ)).E :=
  (dialFourierMode_memLp ξ center shift j).toLp _

theorem dialFourierModeL2_ae (ξ : Dial R) (center shift : ℝ) (j : Fin (dimension R ξ.T)) :
    (dialFourierModeL2 ξ center shift j : ℝ → ℂ) =ᵐ[volume] dialFourierMode ξ center shift j :=
  (dialFourierMode_memLp ξ center shift j).coeFn_toLp

private theorem dial_period_integral (ξ : Dial R) (center shift : ℝ)
    (i j : Fin (dimension R ξ.T)) :
    let freq : ℂ := Complex.I * ((modePrice ξ.T j.val - modePrice ξ.T i.val : ℝ) : ℂ)
    (∫ ρ in center - ξ.T / 2..center + ξ.T / 2, Complex.exp (freq * (ρ + shift : ℝ))) =
      if i = j then (ξ.T : ℂ) else 0 := by
  dsimp only
  set freq : ℂ := Complex.I * ((modePrice ξ.T j.val - modePrice ξ.T i.val : ℝ) : ℂ) with hfreq
  let a := center - ξ.T / 2
  let b := center + ξ.T / 2
  have hlen : b - a = ξ.T := by dsimp [a, b]; ring
  change (∫ ρ in a..b, Complex.exp (freq * (ρ + shift : ℝ))) = _
  by_cases hij : i = j
  · subst j
    simp only [hfreq, sub_self, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, ite_true,
      intervalIntegral.integral_const, hlen, Complex.real_smul, mul_one]
  have hT : ξ.T ≠ 0 := ξ.pos.ne'
  have hcast : (ξ.T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hn : (j.val : ℤ) - (i.val : ℤ) ≠ 0 := by
    intro hz
    apply hij
    apply Fin.ext
    have hn' := (sub_eq_zero.mp hz).symm
    exact_mod_cast hn'
  have hfreqT : freq * ξ.T = (((j.val : ℤ) - (i.val : ℤ) : ℤ) : ℂ) *
      (2 * Real.pi * Complex.I) := by
    rw [hfreq]
    push_cast [modePrice]
    field_simp
  have hne : freq ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hfreqT
    exact (mul_ne_zero (Int.cast_ne_zero.mpr hn)
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero)) hfreqT.symm
  have hper : Complex.exp (freq * ξ.T) = 1 := by
    rw [hfreqT, Complex.exp_int_mul_two_pi_mul_I]
  have hab : freq * (b : ℂ) = freq * (a : ℂ) + freq * ξ.T := by
    have ha' : b = a + ξ.T := by linarith
    rw [ha', Complex.ofReal_add, mul_add]
  have he (ρ : ℝ) :
      Complex.exp (freq * (ρ + shift : ℝ)) = Complex.exp (freq * ρ) * Complex.exp (freq * shift) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  simp_rw [he]
  rw [intervalIntegral.integral_mul_const, integral_exp_mul_complex hne, hab,
    Complex.exp_add, hper, mul_one, sub_self, zero_div, zero_mul, ite_eq_right hij]

/-- The actual finite dial modes are orthonormal in Lebesgue `L²` for every
choice of period center and coordinate offset. -/
theorem dialFourierMode_orthonormal (ξ : Dial R) (center shift : ℝ) :
    Orthonormal ℂ (dialFourierModeL2 ξ center shift) := by
  rw [orthonormal_iff_ite]
  intro i j
  let a := center - ξ.T / 2
  let b := center + ξ.T / 2
  let freq : ℂ := Complex.I * ((modePrice ξ.T j.val - modePrice ξ.T i.val : ℝ) : ℂ)
  have hab : a ≤ b := by dsimp [a, b]; linarith [ξ.pos]
  let hf (k : Fin (dimension R ξ.T)) (q : ℝ) :=
    (Real.sqrt ξ.T : ℂ)⁻¹ * cis (modePrice ξ.T k.val * (q + shift))
  have ht : (Real.sqrt ξ.T : ℂ) ^ 2 = (ξ.T : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt ξ.pos.le]
  have hphase (q : ℝ) : ⟪hf i q, hf j q⟫_ℂ =
      (ξ.T : ℂ)⁻¹ * Complex.exp (freq * (q + shift : ℝ)) := by
    have hc (A B : ℝ) : Complex.exp (-Complex.I * (A : ℂ)) *
        Complex.exp (Complex.I * (B : ℂ)) = Complex.exp (Complex.I * (B - A : ℝ)) := by
      rw [← Complex.exp_add, Complex.ofReal_sub]
      congr 1
      ring
    calc
      _ = (((Real.sqrt ξ.T : ℂ) ^ 2)⁻¹) *
          (Complex.exp (-Complex.I * ((modePrice ξ.T i.val * (q + shift) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((modePrice ξ.T j.val * (q + shift) : ℝ) : ℂ))) := by
        simp only [hf, RCLike.inner_apply', cis, map_mul, map_inv₀,
          ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
        ring
      _ = _ := by
        rw [ht, hc]
        dsimp only [freq]
        push_cast
        congr 2
        ring
  rw [L2.inner_def]
  have hi (q : ℝ) : ⟪dialFourierMode ξ center shift i q, dialFourierMode ξ center shift j q⟫_ℂ =
      (Ioc a b).indicator (fun q => (ξ.T : ℂ)⁻¹ * Complex.exp (freq * (q + shift : ℝ))) q := by
    change ⟪(Ioc a b).indicator (hf i) q, (Ioc a b).indicator (hf j) q⟫_ℂ = _
    by_cases hq : q ∈ Ioc a b
    · simpa only [indicator_of_mem hq] using hphase q
    · simp only [indicator_of_notMem hq, inner_zero_left]
  calc
    _ = ∫ q, (Ioc a b).indicator (fun q => (ξ.T : ℂ)⁻¹ * Complex.exp (freq * (q + shift : ℝ))) q := by
      apply integral_congr_ae
      filter_upwards [dialFourierModeL2_ae ξ center shift i, dialFourierModeL2_ae ξ center shift j]
        with q hqi hqj
      rw [hqi, hqj, hi]
    _ = _ := by
      rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_const_mul, dial_period_integral ξ center shift i j]
      split_ifs with h
      · exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ξ.pos.ne')
      · exact mul_zero _

/-- Fourier synthesis of the installed finite dial, with its original Hilbert norm. -/
def dialFourierIso (ξ : Dial R) (center shift : ℝ) : Iso ξ.H (ClockL2 (.mk ℂ)) := by
  let b := (EuclideanSpace.basisFun (Fin (dimension R ξ.T)) ℂ).toBasis
  let L : ξ.H.E →ₗ[ℂ] (ClockL2 (.mk ℂ)).E :=
    b.constr ℂ (dialFourierModeL2 ξ center shift)
  have hL : Orthonormal ℂ (L ∘ ⇑b) := by
    have he : L ∘ ⇑b = dialFourierModeL2 ξ center shift := by
      funext j
      exact Module.Basis.constr_basis b ℂ _ j
    rw [he]
    exact dialFourierMode_orthonormal ξ center shift
  exact L.isometryOfOrthonormal (v := b)
    (EuclideanSpace.basisFun (Fin (dimension R ξ.T)) ℂ).orthonormal hL

theorem dialFourierIso_ket (ξ : Dial R) (center shift : ℝ) (j : Fin (dimension R ξ.T)) :
    dialFourierIso ξ center shift (ket j) = dialFourierModeL2 ξ center shift j := by
  exact Module.Basis.constr_basis (EuclideanSpace.basisFun (Fin (dimension R ξ.T)) ℂ).toBasis
    ℂ (dialFourierModeL2 ξ center shift) j

/-- The unwrapped vector is exactly the finite synthesis of its dial coefficients. -/
theorem dialFourierIso_ae (ξ : Dial R) (center shift : ℝ) (a : ξ.H.E) :
    (dialFourierIso ξ center shift a : ℝ → ℂ) =ᵐ[volume] fun ρ =>
      ∑ j : Fin (dimension R ξ.T), ⟪ket j, a⟫_ℂ * dialFourierMode ξ center shift j ρ := by
  let b := EuclideanSpace.basisFun (Fin (dimension R ξ.T)) ℂ
  have he : dialFourierIso ξ center shift a =
      ∑ j : Fin (dimension R ξ.T), ⟪ket j, a⟫_ℂ • dialFourierModeL2 ξ center shift j := by
    have hsum : ∑ j : Fin (dimension R ξ.T), ⟪ket j, a⟫_ℂ • ket j = a :=
      b.sum_repr' a
    calc
      _ = dialFourierIso ξ center shift (∑ j, ⟪ket j, a⟫_ℂ • ket j) :=
        congrArg (dialFourierIso ξ center shift) hsum.symm
      _ = _ := by
        simp only [map_sum, map_smul]
        exact Finset.sum_congr rfl fun j _ =>
          congrArg (fun z : (ClockL2 (.mk ℂ)).E => ⟪ket j, a⟫_ℂ • z)
            (dialFourierIso_ket ξ center shift j)
  rw [he]
  have hs := Lp.coeFn_finsetSum (μ := volume) Finset.univ
    (fun j : Fin (dimension R ξ.T) => ⟪ket j, a⟫_ℂ • dialFourierModeL2 ξ center shift j)
  have hh (j : Fin (dimension R ξ.T)) :
      ((⟪ket j, a⟫_ℂ • dialFourierModeL2 ξ center shift j : (ClockL2 (.mk ℂ)).E) : ℝ → ℂ) =ᵐ[volume]
        fun ρ => ⟪ket j, a⟫_ℂ * dialFourierMode ξ center shift j ρ := by
    filter_upwards [Lp.coeFn_smul ⟪ket j, a⟫_ℂ (dialFourierModeL2 ξ center shift j),
      dialFourierModeL2_ae ξ center shift j] with ρ hs hρ
    rw [hs, Pi.smul_apply, hρ, smul_eq_mul]
  filter_upwards [hs, ae_all_iff.mpr hh] with ρ hs hρ
  rw [hs, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hρ j

section Spectator

variable {S E : Hilbert}

/-- Tensor the actual clock Fourier synthesis with an unchanged spectator. -/
theorem dialFourierSpectator (ξ : Dial R) (center shift : ℝ) (J : Split ξ.H S E) :
    ∃ U : Iso E (ClockL2 S),
      (∀ a v, (U (J.pair a v) : ℝ → S.E) =ᵐ[volume]
        fun ρ => dialFourierIso ξ center shift a ρ • v) ∧
      (∀ (T : Op S) z, U (J.right.pull T z) = T.compLp (U z)) := by
  let a (p : ξ.H.E × S.E) := J.pair p.1 p.2
  let b (p : ξ.H.E × S.E) : (ClockL2 S).E :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight p.2).compLp (dialFourierIso ξ center shift p.1)
  have hb (p : ξ.H.E × S.E) :
      (b p : ℝ → S.E) =ᵐ[volume] fun ρ => dialFourierIso ξ center shift p.1 ρ • p.2 :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight p.2).coeFn_compLp' _
  have hgram : Matrix.gram ℂ b = Matrix.gram ℂ a := by
    ext p q
    rw [Matrix.gram_apply, Matrix.gram_apply]
    change ⟪b p, b q⟫_ℂ = ⟪J.pair p.1 p.2, J.pair q.1 q.2⟫_ℂ
    rw [J.inner, ← (dialFourierIso ξ center shift).inner_map_map p.1 q.1]
    rw [L2.inner_def, L2.inner_def, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [hb p, hb q] with ρ hp hq
    rw [hp, hq, inner_smul_left, inner_smul_right, RCLike.inner_apply']
    ring
  let U := (Finsupp.linearCombination ℂ b).extendOfIsometry (pairTotal J)
    (QG.Registration.combination_norm hgram)
  have hU (x : ξ.H.E) (v : S.E) : U (J.pair x v) = b (x, v) := by
    have he := LinearMap.extendOfIsometry_eq (Finsupp.linearCombination ℂ b) (pairTotal J)
      (QG.Registration.combination_norm hgram) (Finsupp.single (x, v) 1)
    simpa only [Finsupp.linearCombination_single, one_smul] using he
  have hpair (x : ξ.H.E) (v : S.E) :
      (U (J.pair x v) : ℝ → S.E) =ᵐ[volume] fun ρ => dialFourierIso ξ center shift x ρ • v := by
    rw [hU]
    exact hb (x, v)
  refine ⟨U, hpair, fun T z => ?_⟩
  have hT : U.toContinuousLinearMap.comp (J.right.pull T) =
      (T.compLpL 2 volume).comp U.toContinuousLinearMap := by
    apply onTotal (pairTotal J)
    rintro ⟨x, v⟩
    change U (J.right.pull T (J.pair x v)) = T.compLp (U (J.pair x v))
    rw [J.second]
    apply Lp.ext
    filter_upwards [hpair x (T v), hpair x v, T.coeFn_compLp' (U (J.pair x v))]
      with ρ h₁ h₂ h₃
    rw [h₁, h₃, h₂, map_smul]
  exact DFunLike.congr_fun hT z

end Spectator

section FinalRun

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {body : Body.Calibration b}
variable {M : Body.Assignment f body} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

/-- Realize the installed clock and the actual nonclock environment on a
Bochner line, preserving the final detector's pull on every tape operator. -/
theorem finalRun_fourier_dilation {V : Run Q r} (D : FinalRunDilation V)
    (center shift : ℝ) :
    ∃ (S K : Hilbert) (B₀ : Split D.stockField DetectorEnvironment S)
      (J₀ : Split V.engine.dial.H S D.environment)
      (U : Iso D.environment (ClockL2 S))
      (P : Split Q.tape.H (ClockL2 S) K) (L : Iso D.carrier K),
      (∀ a v e, J₀.pair a (B₀.pair v e) = D.detector.pair e (D.dial.pair v a)) ∧
      (∀ T, J₀.left.pull T = D.detector.right.pull (D.dial.right.pull T)) ∧
      (∀ a v, (U (J₀.pair a v) : ℝ → S.E) =ᵐ[volume] fun ρ =>
        (∑ j : Fin (dimension R V.engine.dial.T),
          ⟪ket j, a⟫_ℂ * dialFourierMode V.engine.dial center shift j ρ) • v) ∧
      (∀ (T : Op S) z, U (J₀.right.pull T z) = T.compLp (U z)) ∧
      (∀ v a, L (D.output.pair v a) = P.pair v (U a)) ∧
      (∀ T, isometry L (P.left.pull T) = D.output.left.pull T) ∧
      (∀ T, (process P.left (L.comp D.column)).pull T = V.read.record.pull T) := by
  obtain ⟨S, B₀, J₀, hj, hleft⟩ := final_environment_dial_split D
  obtain ⟨U, hu, hright⟩ := dialFourierSpectator V.engine.dial center shift J₀
  obtain ⟨K, ⟨P⟩⟩ := hasSplit Q.tape.H (ClockL2 S)
  obtain ⟨L, hl, htape⟩ := spectator_isometry D.output P U
  refine ⟨S, K, B₀, J₀, U, P, L, hj, hleft, ?_, hright, hl, htape, ?_⟩
  · intro a v
    filter_upwards [hu a v, dialFourierIso_ae V.engine.dial center shift a] with ρ h₁ h₂
    rw [h₁, h₂]
  · intro T
    rw [D.record_pull]
    apply operatorDiag
    intro u
    change ⟪u, sandwich (L.comp D.column).toContinuousLinearMap (P.left.pull T) u⟫_ℂ =
      ⟪u, sandwich D.column.toContinuousLinearMap (D.output.left.pull T) u⟫_ℂ
    rw [sandwichEntry, sandwichEntry, ← htape]
    exact (sandwichEntry L.toContinuousLinearMap (P.left.pull T)
      (D.column u) (D.column u)).symm

end FinalRun

end QG.Scalar.Records
