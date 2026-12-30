import QG.Recognition.Weights

/-! Real and joint characters in the sign conventions. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {X A ι : Type} [MeasurableSpace X] [AddCommGroup A] {H : Hilbert} {hbar : ℝ}

def characterTests (p : A → X → ℂ) (hb : ∀ a, IsBoundedBorel (p a)) (hu : p 0 = 1)
    (ha : ∀ a b, p (a + b) = p a * p b) (hs : ∀ a, p (-a) = star (p a))
    (hd : Determines p) : TestsL2 X A where
  val := p
  bb := hb
  total := determiningTotal hb (fun a => ⟨-a, hs a⟩) hd
  unit := 0
  one := hu
  prod := (· + ·)
  mul := ha
  adj := Neg.neg
  star_eq := hs

theorem spectralOfCharacters (p : A → X → ℂ) (hb : ∀ a, IsBoundedBorel (p a)) (hu : p 0 = 1)
    (ha : ∀ a b, p (a + b) = p a * p b) (hs : ∀ a, p (-a) = star (p a))
    (hd : Determines p) (V : A → Unitary H H) (hv : ∀ a b v, V a (V b v) = V (a + b) v)
    {x : ι → H.E} (hx : Total x) {μ : ι → Measure X} (hf : ∀ i, IsFiniteMeasure (μ i))
    (hh : ∀ i a, ⟪x i, V a (x i)⟫_ℂ = ∫ y, p a y ∂μ i) :
    ∃ S : Spectral H X, (∀ i, S.law (x i) = μ i) ∧ ∀ a v, V a v = S.bounded (p a) v := by
  let F := characterTests p hb hu ha hs hd
  have hz (v : H.E) : V 0 v = v := by
    apply (V 0).injective
    rw [hv, zero_add]
  let U := fun a => (V a).toLinearIsometry.toContinuousLinearMap
  let R : Action F H := {
    U := U
    unit := ContinuousLinearMap.ext hz
    mul := fun a b => ContinuousLinearMap.ext fun v => (hv a b v).symm
    adj := fun a => by
      apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
      intro y z
      change ⟪V (-a) y, z⟫_ℂ = ⟪y, V a z⟫_ℂ
      rw [← (V a).inner_map_map _ z, hv, add_neg_cancel, hz] }
  obtain ⟨S, hμ, hS⟩ := spectralOfLaws (R := R) (μ := μ) hx (fun i => ⟨hf i, hh i⟩)
  exact ⟨S, hμ, fun a v => (DFunLike.congr_fun (hS a) v).symm⟩

def wave (t e : ℝ) : ℂ := Complex.exp (Complex.I * (t * e : ℝ))

theorem waveNorm (t e : ℝ) : ‖wave t e‖ = 1 := by
  rw [wave, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem waveBB (t : ℝ) : IsBoundedBorel (wave t) :=
  ⟨by unfold wave; fun_prop, 1, fun e => (waveNorm t e).le⟩

theorem waveZero : wave 0 = 1 := by ext; simp [wave]

theorem waveAdd (t s : ℝ) : wave (t + s) = wave t * wave s := by
  ext e
  simp only [wave, Pi.mul_apply, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_add]
  congr 1
  ring

theorem waveNeg (t : ℝ) : wave (-t) = star (wave t) := by
  ext e
  simp [wave, ← Complex.exp_conj]

theorem waveChar (μ : Measure ℝ) (t : ℝ) : (∫ x, wave t x ∂μ) = charFun μ t := by
  simp only [wave, charFun_apply_real, Complex.ofReal_mul, mul_comm Complex.I]

theorem waveDetermines : Determines wave := by
  intro μ ν _ _ h
  apply Measure.ext_of_charFun
  ext t
  rw [← waveChar, ← waveChar, h]

theorem forwardWave (hbar t : ℝ) : forward hbar t = wave (-t / hbar) := by
  ext e
  simp only [forward, wave, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg]
  congr 1
  ring

theorem waveForward (hp : 0 < hbar) (t : ℝ) : wave t = forward hbar (-t * hbar) := by
  rw [forwardWave, neg_mul, neg_neg, mul_div_cancel_right₀ _ hp.ne']

theorem forwardBB (hbar t : ℝ) : IsBoundedBorel (forward hbar t) := by
  rw [forwardWave]
  exact waveBB _

theorem forwardDetermines (hp : 0 < hbar) : Determines (forward hbar) := by
  intro μ ν _ _ h
  apply waveDetermines
  intro a
  rw [waveForward hp, h]

theorem charBB (hbar : ℝ) (a : Four) : IsBoundedBorel (character hbar a) := by
  refine ⟨by unfold character; fun_prop, 1, fun x => ?_⟩
  rw [character, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem charZero (hbar : ℝ) : character hbar 0 = 1 := by ext; simp [character]

theorem charAdd (hbar : ℝ) (a b : Four) :
    character hbar (a + b) = character hbar a * character hbar b := by
  ext x
  simp only [character, Pi.mul_apply, ← Complex.exp_add, Prod.fst_add, Prod.snd_add,
    inner_add_left, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub]
  congr 1
  ring

theorem charNeg (hbar : ℝ) (a : Four) : character hbar (-a) = star (character hbar a) := by
  ext x
  simp only [character, Pi.star_apply, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_ofReal, Prod.fst_neg, Prod.snd_neg, inner_neg_left]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
  congr 1
  ring

def dualPair (hbar : ℝ) : Four →ₗ[ℝ] Four →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p a : Four => (a.1 * p.1 - ⟪a.2, p.2⟫_ℝ) / hbar)
    (by intros; simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring)
    (by intros; simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, smul_eq_mul]; ring)
    (by intros; simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring)
    (by intros; simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]; ring)

theorem dualSeparates (hp : 0 < hbar) (p : Four) (hn : p ≠ 0) : dualPair hbar p ≠ 0 := by
  intro h
  apply hn
  have ht := DFunLike.congr_fun h (1, 0)
  have hx := DFunLike.congr_fun h (0, p.2)
  simp [dualPair, div_eq_zero_iff, hp.ne'] at ht hx
  exact Prod.ext ht hx

theorem charDetermines (hp : 0 < hbar) : Determines (character hbar) := by
  intro μ ν _ _ h
  have hc : Continuous fun p : Four × Four => dualPair hbar p.1 p.2 := by
    simp only [dualPair, LinearMap.mk₂_apply]
    fun_prop
  apply ext_of_integral_char_eq Real.continuous_probChar Real.probChar_ne_one (dualSeparates hp) hc
  intro a
  have he : character hbar a =
      ⇑(BoundedContinuousFunction.char Real.continuous_probChar hc a) := by
    ext p
    rw [character, mul_comm]
    rfl
  rw [← he]
  exact h a

end QG.Recognition
