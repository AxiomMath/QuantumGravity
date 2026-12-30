import QG.Scalar.Measurements.Survey.Apparatus.PilotRimConformalExpansion
import Mathlib.Tactic.Module

/-! The differentiated conformal equation gives the lapse product on
the same radial support. Its cubic remainder is differentiable jointly
in strength and shape. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

set_option maxHeartbeats 900000

local notation "Profile" R => C(Icc (0 : ℝ) R, ℝ)

def rimStrengthDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  fderiv ℝ ψ p (1,0)

private theorem strengthDerivative_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ × ℝ → E} {p : ℝ × ℝ} (h : DifferentiableAt ℝ ψ p) :
    HasDerivAt (fun s => ψ (s,p.2)) (rimStrengthDerivative ψ p) p.1 :=
  h.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _))

/-- The conformal strength derivative yields the lapse product solving
the divided radial lapse equation, with the same normalized end term
and the same compact source as the conformal solution. -/
theorem rimLapseProduct_of_conformal {R c : ℝ} (N : (Profile R) →L[ℝ] (Profile R))
    (F : ℝ → Profile R) (u ψ : ℝ × ℝ → Profile R)
    (hu : ContDiffAt ℝ 1 u (0,c)) (hψ : ContDiffAt ℝ 1 ψ (0,c))
    (hEq : ∀ᶠ p in 𝓝 ((0,c) : ℝ × ℝ),
      ψ p = 1 + p.1 • N (F p.2 * u p ^ 7) ∧ u p * ψ p = 1) :
    let lapseProduct := fun p : ℝ × ℝ => ψ p - (8 * p.1) • rimStrengthDerivative ψ p
    ∀ᶠ p in 𝓝 ((0,c) : ℝ × ℝ), lapseProduct p = 1 - (7 * p.1) • N (F p.2 * u p ^ 8 * lapseProduct p) := by
  intro lapseProduct
  filter_upwards [hu.eventually (by simp), hψ.eventually (by simp),
    eventually_eventually_nhds.mpr hEq] with p huP hψP hP
  let du := rimStrengthDerivative u p
  let dψ := rimStrengthDerivative ψ p
  let G := F p.2
  have ht : Tendsto (fun s : ℝ => (s,p.2)) (𝓝 p.1) (𝓝 p) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hUs := strengthDerivative_hasDerivAt (huP.differentiableAt one_ne_zero)
  have hΨs := strengthDerivative_hasDerivAt (hψP.differentiableAt one_ne_zero)
  have hUψ := hP.self_of_nhds.2
  have hZero : du * ψ p + u p * dψ = 0 := by
    have hMul := (hUs.mul hΨs).congr_of_eventuallyEq
      ((ht.eventually hP).mono fun s hs => hs.2.symm)
    exact hMul.unique (hasDerivAt_const p.1 (1 : Profile R))
  have hDu : du = -(u p ^ 2 * dψ) := by
    have h := congrArg (fun z : Profile R => u p * z) hZero
    rw [mul_add, ← mul_assoc, mul_assoc (u p) du (ψ p), mul_left_comm (u p) du (ψ p),
      hUψ, mul_one, ← mul_assoc (u p) (u p) dψ, ← pow_two, mul_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hN := N.hasFDerivAt.comp_hasDerivAt p.1 ((hUs.pow 7).const_mul G)
  have hRhs := ((hasDerivAt_id p.1).smul hN).const_add (1 : Profile R)
  have hEqSlice : (fun s : ℝ => (1 : Profile R) + s • N (G * u (s,p.2)^7)) =ᶠ[𝓝 p.1]
      fun s => ψ (s,p.2) :=
    (ht.eventually hP).mono fun s hs => hs.1.symm
  have hDerived : dψ = N (G * u p^7) - (7 * p.1) • N (G * u p^8 * dψ) := by
    have h := hΨs.unique (hRhs.congr_of_eventuallyEq hEqSlice.symm)
    change dψ = p.1 • N (G * ((7 : Profile R) * u p^6 * du)) +
      (1 : ℝ) • N (G * u p^7) at h
    rw [one_smul, hDu] at h
    have he : G * (7 * u p^6 * -(u p^2*dψ)) = (-7 : ℝ) • (G * u p^8 * dψ) := by
      apply ContinuousMap.ext
      intro r
      simp [smul_eq_mul, show (7 : Profile R) r = 7 from rfl]
      ring
    rw [he, map_smul, smul_smul, show p.1 * (-7) = -(7*p.1) by ring, neg_smul] at h
    simpa only [sub_eq_add_neg, add_comm] using h
  have hProduct : N (G * u p^8 * lapseProduct p) =
      N (G * u p^7) - (8*p.1) • N (G * u p^8 * dψ) := by
    have hpow : u p^8 * ψ p = u p^7 := by rw [pow_succ, mul_assoc, hUψ, mul_one]
    change N (G * u p^8 * (ψ p - (8*p.1) • dψ)) = _
    rw [mul_sub, mul_assoc G (u p^8) (ψ p), hpow,
      mul_smul_comm, map_sub, map_smul]
  change ψ p - (8*p.1) • dψ = _
  rw [hP.self_of_nhds.1, hProduct]
  conv_lhs => arg 2; arg 2; rw [hDerived]
  module

/-- Differentiating the exact conformal expansion produces the
second read of the stationary slope pair. The new cubic term is C¹
on a joint neighbourhood because the original remainder is C². -/
theorem rimStrengthDerivative_expansion {R c : ℝ}
    {A B : ℝ → Profile R} {E ψ : ℝ × ℝ → Profile R}
    (hψ : ContDiffAt ℝ 1 ψ (0,c)) (hE : ContDiffAt ℝ 2 E (0,c))
    (hExpansion : ∀ᶠ p in 𝓝 ((0,c) : ℝ × ℝ),
      ψ p = 1 + p.1 • A p.2 - (7 * p.1^2) • B p.2 + p.1^3 • E p) :
    ∃ T : ℝ × ℝ → Profile R, ContDiffAt ℝ 1 T (0,c) ∧
      ∀ᶠ p in 𝓝 ((0,c) : ℝ × ℝ),
        p.1 • rimStrengthDerivative ψ p =
          p.1 • A p.2 - (14 * p.1^2) • B p.2 + p.1^3 • T p := by
  let dE := rimStrengthDerivative E
  have hdE : ContDiffAt ℝ 1 dE (0,c) :=
    (hE.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply contDiffAt_const
  let T (p : ℝ × ℝ) := (3 : ℝ) • E p + p.1 • dE p
  have hT : ContDiffAt ℝ 1 T (0,c) :=
    (contDiffAt_const (c := (3 : ℝ))).smul (hE.of_le (by norm_num)) |>.add
      (contDiffAt_fst.smul hdE)
  refine ⟨T,hT,?_⟩
  filter_upwards [hψ.eventually (by simp), hE.eventually (by simp),
    eventually_eventually_nhds.mpr hExpansion] with p hψP hEP hP
  have ht : Tendsto (fun s : ℝ => (s,p.2)) (𝓝 p.1) (𝓝 p) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hDψ := strengthDerivative_hasDerivAt (hψP.differentiableAt one_ne_zero)
  have hDE := strengthDerivative_hasDerivAt (hEP.differentiableAt (by norm_num))
  have hA := (hasDerivAt_id p.1).smul_const (A p.2)
  have hB := (((hasDerivAt_id p.1).pow 2).const_mul (7 : ℝ)).smul_const (B p.2)
  have hE' := ((hasDerivAt_id p.1).pow 3).smul hDE
  have hRhs := ((hA.const_add (1 : Profile R)).sub hB).add hE'
  have hEq := hDψ.unique
    (hRhs.congr_of_eventuallyEq ((ht.eventually hP).mono fun _ hs => hs))
  rw [hEq]
  unfold T
  simp only [Pi.pow_apply, id_eq, one_smul, mul_one]
  module


/-- For sufficiently small strength the original lapse equation on the
source support determines its product uniquely in the sup norm. -/
theorem rimLapseProduct_unique {R : ℝ} (N : (Profile R) →L[ℝ] (Profile R))
    {s : ℝ} {F u L M : Profile R}
    (hSmall : ‖7*s‖ * (‖N‖ * ‖F * u^8‖) < 1)
    (hL : L = 1 - (7*s) • N (F * u^8 * L))
    (hM : M = 1 - (7*s) • N (F * u^8 * M)) : L = M := by
  have hEq : L-M = -(7*s) • N ((F*u^8) * (L-M)) := by
    calc
      L-M = (1 - (7*s) • N (F * u^8 * L)) - (1 - (7*s) • N (F * u^8 * M)) :=
        congrArg₂ (· - ·) hL hM
      _ = _ := by rw [mul_sub, map_sub]; module
  have hNorm : ‖L-M‖ ≤ (‖7*s‖ * (‖N‖ * ‖F * u^8‖)) * ‖L-M‖ := by
    conv_lhs => rw [hEq]
    rw [norm_smul, norm_neg]
    calc
      _ ≤ ‖7*s‖ * (‖N‖ * ‖(F*u^8) * (L-M)‖) :=
        mul_le_mul_of_nonneg_left (N.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖7*s‖ * (‖N‖ * (‖F*u^8‖ * ‖L-M‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_mul_le _ _)
          (norm_nonneg N)) (norm_nonneg (7*s))
      _ = _ := by ring
  by_contra hne
  have hpos : 0 < ‖L-M‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact (not_lt_of_ge hNorm) (mul_lt_of_lt_one_left hpos hSmall)

/-- Any physical shell solution approaching the zero-strength inverse
conformal factor has both of the manuscript's strength expansions.
The equations need only hold along positive physical strengths. -/
theorem rimPhysicalExpansion_of_shell {R c : ℝ}
    (N : (Profile R) →L[ℝ] (Profile R)) (F : ℝ → Profile R)
    (hF : ContDiffAt ℝ ∞ F c) (invψ ψ lapseProduct : ℝ × ℝ → Profile R)
    (hNear : Tendsto invψ (𝓝[{p : ℝ × ℝ | 0 < p.1}] (0,c)) (𝓝 1))
    (hEquations : ∀ᶠ p in 𝓝[{p : ℝ × ℝ | 0 < p.1}] (0,c),
      invψ p * ψ p = 1 ∧ ψ p = 1 + p.1 • N (F p.2 * invψ p ^ 7) ∧
      lapseProduct p = 1 - (7*p.1) • N (F p.2 * invψ p^8 * lapseProduct p)) :
    let A := N ∘ F
    let B := fun q => N (F q * A q)
    ∃ E T : ℝ × ℝ → Profile R, ContDiffAt ℝ 1 E (0,c) ∧ ContDiffAt ℝ 1 T (0,c) ∧
      ∀ᶠ p in 𝓝[{p : ℝ × ℝ | 0 < p.1}] (0,c),
        ψ p = 1 + p.1 • A p.2 - (7*p.1^2) • B p.2 + p.1^3 • E p ∧
        (1/8 : ℝ) • (ψ p - lapseProduct p) =
          p.1 • A p.2 - (14*p.1^2) • B p.2 + p.1^3 • T p := by
  intro A B
  obtain ⟨u,ψ₀,E,_,hu,hψ₀,hE,hEq,hUnique⟩ := rimConformalExpansion N F hF
  have hψ₀' := hψ₀.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  obtain ⟨T,hT,hDeriv⟩ := rimStrengthDerivative_expansion (A := A) (B := B) hψ₀'
    (hE.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)) (hEq.mono fun _ hp => hp.2.2)
  have hLapse := rimLapseProduct_of_conformal N F u ψ₀
    (hu.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) hψ₀' (hEq.mono fun _ hp => ⟨hp.1,hp.2.1⟩)
  have hCont : ContinuousAt (fun p : ℝ × ℝ => ‖7*p.1‖ * (‖N‖ * ‖F p.2 * u p^8‖)) (0,c) := by
    have hFc : ContinuousAt (fun p : ℝ × ℝ => F p.2) (0,c) :=
      hF.continuousAt.comp continuous_snd.continuousAt
    have huc := hu.continuousAt
    fun_prop
  have hSmall : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,c), ‖7*p.1‖ * (‖N‖ * ‖F p.2 * u p^8‖) < 1 :=
    hCont.tendsto.eventually_lt_const (by simp)
  have hId : Tendsto (fun p : ℝ × ℝ => p)
      (𝓝[{p : ℝ × ℝ | 0 < p.1}] (0,c)) (𝓝 (0,c)) := nhdsWithin_le_nhds
  have hNear' := (hId.prodMk_nhds hNear).eventually hUnique
  refine ⟨E,T,hE.of_le (by simp),hT,?_⟩
  filter_upwards [hNear',hEquations,hId.eventually hEq,hId.eventually hDeriv,
    hId.eventually hLapse,hId.eventually hSmall] with p hU hActual hModel hRead hL hSmallP
  have he : u p = invψ p := hU.mp (hActual.2.1 ▸ hActual.1)
  have hm : ψ p = ψ₀ p := by rw [hActual.2.1,hModel.1,he]
  let L₀ := ψ₀ p - (8*p.1) • rimStrengthDerivative ψ₀ p
  have hn : lapseProduct p = L₀ :=
    rimLapseProduct_unique N hSmallP (by simpa only [he] using hActual.2.2) hL
  rw [hm,hn]
  refine ⟨hModel.2.2,?_⟩
  rw [← hRead]
  dsimp only [L₀]
  module

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
