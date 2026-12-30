import QG.Scalar.BlackHoles.Records.OpticalTransport.DrivenMass
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! Time regularity of the physical guide kernel and its integrated power. -/

noncomputable section

open MeasureTheory
open scoped FourierTransform ContDiff

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

private theorem Bplus_contDiff_of_compact {f : Wave}
    (hf : Continuous f) (hcompact : HasCompactSupport f) (n : ℕ) :
    ContDiff ℝ n (Bplus f) := by
  have hs : ContDiff ℝ n (𝓕 f) := by
    apply Real.contDiff_fourier
    intro k _
    exact ((continuous_norm.pow k).mul hf.norm).integrable_of_hasCompactSupport
      ((hcompact.comp_left (g := fun z : ℂ => ‖z‖) norm_zero).mul_left)
  have he : Bplus f = fun x => 𝓕 f (-x / (2 * Real.pi)) / Real.sqrt (2 * Real.pi) := by
    funext x
    rw [Real.fourier_real_eq_integral_exp_smul]
    unfold Bplus
    congr 1
    apply integral_congr_ae
    filter_upwards with p
    rw [smul_eq_mul]
    congr 1
    unfold cis
    apply congrArg Complex.exp
    have ha : -2 * Real.pi * p * (-x / (2 * Real.pi)) = x * p := by
      field_simp [Real.pi_ne_zero]
    rw [ha, mul_comm]
  rw [he]
  exact (hs.comp (contDiff_neg.div_const _)).div_const _

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀}

/-- The guide kernel at every port has derivatives of every finite order. -/
theorem guideKernel_contDiff (L : Route t) (l : t.Port) (hR : 0 < R) (n : ℕ) :
    ContDiff ℝ n (guideKernel L l) := by
  let W := guideWidth d R
  let f : Wave := fun p => ((Real.sqrt (p / price t l) * Real.sqrt W * L.g (W * (p - price t l))) : ℂ)
  have hW : 0 < W := Real.rpow_pos_of_pos hR _
  have hg : Continuous L.g := (L.guide.1 0).continuous
  have hf : Continuous f := by unfold f; fun_prop
  have hc : HasCompactSupport f :=
    guide_support (L := L) (q := price t l) hW (fun p hz => by simp [f,hz])
  have hs := (Bplus_contDiff_of_compact hf hc n).comp contDiff_neg
  change ContDiff ℝ n (fun v => ‖Bplus f (-v)‖ ^ 2)
  simp only [Complex.sq_norm, Complex.normSq_apply]
  have hr := Complex.reCLM.contDiff.comp hs
  have hi := Complex.imCLM.contDiff.comp hs
  exact (hr.mul hr).add (hi.mul hi)

open Canonical.BH.Driven
variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {f : Factors x} {B : Canonical.BH.System w f J F} {i : Bool} {b : Radius}
variable {p : Body.Calibration b} {M : Body.Assignment f p}
variable {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}
variable (V : Run Q r) (a : Smooth Q.route)
variable {U : Canonical.BH.GeometryRead B i R} (k : Debit (d := d) U)

/-- The same powered data have every finite-order derivative. The compact
frequency support is used for the time kernel, and the debit ramps are smooth. -/
theorem poweredMass_contDiff_order (n : ℕ) : ContDiff ℝ n (poweredMass V a k) := by
  cases n with
  | zero => exact (poweredMass_contDiff V a k).of_le (by norm_num)
  | succ n =>
    have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
    have hguide (l : Q.timing.Port) : ContDiff ℝ n (Canonical.BH.Driven.K (Q := Q) a l) := by
      unfold Canonical.BH.Driven.K
      exact ((guideKernel_contDiff Q.route l hR n).mul
        ((a.edges.2.1 n).comp (contDiff_id.div_const _))).div_const _
    have hPower : ContDiff ℝ n (Canonical.BH.Driven.latePower V a) := by
      unfold Canonical.BH.Driven.latePower Canonical.BH.Driven.powerAt
      exact ContDiff.sum fun l _ => contDiff_const.mul
        ((hguide l).comp (contDiff_id.sub contDiff_const))
    have hψ : ContDiff ℝ n k.ψ := by
      have hh : ContDiff ℝ n (fun s => 1 - (1 - k.ψ s)) :=
        contDiff_const.sub (k.ramps.1.2.1 n)
      simpa only [sub_sub_cancel] using hh
    have hφ := k.ramps.2.1 n
    have hDebit : ContDiff ℝ n (deriv (Canonical.BH.Driven.debit d k)) := by
      have hh : deriv (Canonical.BH.Driven.debit d k) = fun s =>
          -deriv U.ret (loadTime R) * k.ψ (s / Lw d R) -
            (Canonical.BH.Driven.debit₀ B d i R + (-deriv U.ret (loadTime R)) * Lw d R *
              (∫ v in Set.Ioi (0 : ℝ), k.ψ v)) * (k.φ (s / R ^ 2) / R ^ 2) :=
        funext fun s => (debit_hasDerivAt k hR s).deriv
      rw [hh]
      exact (contDiff_const.mul (hψ.comp (contDiff_id.div_const _))).sub
        (contDiff_const.mul ((hφ.comp (contDiff_id.div_const _)).div_const _))
    change ContDiff ℝ ((n : ℕ∞ω) + 1) (poweredMass V a k)
    refine contDiff_succ_iff_deriv.mpr
      ⟨fun u => (poweredMass_hasDerivAt V a k u).differentiableAt, by simp, ?_⟩
    rw [show deriv (poweredMass V a k) = fun u => -poweredPower V a k u from
      funext fun u => (poweredMass_hasDerivAt V a k u).deriv]
    exact (hPower.add (hDebit.comp (contDiff_id.sub contDiff_const))).neg

end QG.Scalar.Records
