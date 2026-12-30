import QG.Scalar.BlackHoles.Barriers.RadialWaves.TrialWaveData
import QG.Canonical.BlackHoles.Exterior

/-! Exact endpoint and integral terms for the affine shock phase. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open scoped ContDiff Interval

namespace QG.Scalar.Barriers

/-- Integration by parts on the fixed unit interval gives both endpoint
terms of the canonical shock integral, with the original normalization. -/
theorem trialWave_shock_affine_parts {m k x : ℝ} (hm : 0 < m) (hk : 0 < k) (hx : 0 < x)
    (l : ℕ) :
    let A (t : ℝ) : ℂ := legendre l (1-2*t)
    let s := 2*k*m*x
    shock m l k x =
      (Real.sqrt (k/(4*Real.pi)) : ℂ)/(Complex.I*(k : ℂ)) *
        (A 1 * cis s - A 0 - ∫ t in (0:ℝ)..1, deriv A t * cis (s*t)) := by
  let A (t : ℝ) : ℂ := legendre l (1-2*t)
  let s := 2*k*m*x
  let J := Real.sqrt (k/(4*Real.pi))
  have hP : ContDiff ℝ ∞ (fun t : ℝ => (t^2-1)^l) :=
    ((contDiff_id.pow 2).sub contDiff_const).pow l
  have hD (n : ℕ) : ContDiff ℝ ∞ (iteratedDeriv n (fun t : ℝ => (t^2-1)^l)) := by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using hP
    | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv' (n := ∞)
  have hLeg : ContDiff ℝ ∞ (legendre l) := (hD l).div_const _
  have hA : ContDiff ℝ ∞ A := Complex.ofRealCLM.contDiff.comp
    (hLeg.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hs : 0 < s := by dsimp [s]; positivity
  have hsC := Complex.ofReal_ne_zero.mpr hs.ne'
  let B (t : ℝ) := ((J : ℂ)/(Complex.I*(s : ℂ))) * cis (s*t)
  have hB (t : ℝ) : HasDerivAt B (jin k (-2*m*x*t)) t := by
    refine ((hasDerivAt_cis s t).const_mul _).congr_deriv ?_
    have he : -k*(-2*m*x*t) = s*t := by dsimp [s]; ring
    unfold jin
    rw [he]
    change (J : ℂ)/(Complex.I*(s : ℂ))*(Complex.I*(s : ℂ)*cis (s*t)) = (J : ℂ)*cis (s*t)
    field_simp [Complex.I_ne_zero,hsC]
  have hBc : Continuous B := continuous_iff_continuousAt.mpr (fun t => (hB t).continuousAt)
  have hBij : Continuous (fun t => jin k (-2*m*x*t)) :=
    (trialWave_jin_smooth k).continuous.comp (continuous_const.mul continuous_id)
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hA.continuous.continuousOn hBc.continuousOn
    (fun t _ => (hA.differentiable (by simp) t).hasDerivAt) (fun t _ => hB t)
    ((hA.deriv' (n := ∞)).continuous.intervalIntegrable 0 1) (hBij.intervalIntegrable 0 1)
  let F (v : ℝ) := (legendre l (1+v/(m*x)) : ℂ)*jin k v
  have hchange : shock m l k x = (2*m*x) •
      ∫ t in (0:ℝ)..1, A t * jin k (-2*m*x*t) := by
    have he := intervalIntegral.smul_integral_comp_mul_left F (-2*m*x) (a := (0:ℝ)) (b := 1)
    rw [mul_zero,mul_one,intervalIntegral.integral_symm (-2*m*x) 0] at he
    have hs' : shock m l k x = (2*m*x) • ∫ t in (0:ℝ)..1, F (-2*m*x*t) := by
      simpa only [shock,F,show (-2:ℝ)*m*x = -(2*m*x) by ring,neg_smul,neg_inj] using he.symm
    rw [hs']
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    have ht : 1+(-2*m*x*t)/(m*x) = 1-2*t := by
      rw [show -2*m*x*t = (-2*t)*(m*x) by ring,mul_div_cancel_right₀ _ (mul_pos hm hx).ne']
      ring
    simp only [F,A,ht]
  change shock m l k x = (J : ℂ)/(Complex.I*(k : ℂ)) *
    (A 1 * cis s - A 0 - ∫ t in (0:ℝ)..1, deriv A t * cis (s*t))
  rw [hchange,hp]
  have hInt : (∫ t in (0:ℝ)..1, deriv A t * B t) =
      ((J : ℂ)/(Complex.I*(s : ℂ))) * ∫ t in (0:ℝ)..1, deriv A t * cis (s*t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [B]
    ring
  have hcoef : ((2*m*x : ℝ) : ℂ) * ((J : ℂ)/(Complex.I*(s : ℂ))) =
      (J : ℂ)/(Complex.I*(k : ℂ)) := by
    simp only [s,Complex.ofReal_mul,Complex.ofReal_ofNat]
    field_simp [Complex.I_ne_zero,Complex.ofReal_ne_zero.mpr hm.ne',
      Complex.ofReal_ne_zero.mpr hk.ne',Complex.ofReal_ne_zero.mpr hx.ne']
  have hzero : cis 0 = 1 := by simp [cis]
  rw [hInt]
  simp only [B,mul_one,mul_zero,hzero,Complex.real_smul]
  change _ = (J : ℂ)/(Complex.I*(k : ℂ)) * _
  rw [← hcoef]
  ring

/-- At a solved cut the canonical outgoing radial current equals the
tangential derivative of the cut trace minus the prescribed affine seed. -/
theorem trialWave_outCurrent_eq_cut_deriv_sub_seed {d : Taper} {S : Static d} {l : Tag}
    (H : QG.Canonical.BH.Trial S l) {Ψ : QG.ScalarModel.BH.Modes} {i : Multiplet} {k s : ℝ}
    (hw : DifferentiableAt ℝ (Ψ i k ∘ H.u) (s,d.D))
    (hj : Xderiv H.speed (Ψ i k ∘ H.u) (s,d.D) = deriv H.mark s • jin k (H.mark s)) :
    QG.Canonical.BH.outCurrent H Ψ i k s =
      deriv (fun t => Ψ i k (H.u (t,d.D))) s - deriv H.mark s • jin k (H.mark s) := by
  have hd := hw.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s d.D))
  rw [← hj]
  change (-H.speed (s,d.D)) • fderiv ℝ (Ψ i k ∘ H.u) (s,d.D) (0,1) =
    deriv (fun t => Ψ i k (H.u (t,d.D))) s -
      fderiv ℝ (Ψ i k ∘ H.u) (s,d.D) (1,H.speed (s,d.D))
  rw [show deriv (fun t => Ψ i k (H.u (t,d.D))) s =
      fderiv ℝ (Ψ i k ∘ H.u) (s,d.D) (1,0) from hd.deriv]
  rw [show ((1,H.speed (s,d.D)) : Plane) =
      ((1,0) : Plane) + H.speed (s,d.D) • ((0,1) : Plane) by ext <;> simp,
    map_add,map_smul,neg_smul]
  abel

end QG.Scalar.Barriers
