import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetBands
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetExitResidual
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerMoment
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerStage
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftCharge

/-! Fitted charge and moment prices on a power-small closing history. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Scattering Fields QG.Spectral
open QG.Scalar.Geometry (x_zero xNorm_zero)
open private softSuffix_label_bound from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSuffixData
open private toAmp_smul_eq from QG.Scalar.Geometry.Flow.TangentAmplitude

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData} {e : Canonical.Background x}
    {L b : ℕ → ℝ} {h : History} {r : Amp}

private theorem fittedEndpoint_power_stage {W : RadialDelay.Windows}
    {y : ℕ → Amp} {F : ℝ → Amp → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ᶠ n in atTop, |b n| ≤ (L n)^(-δ))
    (hEnd : FittedEndpoint e h L b y y F) (hsmall : SmallSignal L b)
    (hr : Canonical.ReturnWave e h r) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, xNorm 1 (y n)^2 * (1+(W.stage (L n^5) : ℝ)) ≤ ε := by
  intro ε hε
  obtain ⟨M,hM,hBound⟩ := softSuffix_label_bound hEnd hsmall hr 1
  obtain ⟨B,_,hAll⟩ := softSuffix_label_bounds hEnd hsmall hr
  have hGrow := ((tendsto_rpow_atTop hδ).comp hsmall.1).eventually_ge_atTop M
  have hApply := hsmall.1.eventually (MovingPowerCentre.stage (c := c) (W := W) (M := B) hδ hε)
  have hAmp := (hEnd.1.limits hr hsmall.2).1.2.1
  filter_upwards [hb,hBound,hGrow,hApply,hAmp,hsmall.2.eventually self_mem_nhdsWithin,
    hsmall.1.eventually_gt_atTop 0] with n hb hBound hGrow hApply hAmp hb₀ hL
  apply hApply
  refine ⟨hEnd.1.1 n,?_,fun m => hAll m n,?_⟩
  · have hb₀ : b n ≠ 0 := hb₀
    have hValid := line_valid hAmp (b n ^ 2)
    rw [toAmp_smul_eq,smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 hb₀),one_smul] at hValid
    exact hValid
  · change M ≤ (L n)^δ at hGrow
    calc
      _ ≤ b n ^ 2 * M := hBound
      _ ≤ ((L n)^(-δ))^2 * (L n)^δ := by
        rw [← sq_abs (b n)]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hb 2) hGrow hM (by positivity)
      _ = (L n)^(-δ) := by
        rw [← Real.rpow_mul_natCast hL.le]
        rw [← Real.rpow_add hL]
        congr 1
        push_cast
        ring

set_option maxHeartbeats 1200000 in
/-- A power-small closing history with a fitted return and comoving
comparison to free flight supplies the endpoint, charge, and moment prices. -/
theorem powerHistory_prices (R₀ : RadialProduct.Data pack collision f)
    (w : Field x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hOrders : ∀ n : ℕ, QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ n n ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ n n)
    (A : Shear c) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (ha : Assigned x f) (hParticle : ∀ u, boundedEnergy x 1 u → f.particle u = u)
    (hsmall : SmallSignal L b) (hr : Canonical.ReturnWave e h r)
    (hs : Tendsto (countScale L b) atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) (hδmax : δ ≤ 1/8)
    (hb : ∀ᶠ n in atTop, |b n| ≤ (L n)^(-δ))
    {q d : ℕ} {G : ℝ → ℝ} {Z V : ℕ → Amp}
    (hJet : ∀ᶠ n in atTop, PulseJet (L n) (b n) (G (L n)) (q+d*11*h.length) 0 (V n) (Z n))
    (hT : PowerTransfer x S L b (fun n => dilate (L n)⁻¹ (0 : Amp)) (fun n => dilate (L n)⁻¹ (Z n))
      (fun n => (f.particle.trans (exitRun w h (L n) (b n))).trans f.particle.symm)
      (fun _ => translations x.F.charge c.hbar (-duration h,0)))
    (hFit : FittedReturn e h b (fun n => pulseEnergy c (L n) (Z n))) :
    let y (n : ℕ) := pulseEnergy c (L n) (Z n)
    let F := fun (_ : ℝ) (z : Amp) => (normAmp z)^2
    FittedEndpoint e h L b y y F ∧ FittedChargePrices w f S h L b y y F ∧
      FittedMomentPrices w f S h L b y y F := by
  intro y F
  let E := (S.fock c.hbar).energy
  let Jf (n : ℕ) := fittedFrame f S (L n) (b n) (y n)
  let z (n : ℕ) (v : x.H.E) := (Jf n).symm (exitRun w h (L n) (b n) (x.F.scaling (L n) v))
  have hEx : x.F.energy = (S.fock c.hbar).energy := by rw [hF]
  have hEnd : FittedEndpoint e h L b y y F := by
    refine ⟨hFit,⟨0,Eventually.of_forall (fun n => ?_)⟩,fun m => ⟨0,Eventually.of_forall (fun n => ?_)⟩⟩
    · simp only [F,sub_self,abs_zero,zero_mul,le_refl]
    · simpa only [sub_self,xNorm_zero,zero_mul,le_refl,and_true] using x_zero m
  have hStage := fittedEndpoint_power_stage (W := R₀.d.windows) hδ hb hEnd hsmall hr
  have hFrame := powerHistory_fittedFrame_eq w A S B hx ha hParticle hsmall.1
    (hsmall.2.eventually self_mem_nhdsWithin) hJet
  have hLow := PowerComparison.low_bands hsmall.1 hT
  have hL := hsmall.1.eventually_ge_atTop 1
  refine ⟨hEnd,?_,?_⟩
  · have hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ 1 1 := by
      simpa only [Nat.cast_one] using (hOrders 1).1
    obtain ⟨ε,hε,hPrice⟩ := fittedChargePrices_of_transport R₀ S hF hControl hLower hUpper hOrder
    apply hPrice w e h L b y y F r hEnd hsmall hr
    have hOne : subpower atTop L (fun _ => 1) 0 := by
      intro ξ hξ
      filter_upwards [hL] with n hn
      simpa only [abs_one,zero_add] using Real.one_le_rpow hn hξ.le
    refine ⟨fun _ => 1,fun _ => 1,4,by norm_num,hOne,hOne,
      Eventually.of_forall (fun _ => ⟨le_rfl,le_rfl⟩),
      (hStage ε hε).mono (fun _ hn _ => hn),?_,?_,?_⟩
    · intro m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · refine ⟨fun _ => 1,hOne,Eventually.of_forall (fun n _ j _ v _ => ?_)⟩
        refine ⟨z n v,?_,?_⟩
        · simpa only [Nat.cast_zero] using (powerZero E (z n v) (z n v)).mpr rfl
        · simp only [z,Jf,LinearIsometryEquiv.norm_map,abs_one,pow_zero,mul_one,one_mul,le_refl]
      · have hResidual := powerHistory_residual w A S B hx ha hParticle hsmall.1 hs hJet hT
        obtain ⟨H,hH,hGraph⟩ := hResidual m (by exact_mod_cast hm)
        refine ⟨H,hH,hGraph.mono (fun n hn _ j hj v hv => ?_)⟩
        rw [← hEx]
        simpa only [Real.rpow_natCast] using hn j hj v hv
    · filter_upwards [hFrame,hLow,hL] with n hFrame hLow hn
      intro _ hCount j hj v hv
      have hj' := hj.trans
        (Real.rpow_le_rpow_of_exponent_le hn (show (1/100:ℝ) ≤ 9/10 by norm_num))
      rw [hFrame j hj' v hv,← hEx]
      exact hLow hCount j hj v hv
    · filter_upwards [hb,hL] with n hb hn
      intro hBroad
      have hSmall := hb.trans (Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hδ.le))
      exact (hBroad.not_ge (by simpa only [one_mul] using hSmall)).elim
  · obtain ⟨α,hα,hVacuum⟩ := PowerComparison.vacuum_power hsmall.1 hT hδ hδmax
    apply powerMomentPrices_of_vacuum R₀ w S hF hControl hLower hUpper hd₀ hRadial
      hRadialInv hOrders hEnd hsmall hr hs hStage α hα
    intro k
    refine ⟨δ/2,half_pos hδ,?_⟩
    have ho : x.o = S.vac := by rw [show x.o = x.F.o from x.Q.vacuum,hF]; rfl
    filter_upwards [hVacuum k,hb,hFrame,powerComparison_vacuum_band x hsmall.1,hL]
      with n hVacuum hb hFrame hBand hn
    have hJ := hFrame 0 (by simpa only [pow_zero] using
      (Real.one_le_rpow hn (show (0:ℝ) ≤ 9/10 by norm_num))) x.o hBand
    rw [scaling_vacuum x (zero_lt_one.trans_le hn)] at hJ
    rw [map_smul,hJ,← hEx,← ho]
    exact hVacuum hb

end QG.Scalar.Dynamics.Radiation
