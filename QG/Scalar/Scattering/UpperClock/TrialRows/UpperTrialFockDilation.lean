import QG.Scalar.Scattering.UpperClock.Operators.CellReferenceProjection
import QG.Scalar.Fields.Returns.Laws.ChargeGraph
import QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialTransfer

/-! Dilation covariance on the original Fock carrier of the trial. -/

noncomputable section
open Filter MeasureTheory Set QG.Recognition QG.Spectral

namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {c : Constants} (x : Realized c)

private abbrev trialReferenceFock := (ReferencePair.frameSectors x).fock c.hbar

private theorem trialReferenceFock_charge (B : Set Four) (hB : MeasurableSet B) :
    (trialReferenceFock x).charge.P B = x.F.charge.P B := by
  ext v : 1
  apply wave_extensionality x.F
  intro n
  exact EventuallyEq.trans ((trialReferenceFock x).particles B hB n v) (EventuallyEq.symm (x.F.particles B hB n v))

private theorem trialReferenceFock_energy (B : Set ℝ) (hB : MeasurableSet B) :
    (trialReferenceFock x).energy.P B = x.F.energy.P B := by
  rw [(trialReferenceFock x).totalEnergy B hB, x.F.totalEnergy B hB]
  exact trialReferenceFock_charge x _ (measurable_fst hB)

private theorem trialReferenceFock_scaling {r : ℝ} (hr : 0 < r) :
    (trialReferenceFock x).scaling r = x.F.scaling r := by
  let S := ReferencePair.frameSectors x
  have hexp (f : Amp) (hf : Amplitude f) : S.expVec f = x.F.expVec f := by
    apply S.ext
    intro n
    exact (S.exponential hf n).trans (x.F.exponential f hf n).symm
  apply unitaryOnTotal S.total
  rintro ⟨f, hf⟩
  change S.scaling r (S.expVec f) = x.F.scaling r (S.expVec f)
  rw [S.scalingLaw r hr f hf, hexp _ hf, x.F.scalingLaw r hr f hf, hexp _ (dilate_valid hr hf)]

private theorem trialReferenceFock_chargeLaw (v : x.H.E) :
    (trialReferenceFock x).charge.law v = x.F.charge.law v := by
  let := (trialReferenceFock x).charge.finite v
  let := x.F.charge.finite v
  apply finiteMeasureExt
  intro B hB
  rw [(trialReferenceFock x).charge.mass _ _ hB, x.F.charge.mass _ _ hB,
    trialReferenceFock_charge x B hB]

/-- The actual Fock dilation multiplies the measured four-charge by the
inverse scale. The formula applies to every measurable spectral cut. -/
theorem trialFockScaling_charge {r : ℝ} (hr : 0 < r) (B : Set Four)
    (hB : MeasurableSet B) (v : x.H.E) :
    x.F.charge.P B ((x.F.scaling r).symm v) =
      (x.F.scaling r).symm (x.F.charge.P ((fun p : Four => r • p) ⁻¹' B) v) := by
  let S := ReferencePair.frameSectors x
  let q : Four → Four := fun p => r • p
  have hq : Measurable q := by dsimp [q]; fun_prop
  have h (w : x.H.E) : x.F.charge.law ((x.F.scaling r).symm w) =
      (marginal x.F.charge hq).spectral.law w := by
    change x.F.charge.law ((x.F.scaling r).symm w) = (x.F.charge.law w).map q
    have hd := (QG.Scalar.Fields.scaled_charge_law c S hr w).symm
    change (trialReferenceFock x).charge.law (((trialReferenceFock x).scaling r).symm w) =
      ((trialReferenceFock x).charge.law w).map q at hd
    simpa only [trialReferenceFock_scaling x hr, trialReferenceFock_chargeLaw x] using hd
  have hcut := transferBounded h (indBB hB) v
  rw [boundedInd _ hB, boundedInd _ hB] at hcut
  exact hcut

/-- The same covariance for the original physical energy cuts. -/
theorem trialFockScaling_energy {r : ℝ} (hr : 0 < r) (b : ℝ) (v : x.H.E) :
    x.F.energy.P (Iic (r*b)) ((x.F.scaling r).symm v) =
      (x.F.scaling r).symm (x.F.energy.P (Iic b) v) := by
  rw [x.F.totalEnergy _ measurableSet_Iic, x.F.totalEnergy _ measurableSet_Iic,
    trialFockScaling_charge x hr _ (measurable_fst measurableSet_Iic)]
  have h : (fun p : Four => r • p) ⁻¹' (Prod.fst ⁻¹' Iic (r*b)) = Prod.fst ⁻¹' Iic b := by
    ext p
    change r*p.1 ≤ r*b ↔ p.1 ≤ b
    exact mul_le_mul_iff_right₀ hr
  rw [h]

/-- Positive dilation rescales the time parameter of the physical free orbit. -/
theorem trialFockScaling_free {r : ℝ} (hr : 0 < r) (t : ℝ) (v : x.H.E) :
    x.F.free (r*t) (x.F.scaling r v) = x.F.scaling r (x.F.free t v) := by
  let S := ReferencePair.frameSectors x
  let U : Unitary x.H x.H := LinearIsometryEquiv.refl ℂ x.H.E
  have h : Transported (trialReferenceFock x).energy x.F.energy U :=
    fun B hB w => DFunLike.congr_fun (trialReferenceFock_energy x B hB) w
  have he (s : ℝ) (w : x.H.E) : (trialReferenceFock x).free s w = x.F.free s w :=
    transportBounded h (forwardBB c.hbar s) w
  have hs := S.free_scaling c.quantum hr t v
  change (trialReferenceFock x).free (r*t) ((trialReferenceFock x).scaling r v) =
    (trialReferenceFock x).scaling r ((trialReferenceFock x).free t v) at hs
  simpa only [he, trialReferenceFock_scaling x hr] using hs

open Canonical.CellFrame

/-- A normalized Wick operator is conjugated by the actual dilation of
all occupations. The free time in its normalized coordinates is `t/r`. -/
theorem trialFockDilation_operator {r : ℝ} (hr : 0 < r) {N : Op x.H}
    (hN : IsSelfAdjoint N) (hCharge : ∀ B : Set Space3, MeasurableSet B →
      Commute N (x.F.charge.P (Prod.snd ⁻¹' B))) (hDecay : decaysOnFree x N) :
    let T := carry (x.F.scaling r) N
    IsSelfAdjoint T ∧ (∀ B : Set Space3, MeasurableSet B →
      Commute T (x.F.charge.P (Prod.snd ⁻¹' B))) ∧ decaysOnFree x T := by
  let U := x.F.scaling r
  let T := carry U N
  refine ⟨?_, ?_, ?_⟩
  · exact ContinuousLinearMap.isSelfAdjoint_iff'.mpr
      ((carryAdj U N).symm.trans (congrArg (carry U) hN.adjoint_eq))
  · intro B hB
    let Q := x.F.charge.P (Prod.snd ⁻¹' B)
    let Br := (fun p : Space3 => r⁻¹ • p) ⁻¹' B
    let Qr := x.F.charge.P (Prod.snd ⁻¹' Br)
    have hBr : MeasurableSet Br := hB.preimage (by fun_prop)
    have hQ (v : x.H.E) : Qr (U.symm v) = U.symm (Q v) := by
      have hp : (fun p : Four => r • p) ⁻¹' (Prod.snd ⁻¹' Br) = Prod.snd ⁻¹' B := by
        ext p
        change r⁻¹ • (r • p.2) ∈ B ↔ p.2 ∈ B
        rw [inv_smul_smul₀ hr.ne']
      simpa only [hp] using trialFockScaling_charge x hr _ (measurable_snd hBr) v
    ext v : 1
    change T (Q v) = Q (T v)
    apply U.symm.injective
    simp only [T, carryApply, LinearIsometryEquiv.symm_apply_apply, ← hQ]
    exact DFunLike.congr_fun (hCharge Br hBr).eq (U.symm v)
  · intro out v
    have htime : Tendsto (fun t : ℝ => r⁻¹ * t) (times out) (times out) := by
      cases out
      · exact tendsto_id.const_mul_atBot (inv_pos.mpr hr)
      · exact tendsto_id.const_mul_atTop (inv_pos.mpr hr)
    have hlim := (U.continuous.tendsto 0).comp ((hDecay out (U.symm v)).comp htime)
    rw [map_zero] at hlim
    refine hlim.congr' (Eventually.of_forall fun t => ?_)
    have hfree := trialFockScaling_free x hr (r⁻¹*t) (U.symm v)
    rw [show r * (r⁻¹*t) = t by field_simp, show x.F.scaling r (U.symm v) = v from U.apply_symm_apply v] at hfree
    change U (N (x.F.free (r⁻¹*t) (U.symm v))) = carry U N (x.F.free t v)
    rw [carryApply, hfree, U.symm_apply_apply]

/-- Every normalized transfer bound is divided by the dilation scale. -/
theorem trialFockDilation_transfer {r : ℝ} (hr : 0 < r) {N : Op x.H} {w : ℝ}
    (hN : TrialTransferUp x.F.energy N w) :
    TrialTransferUp x.F.energy (carry (x.F.scaling r) N) (w/r) := by
  intro b
  let U := x.F.scaling r
  ext v : 1
  change x.F.energy.P (Iic (b+w/r)) (carry U N (x.F.energy.P (Iic b) v)) =
    carry U N (x.F.energy.P (Iic b) v)
  apply U.symm.injective
  have hi := (trialFockScaling_energy x hr b v).symm
  have ho := (trialFockScaling_energy x hr (b+w/r)
    (carry U N (x.F.energy.P (Iic b) v))).symm
  rw [ho, carryApply, U.symm_apply_apply, hi, show r*(b+w/r) = r*b+w by field_simp]
  exact DFunLike.congr_fun (hN (r*b)) (U.symm v)

end QG.Scalar.Scattering
