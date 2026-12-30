import QG.Canonical.BlackHoles.ClockChart
import QG.Boson.Coordinates
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The exact orthogonal keep projection for the canonical balance detector. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.Null QG.Boson
open QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (clockGroup clockParticles goodClock carrierE carrierP)

private theorem measurable_frequencyAt (c : Constants) {n : ℕ} (i : Fin n) :
    Measurable (fun k : Shell n => frequency c (k i)) := by
  unfold frequency
  exact measurable_const.mul (measurable_pi_apply i).norm

private theorem measurable_clockGroup (c : Constants) (R : ℝ) {n : ℕ} (j : Spins n) (i : Fin n) :
    Measurable (fun k : Shell n => clockGroup R (j i) (frequency c (k i))) := by
  unfold clockGroup
  have hf := measurable_frequencyAt c i
  exact (measurable_const.and (measurable_const.lt hf)).or
    (measurable_const.and (measurableSet_Icc.preimage hf).mem)

private theorem measurable_clockParticles (c : Constants) (R : ℝ) {n : ℕ} (j : Spins n) :
    Measurable (fun k : Shell n => clockParticles c R k j) := by
  rw [measurable_finset_iff]
  intro i
  have he (k : Shell n) : (i ∈ clockParticles c R k j) = clockGroup R (j i) (frequency c (k i)) :=
    propext (Finset.mem_filter_univ i)
  simpa only [he] using measurable_clockGroup c R j i

private theorem measurable_carrierEnergy (c : Constants) (R : ℝ) {n : ℕ} (j : Spins n) :
    Measurable (fun k : Shell n => carrierE c R k j) := by
  simp only [carrierE, clockParticles, Finset.sum_filter]
  refine Finset.measurable_sum _ (fun i _ => ?_)
  exact Measurable.ite (measurable_clockGroup c R j i).setOf
    (measurable_frequencyAt c i) measurable_const

private theorem measurable_carrierMomentum (c : Constants) (R : ℝ) {n : ℕ} (j : Spins n) :
    Measurable (fun k : Shell n => carrierP c R k j) := by
  simp only [carrierP, clockParticles, Finset.sum_filter]
  have hsum : Measurable (fun k : Shell n => ∑ i : Fin n,
      if clockGroup R (j i) (frequency c (k i)) then k i else 0) :=
    Finset.measurable_sum _ fun i _ =>
      Measurable.ite (measurable_clockGroup c R j i).setOf
        (measurable_pi_apply i) measurable_const
  exact (measurable_const (a := c.length)).smul hsum

private def detectorEvent (c : Constants) (R S : ℝ) (q : WaveIndex) : Set (Shell q.1) :=
  {k | (q.1 : ℝ) ≤ R^5 ∧ Body.energy c k ≤ R^5 ∧ goodClock c R k q.2 ∧
    clockParticles c R k q.2 = clockParticles c S k q.2 ∧
    carrierE c R k q.2 ∈ Icc 0 (R^5) ∧ ‖carrierP c R k q.2‖ ≤ R^5}

private theorem detectorEvent_measurable (c : Constants) (R S : ℝ) (q : WaveIndex) :
    MeasurableSet (detectorEvent c R S q) := by
  have hE : Measurable (fun k : Shell q.1 => Body.energy c k) :=
    Finset.measurable_sum _ (fun i _ => measurable_frequencyAt c i)
  have hclock := measurable_clockParticles c R q.2
  have hgood : Measurable (fun k : Shell q.1 => goodClock c R k q.2) :=
    (measurable_of_countable (fun I : Finset (Fin q.1) =>
      (I.filter fun i => q.2 i ≠ sc).card = 16 ∧ (I.filter fun i => q.2 i = sc).card ≤ 1)).comp hclock
  have hagree := hclock.eq (measurable_clockParticles c S q.2)
  have hcE : Measurable (fun k : Shell q.1 => carrierE c R k q.2 ∈ Icc 0 (R^5)) :=
    (measurableSet_Icc.preimage (measurable_carrierEnergy c R q.2)).mem
  have hcP : Measurable (fun k : Shell q.1 => ‖carrierP c R k q.2‖ ≤ R^5) :=
    (measurableSet_Iic.preimage (measurable_carrierMomentum c R q.2).norm).mem
  have hEcut : Measurable (fun k : Shell q.1 => Body.energy c k ≤ R^5) :=
    (measurableSet_Iic.preimage hE).mem
  exact (measurable_const.and (hEcut.and (hgood.and
    (hagree.and (hcE.and hcP))))).setOf

section Mask

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {U : Set α}

private def maskValue (hU : MeasurableSet U) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ((Lp.memLp f).indicator hU.nullMeasurableSet).toLp (U.indicator f)

private theorem maskValue_ae (hU : MeasurableSet U) (f : Lp ℂ 2 μ) :
    maskValue hU f =ᵐ[μ] U.indicator f :=
  ((Lp.memLp f).indicator hU.nullMeasurableSet).coeFn_toLp

private def coordinateMask (hU : MeasurableSet U) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  let T : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := maskValue hU
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [maskValue_ae hU (f+g), maskValue_ae hU f, maskValue_ae hU g,
          Lp.coeFn_add f g, Lp.coeFn_add (maskValue hU f) (maskValue hU g)]
          with k hk hf hg hfg hsum
        change maskValue hU (f+g) k = (maskValue hU f + maskValue hU g) k
        rw [hk, hsum, Pi.add_apply, hf, hg]
        by_cases h : k ∈ U
        · simpa only [indicator_of_mem h, Pi.add_apply] using hfg
        · simp only [indicator_of_notMem h, add_zero]
      map_smul' := by
        intro a f
        apply Lp.ext
        filter_upwards [maskValue_ae hU (a • f), maskValue_ae hU f, Lp.coeFn_smul a f,
          Lp.coeFn_smul a (maskValue hU f)] with k hk hf hs hsum
        change maskValue hU (a • f) k = (a • maskValue hU f) k
        rw [hk, hsum, Pi.smul_apply, hf]
        by_cases h : k ∈ U
        · simpa only [indicator_of_mem h, Pi.smul_apply] using hs
        · simp only [indicator_of_notMem h, smul_zero] }
  T.mkContinuous 1 fun f => by
    change ‖maskValue hU f‖ ≤ 1 * ‖f‖
    rw [maskValue, Lp.norm_toLp, Lp.norm_def, one_mul]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_indicator_le f hU.nullMeasurableSet)

private theorem coordinateMask_eq_zero_iff (hU : MeasurableSet U) (f : Lp ℂ 2 μ) :
    coordinateMask hU f = 0 ↔ ∀ᵐ k ∂μ, k ∈ U → f k = 0 := by
  change maskValue hU f = 0 ↔ _
  constructor
  · intro h
    filter_upwards [maskValue_ae hU f, Lp.coeFn_zero ℂ 2 μ] with k hk hzero hmem
    rw [h, hzero, indicator_of_mem hmem] at hk
    exact hk.symm
  · intro h
    apply Lp.ext
    filter_upwards [maskValue_ae hU f, Lp.coeFn_zero ℂ 2 μ, h] with k hk hzero hvanish
    rw [hk, hzero, Pi.zero_apply]
    by_cases hmem : k ∈ U
    · rw [indicator_of_mem hmem, hvanish hmem]
    · rw [indicator_of_notMem hmem]

end Mask

section Projection

open QG.Canonical.BH.IdleLaw (Link Placement Table Live Chart detector)

variable {c : Constants} {x : Realized c} {w : Field x}
  {J : ℝ} {F : QG.ScalarModel.BH.Barrier} {f : Factors x}
  {B : QG.Canonical.BH.System w f J F} {b : Radius}
  {p : Body.Calibration b} {Y : Body.Assignment f p} {T : Table B}
  {D : Placement Y T} {L : Chart D}

private def fockSectors (x : Realized c) : Sectors x.H :=
  ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

private def balanceCoordinate (x : Realized c) (q : WaveIndex) :
    x.H.E →L[ℂ] Lp ℂ 2 (waveMeasure q) :=
  ((fockSectors x).coordinate q).mkContinuous 1 fun v => by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h := (fockSectors x).coordinate_sum v
    rw [← h.tsum_eq]
    exact h.summable.le_tsum q (fun j _ => sq_nonneg _)

private def rejectedCoordinate (x : Realized c) (R S : ℝ) (q : WaveIndex) :
    x.H.E →L[ℂ] Lp ℂ 2 (waveMeasure q) :=
  (coordinateMask (detectorEvent_measurable c R S q).compl).comp (balanceCoordinate x q)

private theorem rejectedCoordinate_eq_zero_iff (R S : ℝ) (q : WaveIndex) (v : x.H.E) :
    rejectedCoordinate x R S q v = 0 ↔
      ∀ᵐ k ∂waveMeasure q, x.F.wave q.1 v k q.2 ≠ 0 → k ∈ detectorEvent c R S q := by
  change coordinateMask (detectorEvent_measurable c R S q).compl (balanceCoordinate x q v) = 0 ↔ _
  rw [coordinateMask_eq_zero_iff]
  have hq : balanceCoordinate x q v =ᵐ[waveMeasure q] (fun k => x.F.wave q.1 v k q.2) :=
    (fockSectors x).coordinate_ae q v
  constructor
  · intro hv
    filter_upwards [hq, hv] with k hk h nozero
    by_contra hrejected
    exact nozero (hk ▸ h hrejected)
  · intro hv
    filter_upwards [hq, hv] with k hk h hrejected
    rw [hk]
    by_contra hnonzero
    exact hrejected (h hnonzero)

private theorem detector_iff_rejectedCoordinates (R : ℝ) (s : Live B) (v : x.H.E) :
    detector R s v ↔ ∀ q, rejectedCoordinate x R (r s.val.1) q v = 0 := by
  constructor
  · intro hv q
    apply (rejectedCoordinate_eq_zero_iff _ _ q v).mpr
    exact (hv q.1).mono fun k hk => hk q.2
  · intro hv n
    refine ae_all_iff.mpr fun j => ?_
    exact (rejectedCoordinate_eq_zero_iff _ _ ⟨n,j⟩ v).mp (hv ⟨n,j⟩)

/-- Intersection of the exact fixed space of the installed focus and the detector kernels. -/
def balanceWindowSpace (N : Link D L) (R : ℝ) (s : Live B) : Submodule ℂ x.H.E :=
  ((N.image s).focus - 1).ker ⊓ ⨅ q, (rejectedCoordinate x R (r s.val.1) q).ker

theorem balanceWindowSpace_mem (N : Link D L) (R : ℝ) (s : Live B) (v : x.H.E) :
    v ∈ balanceWindowSpace N R s ↔ (N.image s).focus v = v ∧ detector R s v := by
  simp only [balanceWindowSpace, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self,
    sub_eq_zero, detector_iff_rejectedCoordinates]

theorem balanceWindowSpace_closed (N : Link D L) (R : ℝ) (s : Live B) :
    IsClosed (balanceWindowSpace N R s : Set x.H.E) := by
  rw [balanceWindowSpace, Submodule.coe_inf, Submodule.coe_iInf]
  exact ((N.image s).focus - 1).isClosed_ker.inter
    (isClosed_iInter fun q => (rejectedCoordinate x R (r s.val.1) q).isClosed_ker)

private instance (N : Link D L) (R : ℝ) (s : Live B) : CompleteSpace (balanceWindowSpace N R s) :=
  (balanceWindowSpace_closed N R s).completeSpace_coe

/-- The operator for the `keep` field of the canonical balance. -/
def balanceKeep (N : Link D L) (R : ℝ) (s : Live B) : Op x.H :=
  (balanceWindowSpace N R s).starProjection

/-- Exact `Balance.window` proof for `balanceKeep N R`. -/
theorem balanceKeep_window (N : Link D L) (R : ℝ) (s : Live B) :
    Body.project (balanceKeep N R s) ∧ ∀ v, balanceKeep N R s v = v ↔
      (N.image s).focus v = v ∧ detector R s v := by
  let U := balanceWindowSpace N R s
  refine ⟨⟨isSelfAdjoint_starProjection U, U.isIdempotentElem_starProjection.eq⟩, fun v => ?_⟩
  exact Submodule.starProjection_eq_self_iff.trans (balanceWindowSpace_mem N R s v)

end Projection

end QG.Scalar.Evaporation
