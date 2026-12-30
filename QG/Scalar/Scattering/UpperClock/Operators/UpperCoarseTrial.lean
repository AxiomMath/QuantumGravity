import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialStrong
import QG.Scalar.Scattering.UpperClock.Operators.UpperFreeNonatoms
import QG.Boson.Cone

/-! The first trial cut uses the actual free energy, the compressed
interaction and its squared perturbation on the original Fock space. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition
open QG.Scalar.Binding.BoundedBlockSpectrum (boundedSpectrum boundedSpectrum_operator
  boundedSpectrum_commutes)

private def trialEnergyClamp (b e : ℝ) : ℝ := max 0 (min e (32*b))

private theorem trialEnergyClamp_continuous (b : ℝ) : Continuous (trialEnergyClamp b) :=
  continuous_const.max (continuous_id.min continuous_const)

private theorem trialEnergyClamp_bounded {b : ℝ} (hb : 0 < b) :
    IsBoundedBorel (fun e => (trialEnergyClamp b e : ℂ)) := by
  have hn (e : ℝ) : 0 ≤ trialEnergyClamp b e := le_max_left _ _
  refine ⟨Complex.continuous_ofReal.measurable.comp (trialEnergyClamp_continuous b).measurable,
    32*b, fun e => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (hn e)]
  exact max_le (by positivity) (min_le_right _ _)

private theorem trialEnergyClamp_preimage {b : ℝ} (hb : 0 < b) :
    trialEnergyClamp b ⁻¹' Iio b = Iio b := by
  ext e
  change max 0 (min e (32*b)) < b ↔ e < b
  rw [max_lt_iff, min_lt_iff]
  have hn : ¬32*b < b := by linarith
  simp only [hb, hn, or_false, true_and]

variable {c : Constants} (x : Realized c)

/-- Bounded free energy used for the coarse decision at b. The cap is
above the spectral test and agrees with free energy throughout [0,32*b]. -/
def coarseFreeEnergy (b : ℝ) : Op x.H :=
  x.F.energy.bounded (fun e => (trialEnergyClamp b e : ℂ))

private def coarseFreeResolution (b : ℝ) : Spectrum x.H :=
  (marginal x.F.energy (trialEnergyClamp_continuous b).measurable).spectral

private theorem coarseFreeResolution_operator {b : ℝ} (hb : 0 < b) :
    (coarseFreeResolution x b).operator = everywhere (coarseFreeEnergy x b) := by
  apply graphExt
  intro v w
  change Graph ((coarseFreeResolution x b).mult freq) v w ↔ _
  rw [coarseFreeResolution, marginalGraph x.F.energy
    (trialEnergyClamp_continuous b).measurable freqMeas]
  change Graph (x.F.energy.mult (fun e => (trialEnergyClamp b e : ℂ))) v w ↔ _
  rw [x.F.energy.agrees _ (trialEnergyClamp_bounded hb), coarseFreeEnergy]

private theorem coarseFreeResolution_cut {b : ℝ} (hb : 0 < b) :
    (coarseFreeResolution x b).P (Iio b) = x.F.energy.P (Iio b) := by
  change x.F.energy.P (trialEnergyClamp b ⁻¹' Iio b) = _
  rw [trialEnergyClamp_preimage hb]

private theorem coarseFreeResolution_point {b : ℝ} (hb : 0 < b) (v : x.H.E) :
    (coarseFreeResolution x b).law v {b} = 0 := by
  have hpre : trialEnergyClamp b ⁻¹' {b} = {b} := by
    ext e
    change max 0 (min e (32*b)) = b ↔ e = b
    rcases le_or_gt e 0 with he | he
    · have hz : max 0 (min e (32*b)) = 0 := max_eq_left ((min_le_left _ _).trans he)
      rw [hz]
      exact iff_of_false hb.ne (ne_of_lt (he.trans_lt hb))
    · rw [max_eq_right (le_min he.le (by positivity))]
      rcases le_or_gt e (32*b) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h.le]
        exact iff_of_false (by intro h'; linarith) (by intro h'; linarith)
  change Measure.map (trialEnergyClamp b) (x.F.energy.law v) {b} = 0
  rw [Measure.map_apply (trialEnergyClamp_continuous b).measurable (measurableSet_singleton b),
    hpre, freeEnergy_positive_point_law c x hb]

private theorem coarseFreeEnergy_selfAdjoint {b : ℝ} (hb : 0 < b) :
    IsSelfAdjoint (coarseFreeEnergy x b) := by
  change (coarseFreeEnergy x b).adjoint = _
  rw [coarseFreeEnergy, boundedAdj x.F.energy (trialEnergyClamp_bounded hb)]
  congr 1
  ext e
  exact Complex.conj_ofReal _

private theorem coarseFreeEnergy_free {b : ℝ} (hb : 0 < b) (t : ℝ) :
    delayFreeConjugate x (coarseFreeEnergy x b) t = coarseFreeEnergy x b := by
  ext v : 1
  rw [delayFreeConjugate_apply]
  have he : coarseFreeEnergy x b (x.F.free t v) = x.F.free t (coarseFreeEnergy x b v) := by
    rw [coarseFreeEnergy, Fock.free, boundedMul x.F.energy (trialEnergyClamp_bounded hb) (forwardBB _ _),
      boundedMul x.F.energy (forwardBB _ _) (trialEnergyClamp_bounded hb), mul_comm]
  rw [he]
  simpa only [neg_neg] using delay_free_cancel x (-t) (coarseFreeEnergy x b v)

/-- The trial Hamiltonian restricted to the upper coarse energy decision.
C is the bounded interaction with both incident energies at most 32*b. -/
def coarseTrialEnergy (b : ℝ) (C : Op x.H) (s : ℝ) : Op x.H :=
  coarseFreeEnergy x b + C + (s : ℂ) • (C*C)

private theorem coarseTrialEnergy_selfAdjoint {b : ℝ} (hb : 0 < b)
    {C : Op x.H} (hC : IsSelfAdjoint C) (s : ℝ) :
    IsSelfAdjoint (coarseTrialEnergy x b C s) := by
  unfold coarseTrialEnergy IsSelfAdjoint
  have hs : star (s : ℂ) = (s : ℂ) := Complex.conj_ofReal s
  rw [star_add, star_add, star_smul, hs, star_mul, hC.star_eq,
    (coarseFreeEnergy_selfAdjoint x hb).star_eq]

/-- The exact spectral cut of the bounded perturbed trial energy. -/
def coarseTrialEnergyCut {b : ℝ} (hb : 0 < b)
    {C : Op x.H} (hC : IsSelfAdjoint C) (s : ℝ) : Op x.H :=
  (boundedSpectrum _ (coarseTrialEnergy_selfAdjoint x hb hC s)).P (Iio b)

/-- Strong free limits for the unrounded coarse trial cut. The same
compressed interaction and square are used at both signed ends. -/
theorem coarseTrialEnergyCut_free {b : ℝ} (hb : 0 < b)
    {C : Op x.H} (hC : IsSelfAdjoint C) (s : ℝ)
    (hdisp : Canonical.CellFrame.decaysOnFree x C) (out : Bool) (v : x.H.E) :
    Tendsto (fun t => delayFreeConjugate x (coarseTrialEnergyCut x hb hC s) t v)
      (times out) (𝓝 (x.F.energy.P (Iio b) v)) := by
  rw [← coarseFreeResolution_cut x hb]
  apply freeTrialProjection_tendsto x (boundedSpectrum_operator _ _)
    (coarseFreeResolution_operator x hb) (coarseFreeEnergy_free x hb) out _ measurableSet_Iio
  · rw [frontier_Iio]
    exact coarseFreeResolution_point x hb v
  · intro o u
    have h := hdisp o u
    have h₂ := (C.continuous.tendsto 0).comp h
    rw [map_zero] at h₂
    have hs := h.add (h₂.const_smul (s : ℂ))
    simp only [smul_zero, add_zero] at hs
    have herr : coarseTrialEnergy x b C s - coarseFreeEnergy x b = C + (s : ℂ) • (C*C) := by
      unfold coarseTrialEnergy
      abel
    simpa only [herr, add_apply, smul_apply, mul_apply_eq_comp, Function.comp_apply, times] using hs

/-- The manuscript momentum condition for a coarse trial decision. -/
def coarseSpatialCut (b : ℝ) : Op x.H :=
  x.F.charge.P {p | ‖p.2‖ < b}

private theorem coarseSpatialCut_measurable (b : ℝ) :
    MeasurableSet {p : Four | ‖p.2‖ < b} :=
  measurableSet_lt measurable_snd.norm measurable_const

private theorem coarseSpatialCut_projection (b : ℝ) :
    Canonical.CellFrame.IsProjection (coarseSpatialCut x b) := by
  refine ⟨x.F.charge.symm _ (coarseSpatialCut_measurable b), ?_⟩
  rw [coarseSpatialCut, ← x.F.charge.inter _ _ (coarseSpatialCut_measurable b)
    (coarseSpatialCut_measurable b), inter_self]

private theorem coarseSpatialCut_commutes_multiplier (b : ℝ) {f : ℝ → ℂ}
    (hf : IsBoundedBorel f) : Commute (coarseSpatialCut x b) (x.F.energy.bounded f) := by
  have h : IsBoundedBorel (f ∘ (Prod.fst : Four → ℝ)) := by
    obtain ⟨hm, L, hL⟩ := hf
    exact ⟨hm.comp measurable_fst, L, fun p => hL p.1⟩
  have hE : x.F.energy.bounded f = x.F.charge.bounded (f ∘ Prod.fst) := by
    let B := (marginal x.F.charge measurable_fst).spectral
    have ht : Transported B x.F.energy (LinearIsometryEquiv.refl ℂ x.H.E) :=
      fun D hD v => congrArg (fun T : Op x.H => T v) (x.F.totalEnergy D hD).symm
    calc
      _ = B.bounded f := by
        ext v : 1
        exact (QG.Spectral.transportBounded ht hf v).symm
      _ = _ := marginalBounded x.F.charge measurable_fst hf
  rw [hE, coarseSpatialCut, ← boundedInd _ (coarseSpatialCut_measurable b)]
  show x.F.charge.bounded _ * x.F.charge.bounded _ =
    x.F.charge.bounded _ * x.F.charge.bounded _
  ext v : 1
  simp only [mul_apply_eq_comp]
  rw [boundedMul _ (indBB (coarseSpatialCut_measurable b)) h,
    boundedMul _ h (indBB (coarseSpatialCut_measurable b)), mul_comm]

private theorem coarseSpatialCut_commutes_free (b t : ℝ) :
    Commute (coarseSpatialCut x b) (x.F.free t) :=
  coarseSpatialCut_commutes_multiplier x b (forwardBB c.hbar t)

private theorem coarseSpatialCut_freeEnergy (b : ℝ) :
    x.F.energy.P (Iio b) * coarseSpatialCut x b = x.F.energy.P (Iio b) := by
  rw [x.F.totalEnergy _ measurableSet_Iio, coarseSpatialCut, ← x.F.charge.inter _ _
    (measurable_fst measurableSet_Iio) (coarseSpatialCut_measurable b)]
  let D : Set Four := Prod.fst ⁻¹' Iio b
  let Q := {p : Four | ‖p.2‖ < b}
  have hD : MeasurableSet D := measurable_fst measurableSet_Iio
  have hQ : MeasurableSet Q := coarseSpatialCut_measurable b
  ext v : 1
  rw [← boundedInd _ (hD.inter hQ), ← boundedInd _ hD]
  apply boundedCongr _ (indBB (hD.inter hQ)) (indBB hD)
  have hc : ∀ᵐ p ∂x.F.charge.law v, p ∈ cone := by
    rw [ae_iff]
    exact (lawZero _ measurableCone.compl v).mpr (by rw [Boson.charge_future x.F c.quantum.le, zero_apply])
  filter_upwards [hc] with p hp
  by_cases he : p ∈ D
  · have hq : p ∈ Q := (show ‖p.2‖ ≤ p.1 from hp).trans_lt he
    have hDQ : p ∈ D ∩ Q := ⟨he, hq⟩
    simp only [ind, indicator_of_mem hDQ, indicator_of_mem he]
  · have hn : p ∉ D ∩ Q := fun h => he h.1
    simp only [ind, indicator_of_notMem he, indicator_of_notMem hn]

/-- The trial cut with the spatial cone condition at the same boundary. -/
def coarseTrialJointCut {b : ℝ} (hb : 0 < b)
    {C : Op x.H} (hC : IsSelfAdjoint C) (s : ℝ) : Op x.H :=
  coarseTrialEnergyCut x hb hC s * coarseSpatialCut x b

/-- The energy test and spatial cone test are commuting projections when
the truncated physical interaction preserves the spatial momentum cut. -/
theorem coarseTrialJointCut_projection {b : ℝ} (hb : 0 < b)
    {C : Op x.H} (hC : IsSelfAdjoint C) (s : ℝ)
    (hspatial : Commute C (coarseSpatialCut x b)) :
    Canonical.CellFrame.IsProjection (coarseTrialJointCut x hb hC s) := by
  let E := coarseFreeEnergy x b
  let Q := coarseSpatialCut x b
  let T := coarseTrialEnergy x b C s
  let S := boundedSpectrum T (coarseTrialEnergy_selfAdjoint x hb hC s)
  let P := S.P (Iio b)
  have hQ := coarseSpatialCut_projection x b
  have hQ' : IsStarProjection Q := ⟨hQ.2,hQ.1⟩
  have hE : Commute E Q := (coarseSpatialCut_commutes_multiplier x b
    (trialEnergyClamp_bounded hb)).symm
  have hT : Commute T Q := by
    change Commute (E + C + (s : ℂ) • (C*C)) Q
    exact (hE.add_left hspatial).add_left ((hspatial.mul_left hspatial).smul_left _)
  have hpq : Commute P Q :=
    boundedSpectrum_commutes T (coarseTrialEnergy_selfAdjoint x hb hC s) Q hQ' hT measurableSet_Iio
  have hP : Canonical.CellFrame.IsProjection P := by
    refine ⟨S.symm _ measurableSet_Iio, ?_⟩
    change S.P (Iio b) * S.P (Iio b) = S.P (Iio b)
    rw [← S.inter _ _ measurableSet_Iio measurableSet_Iio, inter_self]
  change Canonical.CellFrame.IsProjection (P*Q)
  refine ⟨?_, ?_⟩
  · change star (P*Q) = P*Q
    rw [star_mul, hQ.1.star_eq, hP.1.star_eq, hpq.eq]
  · calc
      (P*Q)*(P*Q) = P*(Q*P)*Q := by noncomm_ring
      _ = P*(P*Q)*Q := by rw [← hpq.eq]
      _ = (P*P)*(Q*Q) := by noncomm_ring
      _ = P*Q := by rw [hP.2,hQ.2]

/-- The spatial condition is automatic in the limiting free cut, by the
physical charge cone. -/
theorem coarseTrialJointCut_free {b : ℝ} (hb : 0 < b)
    {C : Op x.H} (hC : IsSelfAdjoint C) (s : ℝ)
    (hdisp : Canonical.CellFrame.decaysOnFree x C) (out : Bool) (v : x.H.E) :
    Tendsto (fun t => delayFreeConjugate x (coarseTrialJointCut x hb hC s) t v)
      (times out) (𝓝 (x.F.energy.P (Iio b) v)) := by
  have h := coarseTrialEnergyCut_free x hb hC s hdisp out (coarseSpatialCut x b v)
  change Tendsto _ _ (𝓝 ((x.F.energy.P (Iio b) * coarseSpatialCut x b) v)) at h
  rw [coarseSpatialCut_freeEnergy] at h
  apply h.congr
  intro t
  have he := DFunLike.congr_fun (coarseSpatialCut_commutes_free x b t).eq v
  simp only [mul_apply_eq_comp] at he
  simp only [delayFreeConjugate_apply, coarseTrialJointCut, mul_apply_eq_comp, he]

end QG.Scalar.Scattering
