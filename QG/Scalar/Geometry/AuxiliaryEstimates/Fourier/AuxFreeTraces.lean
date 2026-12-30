import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierInversion
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPhysicalCoordinates
import QG.Canonical.CarrierLabels
import QG.Scalar.Geometry.Dirichlet.FlatTransverse

import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderModeUniqueness

/-! Traces of the canonical free profiles and their first-order rates. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

private abbrev profilePeriod : ℝ := 2 * Real.pi

private def SpatialDecay (f : Periodic) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ t x, ‖x‖ ^ k * |f t x| ≤ C

private theorem rapid_spatialDecay {f : Periodic} (h : Rapid f) : SpatialDecay f := by
  intro k
  obtain ⟨C, hC⟩ := h k 0
  exact ⟨C, fun t x => by simpa only [norm_iteratedFDeriv_zero, Function.uncurry_apply_pair, Real.norm_eq_abs] using hC t x⟩

private theorem decay_integrable {f : Periodic} (hf : Continuous (Function.uncurry f))
    (h : SpatialDecay f) : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc 0 profilePeriod)).prod volume) := by
  obtain ⟨C₀, h₀⟩ := h 0
  obtain ⟨C₂, h₂⟩ := h 2
  obtain ⟨C₄, h₄⟩ := h 4
  let M := C₀ + 2 * C₂ + C₄
  have hDec : Integrable (fun x : Space3 => (1 + ‖x‖ ^ 2)⁻¹ ^ 2) := by
    have hi := integrable_rpow_neg_one_add_norm_sq (E := Space3) (μ := volume) (r := 4)
      (by norm_num [Space3])
    refine hi.congr (.of_forall fun x => ?_)
    simp only [show -(4 : ℝ) / 2 = -(2 : ℝ) by norm_num,
      Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖ ^ 2), Real.rpow_two, inv_pow]
  refine ((hDec.const_mul M).comp_snd (volume.restrict (Set.Ioc 0 profilePeriod))).mono'
    hf.aestronglyMeasurable (.of_forall fun ⟨t,x⟩ => ?_)
  change |f t x| ≤ M * (1 + ‖x‖ ^ 2)⁻¹ ^ 2
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h0 : |f t x| ≤ C₀ := by simpa only [pow_zero, one_mul] using h₀ t x
  nlinarith only [h0, h₂ t x, h₄ t x]

private theorem evalMode_decaying_harmonic {s : ℕ} {f : Periodic}
    (hf : Continuous (Function.uncurry f)) (hp : Function.Periodic f profilePeriod)
    (h : SpatialDecay f) (hm : modeSourceNorm s 1 (ScalarModel.harmonic f) < ∞)
    (Q t : ℝ) (x : Space3) : evalMode Q (ScalarModel.harmonic f) t x = (alongCarrier Q t f x : ℂ) := by
  obtain ⟨M,hM⟩ := h 0
  exact evalMode_carrier_harmonic hf hp (decay_integrable hf h)
    (fun a x => by simpa only [pow_zero, one_mul] using hM a x) hm Q t x

private theorem modulationD_joint {f : Periodic} (hf : ContDiff ℝ 1 (Function.uncurry f))
    (Q : ℝ) (i : Axis) :
    Function.uncurry (modulationD Q f i) =
      fun p : ScalarModel.Four => fderiv ℝ (Function.uncurry f) p (kr i 2 * Q, axis i) := by
  funext p
  let L := fderiv ℝ (Function.uncurry f) p
  have dd : HasFDerivAt (Function.uncurry f) L p :=
    (hf.differentiable one_ne_zero p).hasFDerivAt
  have hs : HasFDerivAt (fun x : Space3 => (p.1, x)) (ContinuousLinearMap.inr ℝ ℝ Space3) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have ht : HasDerivAt (fun t : ℝ => (t, p.2)) ((1, 0) : ScalarModel.Four) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have ds : HasFDerivAt (f p.1) (L.comp (ContinuousLinearMap.inr ℝ ℝ Space3)) p.2 :=
    dd.comp (f := fun x : Space3 => (p.1, x)) p.2 hs
  have dt : HasDerivAt (fun a => f a p.2) (L (1, 0)) p.1 :=
    dd.comp_hasDerivAt (f := fun t => (t,p.2)) p.1 ht
  change fderiv ℝ (f p.1) p.2 (axis i) + kr i 2 * Q * deriv (fun a => f a p.2) p.1 = _
  rw [ds.fderiv, dt.deriv]
  have he : ((kr i 2 * Q, axis i) : ScalarModel.Four) = (0, axis i) + (kr i 2 * Q) • ((1, 0) : ScalarModel.Four) := by
    ext <;> simp
  rw [he, map_add, map_smul]
  rfl

private theorem modulationD_periodic {f : Periodic} (hf : SmoothPeriodic f) (Q : ℝ) (i : Axis) :
    Function.Periodic (modulationD Q f i) profilePeriod := by
  intro t
  funext x
  have he : (fun p : ScalarModel.Four => Function.uncurry f (p + (profilePeriod, 0))) = Function.uncurry f := by
    funext p
    rcases p with ⟨a,x⟩
    simp only [Prod.mk_add_mk, add_zero, Function.uncurry_apply_pair]
    exact congrFun (hf.1 a) x
  have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := Function.uncurry f) (x := (t,x))
    ((profilePeriod, 0) : ScalarModel.Four)
  rw [he, Prod.mk_add_mk, add_zero] at hd
  rw [show modulationD Q f i (t + profilePeriod) x =
    Function.uncurry (modulationD Q f i) (t + profilePeriod,x) from rfl,
    show modulationD Q f i t x = Function.uncurry (modulationD Q f i) (t,x) from rfl,
    modulationD_joint (hf.2.1 1)]
  exact congrArg (fun L : ScalarModel.Four →L[ℝ] ℝ => L (kr i 2 * Q, axis i)) hd.symm

private theorem modulationD_decay {f : Periodic} (h : Rapid f) (hf : SmoothPeriodic f)
    (Q : ℝ) (i : Axis) : SpatialDecay (modulationD Q f i) := by
  let v : ScalarModel.Four := (kr i 2 * Q, axis i)
  intro k
  obtain ⟨C, hC⟩ := h k 1
  refine ⟨C * ‖v‖, fun t x => ?_⟩
  change ‖x‖ ^ k * ‖Function.uncurry (modulationD Q f i) (t,x)‖ ≤ _
  rw [modulationD_joint (hf.2.1 1)]
  calc
    _ ≤ ‖x‖ ^ k * (‖fderiv ℝ (Function.uncurry f) (t,x)‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [norm_iteratedFDeriv_one] using hC t x) (norm_nonneg _)

private theorem evalMode_rapid_harmonic {s : ℕ} {f : Periodic} (hf : SmoothPeriodic f)
    (h : Rapid f) (hm : modeSourceNorm s 1 (ScalarModel.harmonic f) < ∞)
    (Q t : ℝ) (x : Space3) :
    evalMode Q (ScalarModel.harmonic f) t x = (alongCarrier Q t f x : ℂ) :=
  evalMode_decaying_harmonic ((hf.2.1 0).continuous) hf.1 (rapid_spatialDecay h) hm Q t x

private theorem evalMode_modulationD {s : ℕ} {f : Periodic} (hf : SmoothPeriodic f)
    (h : Rapid f) (Q t : ℝ) (x : Space3) (i : Axis)
    (hm : modeSourceNorm s 1 (ScalarModel.harmonic (modulationD Q f i)) < ∞) :
    evalMode Q (ScalarModel.harmonic (modulationD Q f i)) t x = (partialD (alongCarrier Q t f) i x : ℂ) := by
  rw [Rapid.spatial hf]
  apply evalMode_decaying_harmonic _ (modulationD_periodic hf Q i) (modulationD_decay h hf Q i) hm
  rw [modulationD_joint (hf.2.1 1)]
  exact ((hf.2.1 1).continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem carrier_rawBudgets {s : ℕ} (hs : s ≤ 45) {S Q B : ℝ}
    {u : CarrierData} (hu : CarrierInput S Q B u) :
    (∀ i, modeSourceNorm s 1 (ScalarModel.harmonic (u.q i)) < ∞) ∧
    (∀ i, modeSourceNorm s 1 (ScalarModel.harmonic (u.p i)) < ∞) ∧
    (∀ i k, modeSourceNorm s 1 (ScalarModel.harmonic (modulationD Q (u.q i) k)) < ∞) := by
  have h := hu.1.2.2.2.2
  have hmode (f : Periodic) : modeSourceNorm s 1 (ScalarModel.harmonic f) ≤ aNorm 45 f :=
    (modeSourceNorm_order_mono hs 1 _).trans (modeSourceNorm_harmonic_le_aNorm _ (Or.inl rfl) _)
  refine ⟨fun i => ?_, fun i => ?_, fun i k => ?_⟩
  · exact ((hmode _).trans (le_trans (le_add_of_nonneg_right bot_le)
      ((le_add_of_nonneg_right bot_le).trans (h i).1))).trans_lt ENNReal.ofReal_lt_top
  · exact ((hmode _).trans ((le_add_of_nonneg_right bot_le).trans (h i).2)).trans_lt ENNReal.ofReal_lt_top
  · exact ((hmode _).trans ((Finset.single_le_sum
      (f := fun k => aNorm 45 (modulationD Q (u.q i) k))
      (fun _ _ => bot_le) (Finset.mem_univ k)).trans
        ((le_add_of_nonneg_left bot_le).trans (h i).2))).trans_lt ENNReal.ofReal_lt_top

theorem metricGrad_free (c : Constants) (y : Amp) (x : Space3) (k i j : Axis) :
    (baseDensityRates c y 0 x).metricGrad k i j =
      c.kappa * partialD (position y (tt i j)) k x := by
  change partialD (fun z => (1 + (0 : Aux).1.1 z) * kr i j +
    c.kappa * position y (tt i j) z) k x = _
  simp only [Prod.fst_zero, Pi.zero_apply, add_zero, one_mul]
  unfold partialD
  rw [fderiv_const_add]
  exact congrFun (partialD_scale c.kappa (position y (tt i j)) k) x

theorem carrier_scalarConfiguration {S Q B : ℝ} {u : CarrierData}
    (hu : CarrierInput S Q B u) :
    modeSourceNorm 45 1 (harmonic (u.q sc)) ≤ ENNReal.ofReal (B * weakScale S ^ 2) ∧
      ∀ t x, evalMode Q (harmonic (u.q sc)) t x = (alongCarrier Q t (u.q sc) x : ℂ) := by
  have h := hu.1.2.2.2.2 sc
  refine ⟨(modeSourceNorm_harmonic_le_aNorm 45 (Or.inl rfl) _).trans
    (le_trans (le_add_of_nonneg_right bot_le) ((le_add_of_nonneg_right bot_le).trans h.1)), ?_⟩
  exact evalMode_rapid_harmonic (u.regular sc).1 (hu.2 sc).1
    ((carrier_rawBudgets le_rfl hu).1 sc) Q

theorem momentum_free (c : Constants) (y : Amp) (x : Space3) (i j : Axis) :
    (baseDensityRates c y 0 x).momentum i j = c.kappa⁻¹ * velocity y (tt i j) x := by
  simp [baseDensityRates, densityRates, Fields.momentum, Energy.data, Energy.potentials,
    partialD_zero, div_eq_inv_mul]

private theorem evalMode_zero' (Q t : ℝ) (x : Space3) :
    evalMode Q 0 t x = 0 := by
  simp [evalMode, auxFourierMode]

theorem evalMode_carrierFree_physical {s : ℕ} (hs : s ≤ 45) (c : Constants)
    {S Q B : ℝ} {u : CarrierData} (hu : CarrierInput S Q B u) (t : ℝ) (x : Space3)
    {y : Amp} (hy : ∀ i, position y i = alongCarrier Q t (u.q i) ∧
      velocity y i = alongCarrier Q t (u.p i)) :
    (∀ i, evalMode Q (carrierFreeValues c u i) t x =
      (densityValueOffset (baseDensityValues c y 0 x) i : ℂ)) ∧
    (∀ i, evalMode Q (carrierFreeRates c Q u i) t x =
      ((baseDensityRates c y 0 x).entry i : ℂ)) := by
  obtain ⟨hQ,hP,hD⟩ := carrier_rawBudgets hs hu
  have eqQ (i : Component) := evalMode_rapid_harmonic (u.regular i).1 (hu.2 i).1 (hQ i) Q t x
  have eqP (i : Component) := evalMode_rapid_harmonic (u.regular i).2 (hu.2 i).2 (hP i) Q t x
  have eqD (i : Component) (k : Axis) :=
    evalMode_modulationD (u.regular i).1 (hu.2 i).1 Q t x k (hD i k)
  constructor
  · rintro (⟨i,j⟩ | ⟨⟩ | i)
    · rw [carrierFreeValues, evalMode_const_mul, eqQ, ← (hy (tt i j)).1, ← Complex.ofReal_mul]
      congr 1
      change _ = (1 + (0 : Aux).1.1 x) * kr i j + c.kappa * position y (tt i j) x - kr i j
      simp
    · exact evalMode_zero' Q t x
    · exact evalMode_zero' Q t x
  · rintro (⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩)
    · simp only [carrierFreeRates, evalMode_const_mul, eqD, ← (hy (tt i j)).1,
        ← Complex.ofReal_mul, DensityRates.entry, metricGrad_free]
    · rw [carrierFreeRates, evalMode_const_mul, eqP, ← (hy (tt i j)).2, ← Complex.ofReal_mul]
      congr 1
      exact (momentum_free c y x i j).symm
    · exact (eqP sc).trans (congrArg Complex.ofReal (congrFun (hy sc).2 x).symm)
    · exact (eqD sc i).trans (congrArg Complex.ofReal
        (congrArg (fun f => partialD f i x) (hy sc).1).symm)
    · simpa only [carrierFreeRates, DensityRates.entry, baseDensityRates, densityRates,
        Energy.multipliers, Prod.fst_zero, Prod.snd_zero, partialD_zero, Pi.zero_apply,
        Complex.ofReal_zero] using evalMode_zero' Q t x
    · simpa only [carrierFreeRates, DensityRates.entry, baseDensityRates, densityRates,
        Energy.multipliers, Prod.snd_zero, Pi.zero_apply, partialD_zero, Complex.ofReal_zero]
        using evalMode_zero' Q t x

/-- The Fourier density of a modulated free gradient is the shifted
frequency multiplier of the original envelope density. Equality is
modewise almost everywhere in spatial momentum. -/
theorem carrier_harmonic_modulationD_ae {S Q B : ℝ} {u : CarrierData}
    (hu : CarrierInput S Q B u) (j : Component) (i : Axis) :
    ∀ l, harmonic (modulationD Q (u.q j) i) l =ᵐ[volume]
      phaseModeDerivative Q i (harmonic (u.q j)) l := by
  obtain ⟨hQ, _, hD⟩ := carrier_rawBudgets (s := 45) le_rfl hu
  let f := harmonic (u.q j)
  let g := harmonic (modulationD Q (u.q j) i)
  have hf : ∀ l, Measurable (f l) :=
    carrier_harmonic_measurable ((u.regular j).1.2.1 0).continuous
  have hg : ∀ l, Measurable (g l) := by
    intro l
    apply carrier_harmonic_measurable
    rw [modulationD_joint ((u.regular j).1.2.1 1)]
    exact (((u.regular j).1.2.1 1).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hm := phaseModeDerivative_measurable Q i hf
  have hmN := (modeSourceNorm_phaseModeDerivative_le Q i 44 hf).trans_lt
    (ENNReal.mul_lt_top enorm_lt_top (hQ j))
  refine evalMode_injective_ae Q hg hm (hD j i) hmN (fun t x => ?_)
  rw [evalMode_modulationD (u.regular j).1 (hu.2 j).1 Q t x i (hD j i)]
  rw [← fderiv_evalMode_apply_axis Q t x i hf (phaseFrequencyIntegrable_of_modeNorm hf (hQ j))
    (phaseFrequency_firstMoment Q hf ((modeSourceNorm_order_mono (by decide : 1 ≤ 45) 1 f).trans_lt (hQ j)))]
  have heq : evalMode Q f t = fun x => (alongCarrier Q t (u.q j) x : ℂ) :=
    funext (evalMode_rapid_harmonic (u.regular j).1 (hu.2 j).1 (hQ j) Q t)
  obtain ⟨v, hv⟩ := (hu.2 j).1.trace (u.regular j).1 Q t
  have hd : DifferentiableAt ℝ (alongCarrier Q t (u.q j)) x :=
    hv ▸ (v.smooth 1).differentiable (by simp) x
  have hdf : HasFDerivAt (fun x => (alongCarrier Q t (u.q j) x : ℂ))
      (Complex.ofRealCLM ∘SL fderiv ℝ (alongCarrier Q t (u.q j)) x) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hd.hasFDerivAt
  rw [heq, hdf.fderiv]
  rfl

end QG.Scalar.Geometry.AuxiliaryPrice
