import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Topology.CompactOpen

/-! Exact complex Gram of the Cayley transform of a unitary dilation group. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace QG.Scalar.Laboratory

private abbrev positiveTime : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)

private def decay (t : ℝ) : ℂ := (Real.exp (-t) : ℂ)

private theorem decay_continuous : Continuous decay := by unfold decay; fun_prop

private theorem decay_integrable : Integrable decay positiveTime :=
  Complex.ofRealCLM.integrable_comp (integrableOn_exp_neg_Ioi 0)

private theorem decay_integral_two :
    (∫ t, (Real.exp (-2*t) : ℂ) ∂positiveTime) = (1 : ℂ) / 2 := by
  have hi : Integrable (fun t : ℝ => Real.exp (-2*t)) positiveTime :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have h := Complex.ofRealCLM.integral_comp_comm hi
  have he : (∫ t, Real.exp (-2*t) ∂positiveTime) = (1 : ℝ) / 2 := by
    unfold positiveTime
    rw [integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0)]
    norm_num
  rw [he] at h
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using h

private def decayCorrelation (f : ℝ → ℂ) (s t : ℝ) : ℂ :=
  decay s * decay t * f (t-s)

private theorem decayCorrelation_integrable {f : ℝ → ℂ} (hf : Continuous f)
    (M : ℝ) (hM : ∀ t, ‖f t‖ ≤ M) :
    Integrable (Function.uncurry (decayCorrelation f)) (positiveTime.prod positiveTime) := by
  have hExp : Integrable (fun s : ℝ => Real.exp (-s)) positiveTime :=
    integrableOn_exp_neg_Ioi 0
  have hc : Continuous (Function.uncurry (decayCorrelation f)) := by
    exact ((decay_continuous.comp continuous_fst).mul
      (decay_continuous.comp continuous_snd)).mul (hf.comp (continuous_snd.sub continuous_fst))
  apply (hExp.mul_prod (hExp.mul_const M)).mono' hc.aestronglyMeasurable
  exact ae_of_all _ fun p => by
    change ‖decay p.1 * decay p.2 * f (p.2-p.1)‖ ≤ Real.exp (-p.1) * (Real.exp (-p.2) * M)
    simp only [decay, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_pos _).le, mul_assoc]
    gcongr
    exact hM _

private theorem decayCorrelation_tail (f : ℝ → ℂ) (s : ℝ) :
    (∫ t in Ioi s, decayCorrelation f s t) =
      (Real.exp (-2*s) : ℂ) * ∫ t, decay t * f t ∂positiveTime := by
  have he := (measurePreserving_add_right (volume : Measure ℝ) s).setIntegral_preimage_emb
    (Homeomorph.addRight s).measurableEmbedding (decayCorrelation f s) (Ioi s)
  have hs : (fun t : ℝ => t + s) ⁻¹' Ioi s = Ioi 0 := by
    ext t
    simp
  change (∫ t in (fun t : ℝ => t + s) ⁻¹' Ioi s, decayCorrelation f s (t+s)) = _ at he
  rw [hs] at he
  rw [← he, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    simp only [decayCorrelation, decay, add_sub_cancel_right]
    rw [← Complex.ofReal_mul, ← Real.exp_add,
      show -s + -(t+s) = -2*s + -t by ring, Real.exp_add, Complex.ofReal_mul, mul_assoc]

private def positiveTriangle : Set (ℝ × ℝ) := {p | p.1 < p.2}

private theorem positiveTriangle_measurable : MeasurableSet positiveTriangle :=
  measurableSet_lt measurable_fst measurable_snd

private theorem decayCorrelation_positive (f : ℝ → ℂ) :
    (∫ s, ∫ t, positiveTriangle.indicator (Function.uncurry (decayCorrelation f)) (s,t)
      ∂positiveTime ∂positiveTime) =
      (1 : ℂ) / 2 * ∫ t, decay t * f t ∂positiveTime := by
  have hsection (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      (∫ t, positiveTriangle.indicator (Function.uncurry (decayCorrelation f)) (s,t)
        ∂positiveTime) =
        (Real.exp (-2*s) : ℂ) * ∫ t, decay t * f t ∂positiveTime := by
    change (∫ t, (Ioi s).indicator (decayCorrelation f s) t ∂positiveTime) = _
    rw [integral_indicator measurableSet_Ioi]
    conv_lhs =>
      unfold positiveTime
      rw [Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_left.mpr (Ioi_subset_Ioi hs.le)]
    exact decayCorrelation_tail f s
  rw [show (∫ s, ∫ t, positiveTriangle.indicator (Function.uncurry (decayCorrelation f)) (s,t)
      ∂positiveTime ∂positiveTime) =
        ∫ s, (Real.exp (-2*s) : ℂ) * (∫ t, decay t * f t ∂positiveTime) ∂positiveTime from
      setIntegral_congr_fun measurableSet_Ioi hsection]
  rw [integral_mul_const, decay_integral_two]

private theorem decayCorrelation_negative (f : ℝ → ℂ) :
    (∫ t, ∫ s, positiveTriangleᶜ.indicator (Function.uncurry (decayCorrelation f)) (s,t)
      ∂positiveTime ∂positiveTime) =
      (1 : ℂ) / 2 * ∫ s, decay s * f (-s) ∂positiveTime := by
  have hsection (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      (∫ s, positiveTriangleᶜ.indicator (Function.uncurry (decayCorrelation f)) (s,t)
        ∂positiveTime) =
        (Real.exp (-2*t) : ℂ) * ∫ s, decay s * f (-s) ∂positiveTime := by
    have hi : (fun s => positiveTriangleᶜ.indicator (Function.uncurry (decayCorrelation f)) (s,t)) =
        (Ici t).indicator (fun s => decayCorrelation f s t) := by
      funext s
      by_cases hs : s < t <;> simp [positiveTriangle, hs, not_lt.mp]
    rw [hi, integral_indicator measurableSet_Ici]
    have hsub : Ici t ⊆ Ioi (0 : ℝ) := fun _ hs => (show 0 < t from ht).trans_le hs
    conv_lhs =>
      unfold positiveTime
      rw [Measure.restrict_restrict measurableSet_Ici,
        Set.inter_eq_left.mpr hsub]
    rw [integral_Ici_eq_integral_Ioi, ← decayCorrelation_tail (fun s => f (-s)) t]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by simp [decayCorrelation, neg_sub, mul_comm (decay s) (decay t)]
  rw [show (∫ t, ∫ s, positiveTriangleᶜ.indicator (Function.uncurry (decayCorrelation f)) (s,t)
      ∂positiveTime ∂positiveTime) =
        ∫ t, (Real.exp (-2*t) : ℂ) * (∫ s, decay s * f (-s) ∂positiveTime) ∂positiveTime from
      setIntegral_congr_fun measurableSet_Ioi hsection]
  rw [integral_mul_const, decay_integral_two]

/-- Splitting the positive quadrant at the diagonal and moving to the signed
time difference gives the exact two-sided correlation integral. -/
theorem decayCorrelation_split {f : ℝ → ℂ} (hf : Continuous f) (M : ℝ)
    (hM : ∀ t, ‖f t‖ ≤ M) :
    (∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
        (Real.exp (-s) : ℂ) * (Real.exp (-t) : ℂ) * f (t-s)) =
      ((∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * f t) +
        (∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * f (-t))) / 2 := by
  let F := Function.uncurry (decayCorrelation f)
  let P := positiveTriangle
  have hfI := decayCorrelation_integrable hf M hM
  have hP : MeasurableSet P := positiveTriangle_measurable
  have hpos : Integrable (P.indicator F) (positiveTime.prod positiveTime) :=
    hfI.integrableOn.integrable_indicator hP
  have hneg : Integrable (Pᶜ.indicator F) (positiveTime.prod positiveTime) :=
    hfI.integrableOn.integrable_indicator hP.compl
  change (∫ s, ∫ t, decayCorrelation f s t ∂positiveTime ∂positiveTime) =
    ((∫ t, decay t * f t ∂positiveTime) + (∫ t, decay t * f (-t) ∂positiveTime)) / 2
  calc
    _ = (∫ p, F p ∂positiveTime.prod positiveTime) := integral_integral hfI
    _ = (∫ p, P.indicator F p ∂positiveTime.prod positiveTime) +
        (∫ p, Pᶜ.indicator F p ∂positiveTime.prod positiveTime) := by
      rw [integral_indicator hP, integral_indicator hP.compl, integral_add_compl hP hfI]
    _ = _ := by
      rw [integral_prod _ hpos, integral_prod_symm _ hneg]
      change (∫ s, ∫ t, positiveTriangle.indicator F (s,t) ∂positiveTime ∂positiveTime) +
        (∫ t, ∫ s, positiveTriangleᶜ.indicator F (s,t) ∂positiveTime ∂positiveTime) = _
      rw [decayCorrelation_positive, decayCorrelation_negative]
      ring

/-- A strongly continuous group of complex unitary actions on a Hilbert
space, with the group law on all real times. -/
structure StrongUnitaryGroup (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  action : ℝ → (E ≃ₗᵢ[ℂ] E)
  zero : ∀ x, action 0 x = x
  add : ∀ s t x, action (s+t) x = action s (action t x)
  continuous_orbit : ∀ x, Continuous (fun t => action t x)

namespace StrongUnitaryGroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The Bochner resolvent at one on the positive-time ray. -/
def resolvent (U : StrongUnitaryGroup E) (x : E) : E :=
  ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) • U.action t x

/-- The unitary dilation Cayley transform on its full Hilbert domain. -/
def cayley (U : StrongUnitaryGroup E) (x : E) : E :=
  x - (2 : ℂ) • U.resolvent x

omit [CompleteSpace E] in
private theorem resolvent_integrable (U : StrongUnitaryGroup E) (x : E) :
    Integrable (fun t => decay t • U.action t x) positiveTime := by
  have hc := decay_continuous.smul (U.continuous_orbit x)
  apply (decay_integrable.norm.mul_const ‖x‖).mono' hc.aestronglyMeasurable
  exact ae_of_all _ fun t => by
    change ‖decay t • U.action t x‖ ≤ _
    rw [norm_smul, (U.action t).norm_map]

private theorem inner_integral_left {f : ℝ → E} (hf : Integrable f positiveTime) (y : E) :
    ⟪∫ t, f t ∂positiveTime, y⟫_ℂ = ∫ t, ⟪f t, y⟫_ℂ ∂positiveTime := by
  rw [← inner_conj_symm (∫ t, f t ∂positiveTime) y, ← integral_inner hf, ← integral_conj]
  simp_rw [inner_conj_symm]

omit [CompleteSpace E] in
private theorem orbit_inner_shift (U : StrongUnitaryGroup E) (x y : E) (s t : ℝ) :
    ⟪U.action s x, U.action t y⟫_ℂ = ⟪x, U.action (t-s) y⟫_ℂ := by
  have he : U.action t y = U.action s (U.action (t-s) y) := by
    rw [← U.add, show s+(t-s) = t by ring]
  rw [he, (U.action s).inner_map_map]

omit [CompleteSpace E] in
private theorem weighted_inner_shift (U : StrongUnitaryGroup E) (x y : E) (s t : ℝ) :
    ⟪decay s • U.action s x, decay t • U.action t y⟫_ℂ =
      decayCorrelation (fun u => ⟪x, U.action u y⟫_ℂ) s t := by
  simp only [inner_smul_left, inner_smul_right, orbit_inner_shift, decayCorrelation, decay,
    Complex.conj_ofReal, mul_assoc]
  rw [mul_left_comm]

/-- The inner product of two resolvent outputs is half the sum of the
two cross inner products. This is an equality in the complex scalars. -/
theorem resolvent_inner (U : StrongUnitaryGroup E) (x y : E) :
    ⟪U.resolvent x, U.resolvent y⟫_ℂ =
      (⟪x, U.resolvent y⟫_ℂ + ⟪U.resolvent x, y⟫_ℂ) / 2 := by
  let f (t : ℝ) := ⟪x, U.action t y⟫_ℂ
  have hf : Continuous f := (innerSL ℂ x).continuous.comp (U.continuous_orbit y)
  have hM (t : ℝ) : ‖f t‖ ≤ ‖x‖ * ‖y‖ := by
    simpa only [f, (U.action t).norm_map] using norm_inner_le_norm x (U.action t y)
  have hx := U.resolvent_integrable x
  have hy := U.resolvent_integrable y
  have hr : (∫ t, decay t * f t ∂positiveTime) = ⟪x, U.resolvent y⟫_ℂ := by
    change _ = ⟪x, ∫ t, decay t • U.action t y ∂positiveTime⟫_ℂ
    rw [← integral_inner hy]
    simp only [f, inner_smul_right]
  have hl : (∫ t, decay t * f (-t) ∂positiveTime) = ⟪U.resolvent x, y⟫_ℂ := by
    change _ = ⟪∫ t, decay t • U.action t x ∂positiveTime, y⟫_ℂ
    rw [inner_integral_left hx]
    apply integral_congr_ae
    exact ae_of_all _ fun t => by
      have ht := U.orbit_inner_shift x y t 0
      rw [U.zero, zero_sub] at ht
      simp only [inner_smul_left, f, decay, Complex.conj_ofReal, ht]
  calc
    _ = ∫ s, ⟪decay s • U.action s x, U.resolvent y⟫_ℂ ∂positiveTime :=
      inner_integral_left hx _
    _ = ∫ s, ∫ t, decayCorrelation f s t ∂positiveTime ∂positiveTime := by
      apply integral_congr_ae
      exact ae_of_all _ fun s => by
        change ⟪decay s • U.action s x, ∫ t, decay t • U.action t y ∂positiveTime⟫_ℂ = _
        rw [← integral_inner hy]
        simp only [weighted_inner_shift, f]
    _ = _ := by
      change (∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
        (Real.exp (-s) : ℂ) * (Real.exp (-t) : ℂ) * f (t-s)) = _
      rw [decayCorrelation_split hf (‖x‖ * ‖y‖) hM, ← hr, ← hl]
      rfl

/-- The full complex Gram is preserved by the Bochner Cayley transform;
the real and imaginary parts are both included in the identity. -/
theorem cayley_inner (U : StrongUnitaryGroup E) (x y : E) :
    ⟪U.cayley x, U.cayley y⟫_ℂ = ⟪x, y⟫_ℂ := by
  simp only [cayley, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    map_ofNat, U.resolvent_inner x y]
  ring

end StrongUnitaryGroup

/-- Lebesgue `L²` in the coordinate `u = log ξ`. The factor `exp u` in
`logFrequencyProfile` turns its measure into the physical weight `ξ dξ`. -/
abbrev LogFrequencyL2 := Lp ℂ 2 (volume : Measure ℝ)

/-- A positive-frequency amplitude in the logarithmic coordinate. -/
def logFrequencyProfile (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  (Real.exp u : ℂ) * f (Real.exp u)

private def logShift (t : ℝ) : C(ℝ, ℝ) :=
  ⟨fun u => u - t, continuous_id.sub continuous_const⟩

private theorem logShift_preserving (t : ℝ) :
    MeasurePreserving (logShift t) (volume : Measure ℝ) volume :=
  measurePreserving_add_right volume (-t)

private def logShiftIsometry (t : ℝ) : LogFrequencyL2 →ₗᵢ[ℂ] LogFrequencyL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (logShift t) (logShift_preserving t)

private theorem logShiftIsometry_zero (f : LogFrequencyL2) : logShiftIsometry 0 f = f := by
  have h : ⇑(logShift 0) = id := by ext u; simp [logShift]
  change Lp.compMeasurePreserving (logShift 0) _ f = f
  generalize logShift_preserving 0 = hm
  revert hm
  rw [h]
  exact fun _ => Lp.compMeasurePreserving_id_apply f

private theorem logShiftIsometry_add (s t : ℝ) (f : LogFrequencyL2) :
    logShiftIsometry (s + t) f = logShiftIsometry s (logShiftIsometry t f) := by
  have h : ⇑(logShift (s + t)) = (logShift t) ∘ (logShift s) := by
    ext u
    change u - (s + t) = u - s - t
    ring
  change Lp.compMeasurePreserving (logShift (s + t)) _ f =
    Lp.compMeasurePreserving (logShift s) _ (Lp.compMeasurePreserving (logShift t) _ f)
  generalize logShift_preserving (s + t) = hm
  revert hm
  rw [h]
  exact fun _ => Lp.compMeasurePreserving_comp_apply f (logShift_preserving t) (logShift_preserving s)

private def logShiftEquiv (t : ℝ) : LogFrequencyL2 ≃ₗᵢ[ℂ] LogFrequencyL2 :=
  LinearIsometryEquiv.ofSurjective (logShiftIsometry t) fun f =>
    ⟨logShiftIsometry (-t) f, by rw [← logShiftIsometry_add, add_neg_cancel,
      logShiftIsometry_zero]⟩

/-- Frequency dilation `f(ξ) ↦ exp(-t) f(exp(-t) ξ)` becomes translation
by `-t` after logarithmic reweighting. -/
def positiveFrequencyDilation : StrongUnitaryGroup LogFrequencyL2 where
  action := logShiftEquiv
  zero := logShiftIsometry_zero
  add := logShiftIsometry_add
  continuous_orbit f := by
    have h : Continuous logShift := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun p : ℝ × ℝ => p.2 - p.1)
      fun_prop
    exact continuous_const.compMeasurePreservingLp h logShift_preserving (by norm_num)

/-- The logarithmic coordinate preserves the complete complex pairing with
weight `ξ dξ` on the open positive-frequency ray. -/
theorem logFrequencyProfile_inner {f g : ℝ → ℂ}
    (hf : MemLp (logFrequencyProfile f) 2 volume)
    (hg : MemLp (logFrequencyProfile g) 2 volume) :
    ⟪hf.toLp _, hg.toLp _⟫_ℂ = ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * (conj (f ξ) * g ξ) := by
  rw [L2.inner_def, ← integral_comp_exp]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with u hu hv
  simp only [hu, hv, logFrequencyProfile, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
    Complex.real_smul]
  ring

/-- The complex Gram identity on the positive-frequency Hilbert space. -/
theorem positiveFrequencyDilation_cayley_inner (f g : LogFrequencyL2) :
    ⟪positiveFrequencyDilation.cayley f, positiveFrequencyDilation.cayley g⟫_ℂ =
      ⟪f, g⟫_ℂ :=
  positiveFrequencyDilation.cayley_inner f g

private theorem logShift_toLp_ae {f : ℝ → ℂ} (hf : MemLp f 2 volume) (t : ℝ) :
    positiveFrequencyDilation.action t (hf.toLp f) =ᵐ[volume] fun u => f (u - t) := by
  exact (Lp.coeFn_compMeasurePreserving _ (logShift_preserving t)).trans
    ((logShift_preserving t).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)

private def logResolvent (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ t, decay t * f (u - t) ∂positiveTime

private theorem logResolvent_ae {f : ℝ → ℂ} (hc : Continuous f) (hf : MemLp f 2 volume)
    (M : ℝ) (hb : ∀ u, ‖f u‖ ≤ M) :
    positiveFrequencyDilation.resolvent (hf.toLp f) =ᵐ[volume] logResolvent f := by
  let F : ℝ × ℝ → ℂ := fun p => decay p.1 * f (p.2 - p.1)
  have hF : Continuous F := (decay_continuous.comp continuous_fst).mul
    (hc.comp (continuous_snd.sub continuous_fst))
  have hF_bound (t u : ℝ) : ‖F (t,u)‖ ≤ ‖decay t‖ * M := by
    rw [show F (t,u) = decay t * f (u-t) from rfl, norm_mul]
    gcongr
    exact hb _
  have hdom := decay_integrable.norm.mul_const M
  have hF_int (s : Set ℝ) (hμs : volume s < ∞) :
      Integrable F (positiveTime.prod (volume.restrict s)) := by
    have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict s) :=
      integrableOn_const hμs.ne
    refine (hdom.mul_prod hconst).mono' hF.aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by simpa using hF_bound p.1 p.2
  let A := positiveFrequencyDilation.resolvent (hf.toLp f)
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s hs hμs
    let _ : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hμs⟩
    exact ((Lp.memLp A).restrict s).integrable (by norm_num)
  · intro s hs hμs
    exact (hF_int s hμs).integral_prod_right
  · intro s hs hμs
    let z : LogFrequencyL2 := indicatorConstLp 2 hs hμs.ne (1 : ℂ)
    have htest (v : LogFrequencyL2) : ⟪z, v⟫_ℂ = ∫ u in s, v u := by
      rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
      simp only [RCLike.inner_apply, map_one, mul_one]
    rw [← htest A]
    change ⟪z, positiveFrequencyDilation.resolvent (hf.toLp f)⟫_ℂ = _
    change ⟪z, ∫ t, decay t • positiveFrequencyDilation.action t (hf.toLp f)
      ∂positiveTime⟫_ℂ = _
    rw [← integral_inner (positiveFrequencyDilation.resolvent_integrable (hf.toLp f))]
    calc
      _ = ∫ t, (∫ u, F (t,u) ∂(volume.restrict s)) ∂positiveTime := by
        apply integral_congr_ae
        exact ae_of_all _ fun t => by
          change ⟪z, decay t • positiveFrequencyDilation.action t (hf.toLp f)⟫_ℂ = _
          rw [htest]
          apply setIntegral_congr_ae hs
          filter_upwards [Lp.coeFn_smul (decay t)
            (positiveFrequencyDilation.action t (hf.toLp f)), logShift_toLp_ae hf t]
            with u h₁ h₂ _
          rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]
      _ = _ := by
        change _ = ∫ u, (∫ t, F (t,u) ∂positiveTime) ∂(volume.restrict s)
        exact integral_integral_swap (hF_int s hμs)

/-- The pointwise positive-frequency image of the dilation Cayley transform. -/
def positiveFrequencyDipole (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  f ξ - 2 * ∫ t in Ioi (0 : ℝ), (Real.exp (-2*t) : ℂ) * f (Real.exp (-t) * ξ)

private theorem logFrequencyProfile_dipole (f : ℝ → ℂ) (u : ℝ) :
    logFrequencyProfile (positiveFrequencyDipole f) u =
      logFrequencyProfile f u - 2 * logResolvent (logFrequencyProfile f) u := by
  unfold logFrequencyProfile positiveFrequencyDipole logResolvent
  rw [mul_sub, ← mul_assoc, mul_comm (Real.exp u : ℂ) 2, mul_assoc, ← integral_const_mul]
  congr 2
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    change (Real.exp u : ℂ) * ((Real.exp (-2*t) : ℂ) * f (Real.exp (-t) * Real.exp u)) =
      (Real.exp (-t) : ℂ) * ((Real.exp (u-t) : ℂ) * f (Real.exp (u-t)))
    rw [sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp u) (Real.exp (-t)), Complex.ofReal_mul]
    have h : Real.exp (-2*t) = Real.exp (-t) * Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h, Complex.ofReal_mul]
    ring

/-- The pointwise frequency formula realizes the Hilbert Cayley transform. -/
theorem positiveFrequencyDilation_cayley_ae {f : ℝ → ℂ}
    (hc : Continuous (logFrequencyProfile f)) (hf : MemLp (logFrequencyProfile f) 2 volume)
    (M : ℝ) (hb : ∀ u, ‖logFrequencyProfile f u‖ ≤ M) :
    positiveFrequencyDilation.cayley (hf.toLp _) =ᵐ[volume]
      logFrequencyProfile (positiveFrequencyDipole f) := by
  let x := hf.toLp (logFrequencyProfile f)
  let y := positiveFrequencyDilation.resolvent x
  change ⇑(x - (2 : ℂ) • y) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_sub x ((2 : ℂ) • y), Lp.coeFn_smul (2 : ℂ) y,
    logResolvent_ae hc hf M hb, hf.coeFn_toLp] with u h₁ h₂ h₃ h₄
  rw [logFrequencyProfile_dipole]
  change y u = _ at h₃
  change x u = _ at h₄
  rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, h₄, smul_eq_mul]

/-- The dipole frequency formula preserves the full complex Gram with
weight `ξ dξ`. Each input has a continuous bounded log representative in
Lebesgue `L²`; the output has finite weighted norm by the Cayley identity. -/
theorem positiveFrequencyDipole_inner {f g : ℝ → ℂ}
    (hcf : Continuous (logFrequencyProfile f)) (hcg : Continuous (logFrequencyProfile g))
    (hf : MemLp (logFrequencyProfile f) 2 volume)
    (hg : MemLp (logFrequencyProfile g) 2 volume)
    (Mf Mg : ℝ) (hbf : ∀ u, ‖logFrequencyProfile f u‖ ≤ Mf)
    (hbg : ∀ u, ‖logFrequencyProfile g u‖ ≤ Mg) :
    (∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) *
      (conj (positiveFrequencyDipole f ξ) * positiveFrequencyDipole g ξ)) =
    ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * (conj (f ξ) * g ξ) := by
  let xf := positiveFrequencyDilation.cayley (hf.toLp _)
  let xg := positiveFrequencyDilation.cayley (hg.toLp _)
  have ef := positiveFrequencyDilation_cayley_ae hcf hf Mf hbf
  have eg := positiveFrequencyDilation_cayley_ae hcg hg Mg hbg
  have hF := (Lp.memLp xf).ae_eq ef
  have hG := (Lp.memLp xg).ae_eq eg
  rw [← logFrequencyProfile_inner hF hG, ← logFrequencyProfile_inner hf hg]
  rw [show hF.toLp _ = xf from Lp.ext (hF.coeFn_toLp.trans ef.symm),
    show hG.toLp _ = xg from Lp.ext (hG.coeFn_toLp.trans eg.symm)]
  exact positiveFrequencyDilation_cayley_inner _ _

end QG.Scalar.Laboratory
