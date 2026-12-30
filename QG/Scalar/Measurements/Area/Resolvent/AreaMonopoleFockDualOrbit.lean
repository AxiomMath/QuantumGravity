import QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockClosability
import QG.Scalar.Measurements.Area.Resolvent.AreaScalarDualKernel
import QG.Witness.Flags

/-! The ordinary scalar modular orbit and its bounded commutant integral. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open private volume_ac tomita_congr from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitTomita
open private lp_sq from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitGraphCore
open private half_on_real from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockComplement
open private fockWeyl_eq from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockPairedDensity

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

private abbrev Freq (c : Constants) := Lp ℂ 2 (areaMonopoleLogitMeasure c)

private def fockLogitPhase (s p : ℝ) : ℂ := cis ((2 * Real.pi * p) * s)

private theorem phase_norm (s p : ℝ) : ‖fockLogitPhase s p‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private theorem phase_continuous_left (p : ℝ) : Continuous (fun s => fockLogitPhase s p) := by
  unfold fockLogitPhase cis
  fun_prop

private theorem phase_continuous_right (s : ℝ) : Continuous (fockLogitPhase s) := by
  unfold fockLogitPhase cis
  fun_prop

private theorem phase_reflect (s p : ℝ) : conj (fockLogitPhase s (-p)) = fockLogitPhase s p := by
  rw [fockLogitPhase, cis, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

private theorem phase_mem (s : ℝ) (u : Freq c) :
    MemLp (fun p => fockLogitPhase s p * u p) 2 (areaMonopoleLogitMeasure c) := by
  refine (Lp.memLp u).of_le_mul (c := 1)
    ((phase_continuous_right s).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) ?_
  exact ae_of_all _ fun p => by rw [norm_mul, phase_norm]

private def phaseLp (s : ℝ) (u : Freq c) : Freq c := (phase_mem s u).toLp _

private theorem phaseLp_continuous (u : Freq c) : Continuous (fun s => phaseLp s u) := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  let f (r p : ℝ) := fockLogitPhase r p * u p - fockLogitPhase s p * u p
  have hf (r : ℝ) : MemLp (f r) 2 (areaMonopoleLogitMeasure c) :=
    (phase_mem r u).sub (phase_mem s u)
  have hlim := QG.Witness.flagIntegral (Lp.memLp u) (l := 𝓝 s) (e := f)
    (.of_forall fun r => (hf r).aestronglyMeasurable.norm.pow 2)
    (.of_forall fun r => ae_of_all _ fun p => by
      dsimp only [f]
      exact (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_mul, phase_norm, phase_norm, one_mul, two_mul]))
    (ae_of_all _ fun p => by
      have h := (phase_continuous_left p).tendsto s
      simpa only [f, sub_self] using (h.mul_const (u p)).sub (tendsto_const_nhds (x := fockLogitPhase s p * u p)))
  apply QG.Witness.limitOfSquare ?_ hlim
  apply Eventually.of_forall
  intro r
  have he : phaseLp r u - phaseLp s u = (hf r).toLp (f r) := by
    apply Lp.ext
    exact (Lp.coeFn_sub _ _).trans
      (((phase_mem r u).coeFn_toLp.sub (phase_mem s u).coeFn_toLp).trans (hf r).coeFn_toLp.symm)
  rw [he, lp_sq]

private theorem real_of_fixed (B : FlatInverse e H I) (t : ℝ) {u : AreaMonopoleOneBody B t}
    (h : (u, u) ∈ areaMonopolePhysicalLogitTomitaGraph B t) :
    u ∈ areaMonopolePhysicalLogitRealSpan B t := by
  rw [areaMonopolePhysicalLogitTomitaGraph_eq] at h
  obtain ⟨⟨a, b⟩, ⟨ha, _⟩, he⟩ := h
  change (a + Complex.I • b, a - Complex.I • b) = (u, u) at he
  have hI : Complex.I • b = -(Complex.I • b) :=
    add_left_cancel ((congrArg Prod.fst he).trans (by simpa only [sub_eq_add_neg] using
      (congrArg Prod.snd he).symm))
  have hz : (2 : ℂ) • (Complex.I • b) = 0 := by
    rw [two_smul, add_eq_zero_iff_eq_neg]
    exact hI
  have hb : b = 0 := by
    have hI₀ := (smul_eq_zero.mp hz).resolve_left (by norm_num : (2 : ℂ) ≠ 0)
    exact (smul_eq_zero.mp hI₀).resolve_left Complex.I_ne_zero
  have hae : a = u := by
    simpa only [hb, smul_zero, add_zero] using (congrArg Prod.fst he)
  rwa [hae] at ha

/-- The actual real scalar displacement orbit under frequency multiplication
by `exp(i (2πp) s)`. -/
def areaMonopoleFockRealOrbit (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (s : ℝ) : areaMonopolePhysicalLogitRealSpan B t := by
  let U := areaMonopoleLogitPhysicalEquiv B t
  let f := U.symm (u : AreaMonopoleOneBody B t)
  let v := U (phaseLp s f)
  refine ⟨v, real_of_fixed B t ?_⟩
  apply (areaMonopolePhysicalLogitTomitaGraph_mem_iff B t v v).mpr
  change U.symm (U (phaseLp s f)) =ᵐ[volume] areaMonopoleLogitTomita (U.symm (U (phaseLp s f)))
  rw [LinearIsometryEquiv.symm_apply_apply]
  have hu : f =ᵐ[volume] areaMonopoleLogitTomita f :=
    (areaMonopolePhysicalLogitTomitaGraph_mem_iff B t _ _).mp (areaMonopoleFockRealLabel_fixed B t u)
  have hLp := (volume_ac c).ae_eq (phase_mem s f).coeFn_toLp
  refine hLp.trans ((?_ : (fun p => fockLogitPhase s p * f p) =ᵐ[volume]
    areaMonopoleLogitTomita (fun p => fockLogitPhase s p * f p)).trans (tomita_congr hLp).symm)
  filter_upwards [hu] with p hp
  change fockLogitPhase s p * f p = conj (fockLogitPhase s (-p) * f (-p))
  change f p = conj (f (-p)) at hp
  rw [map_mul, phase_reflect, ← hp]

theorem areaMonopoleFockRealOrbit_ae (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (s : ℝ) :
    (areaMonopoleLogitPhysicalEquiv B t).symm (areaMonopoleFockRealOrbit B t u s) =ᵐ[volume]
      fun p => fockLogitPhase s p * (areaMonopoleLogitPhysicalEquiv B t).symm u p := by
  let U := areaMonopoleLogitPhysicalEquiv B t
  change U.symm (U (phaseLp s (U.symm u))) =ᵐ[volume] _
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact (volume_ac c).ae_eq (phase_mem s (U.symm u)).coeFn_toLp

/-- The complementary ordinary scalar orbit is the positive half-power of
the real modular orbit, on the covariance measure of the installed factor. -/
theorem areaMonopoleFockComplementOrbit_ae (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (s : ℝ) :
    (areaMonopoleLogitPhysicalEquiv B t).symm (areaMonopolePhysicalLogitModularConj B t
      (areaMonopoleFockRealOrbit B t u s)) =ᵐ[volume] fun p =>
      (areaMonopoleLogitHalf p : ℂ) * fockLogitPhase s p * (areaMonopoleLogitPhysicalEquiv B t).symm u p := by
  let U := areaMonopoleLogitPhysicalEquiv B t
  let a := areaMonopoleFockRealOrbit B t u s
  let g := areaMonopolePhysicalLogitModularConj B t a
  have he := (areaMonopolePhysicalLogitMulGraph_mem_iff B t _ a g).mp (half_on_real B t a)
  refine he.trans ?_
  filter_upwards [areaMonopoleFockRealOrbit_ae B t u s] with p hp
  change (areaMonopoleLogitHalf p : ℂ) * U.symm a p = _
  rw [hp, mul_assoc]

private theorem complement_amp_continuous (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) :
    Continuous (fun s => ampLp (frameRep (areaMonopolePhysicalLogitModularConj B t
      (areaMonopoleFockRealOrbit B t u s)))) := by
  let U := areaMonopoleLogitPhysicalEquiv B t
  let a (s : ℝ) := areaMonopolePhysicalLogitModularConj B t (areaMonopoleFockRealOrbit B t u s)
  have ha (s : ℝ) : ampLp (frameRep (a s)) = (a s : RealFrameAmbient) :=
    frameRep_ext (frameRep_ampLp (areaMonopoleFockAmp_valid B t (a s)))
  change Continuous (fun s => ampLp (frameRep (a s)))
  simp_rw [ha]
  exact continuous_subtype_val.comp ((areaMonopolePhysicalLogitModularConj B t).continuous.comp
    (U.continuous.comp (phaseLp_continuous (U.symm u))))

private theorem complement_weyl_continuous (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (v : x.H.E) :
    Continuous (fun s => areaMonopoleFockComplementWeyl B t (areaMonopoleFockRealOrbit B t u s) v) := by
  let a (s : ℝ) := areaMonopolePhysicalLogitModularConj B t (areaMonopoleFockRealOrbit B t u s)
  let f (s : ℝ) := frameRep (a s)
  have hf (s : ℝ) := areaMonopoleFockAmp_valid B t (a s)
  change Continuous (fun s => x.F.D (f s) v)
  have he (s : ℝ) : x.F.D (f s) = (faceFockSectors x.F).displacement (f s) := fockWeyl_eq (hf s)
  simp_rw [he]
  rw [continuous_iff_continuousAt]
  intro s
  exact (faceFockSectors x.F).displacement_tendsto hf (hf s)
    ((complement_amp_continuous B t u).tendsto s) v

/-- The Bochner integral of the actual complementary ordinary Weyls
along the real scalar modular orbit. -/
def areaMonopoleFockDualTrial (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (s : ℝ) : Op x.H :=
  areaWeightedOrbit (fun r => areaMonopoleFockComplementWeyl B t (areaMonopoleFockRealOrbit B t u r))
    (fun v => (complement_weyl_continuous B t u v).aestronglyMeasurable)
    (areaScalarDualKernel s) (areaScalarDualKernel_integrable s)

/-- The ordinary trial commutes with the entire installed scalar double commutant. -/
theorem areaMonopoleFockDualTrial_mem (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (s : ℝ) :
    areaMonopoleFockDualTrial B t u s ∈ commutant (generated (areaMonopoleOrdinaryWeyls B t)) := by
  intro T hT
  apply areaWeightedOrbit_commute
  intro r
  exact (hT _ (areaMonopoleFockComplementWeyl_mem B t (areaMonopoleFockRealOrbit B t u r))).symm

/-- The operator norm bound of the ordinary weighted commutant trial. -/
theorem areaMonopoleFockDualTrial_norm_le (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (s : ℝ) :
    ‖areaMonopoleFockDualTrial B t u s‖ ≤ Real.sqrt s / 2 :=
  (areaWeightedOrbit_norm_le _ _ _ _).trans_eq (areaScalarDualKernel_integral_norm s)

end QG.Scalar.Laboratory
