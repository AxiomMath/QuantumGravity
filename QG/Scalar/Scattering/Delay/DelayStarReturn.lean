import QG.Scalar.Scattering.Delay.DelayStarPhase

/-! The screened rest return with unchanged Cartesian spectator variables. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.RadialDelay Canonical.LogMass

variable {c : Constants} {x : Realized c}
set_option maxHeartbeats 700000

open private RestBase SpectatorRest spectatorRestVolume restBaseVolume restAssoc
  restAssoc_preserving occupationCoordinates_cartesian_quasi
  measurable_radialReconstruct_with_parameter memLp_two_of_lintegral_sq
  from QG.Scalar.Scattering.Radial.RadialSpectator
open private lintegral_spinColumn_norm_sq from QG.Scalar.Scattering.Radial.OccupationRadialBounds

private abbrev PairWithSpectators (n : ℕ) := Shell n × Shell 2

private def activeCartesianVolume (n : ℕ) : Measure (PairWithSpectators n) :=
  (volume : Measure (Shell n)).prod volume

private def activeRestCoordinates (c : Constants) (ϑ : Cutoff) (n : ℕ)
    (z : PairWithSpectators n) : SpectatorRest 0 n :=
  (restAssoc 0 n).symm (z.1, occupationLogMassCoordinates ϑ (n := 0) (c.hbar • z.2))

private theorem activeRestCoordinates_quasi (c : Constants) (ϑ : Cutoff) (n : ℕ) :
    QuasiMeasurePreserving (activeRestCoordinates c ϑ n) (activeCartesianVolume n)
      (spectatorRestVolume 0 n) :=
  ((restAssoc_preserving 0 n).symm (restAssoc 0 n)).quasiMeasurePreserving.comp
    (QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id _)
      (occupationCoordinates_cartesian_quasi c ϑ 0))

private abbrev RestColumn (n : ℕ) := Spins 2 → Lp ℂ 2 (spectatorRestVolume 0 n)

private def RestColumnScreened (n : ℕ) (U : RestColumn n) : Prop :=
  ∀ᵐ z ∂spectatorRestVolume 0 n, SpinScreened z.1.2.2 (fun i => U i z)

private def spectatorRestReturn (c : Constants) (ϑ : Cutoff) (n : ℕ)
    (U : RestColumn n)
    (z : PairWithSpectators n) (i : Spins 2) : ℂ :=
  radialReconstruct (c.hbar • z.2) (fun j => U j (activeRestCoordinates c ϑ n z)) i /
    (jac c (c.hbar • z.2) : ℂ)

private theorem spectatorRestReturn_measurable (c : Constants) (ϑ : Cutoff) (n : ℕ)
    (U : RestColumn n) (i : Spins 2) :
    Measurable (fun z => spectatorRestReturn c ϑ n U z i) := by
  let p (z : PairWithSpectators n) : Shell 2 := c.hbar • z.2
  have hp : Measurable p := (measurable_const_smul _).comp measurable_snd
  refine (measurable_radialReconstruct_with_parameter (m := 0) hp
    (fun j => (Lp.stronglyMeasurable (U j)).measurable.comp
      (activeRestCoordinates_quasi c ϑ n).measurable) i).div ?_
  unfold jac
  fun_prop

/-- The physical return preserves the squared joint (L^2) norm summed
over screened spin columns. No spectator normalization is introduced. -/
private theorem spectatorRestReturn_normSq (c : Constants) (ϑ : Cutoff) (n : ℕ)
    (U : RestColumn n)
    (hU : RestColumnScreened n U) :
    (∫⁻ z, ENNReal.ofReal (∑ i, ‖spectatorRestReturn c ϑ n U z i‖ ^ 2) ∂activeCartesianVolume n) =
      ∫⁻ z, ENNReal.ofReal (∑ i, ‖U i z‖ ^ 2) ∂spectatorRestVolume 0 n := by
  let e : SpectatorRest 0 n ≃ᵐ Shell n × OccupationLogMassSpace 0 := restAssoc 0 n
  let ν : Measure (Shell n) := volume
  let A (z : PairWithSpectators n) := ENNReal.ofReal (∑ i, ‖spectatorRestReturn c ϑ n U z i‖ ^ 2)
  let B (z : Shell n × OccupationLogMassSpace 0) := ENNReal.ofReal (∑ i, ‖U i (e.symm z)‖ ^ 2)
  have hA : Measurable A := (Finset.measurable_sum _ fun i _ =>
    (spectatorRestReturn_measurable c ϑ n U i).norm.pow_const _).ennreal_ofReal
  have hB : Measurable B := (Finset.measurable_sum _ fun i _ =>
    ((Lp.stronglyMeasurable (U i)).measurable.comp e.symm.measurable).norm.pow_const _).ennreal_ofReal
  have he : MeasurePreserving e.symm (ν.prod (occupationLogMassProduct 0)) (spectatorRestVolume 0 n) :=
    (restAssoc_preserving 0 n).symm e
  have hs : ∀ᵐ z : Shell n × OccupationLogMassSpace 0 ∂ν.prod (occupationLogMassProduct 0),
      SpinScreened z.2.1.2 (fun i => U i (e.symm z)) :=
    he.quasiMeasurePreserving.ae hU
  have hface := ae_ae_of_ae_prod hs
  change (∫⁻ z, A z ∂ν.prod volume) = _
  calc
    _ = ∫⁻ k, ∫⁻ p, A (k,p) := lintegral_prod _ hA.aemeasurable
    _ = ∫⁻ k, ∫⁻ z, B (k,z) ∂occupationLogMassProduct 0 := by
      apply lintegral_congr_ae
      filter_upwards [hface] with k hk
      let a (z : OccupationLogMassSpace 0) (i : Spins 2) := U i (e.symm (k,z))
      have ha (i : Spins 2) : Measurable (fun z => a z i) :=
        (Lp.stronglyMeasurable (U i)).measurable.comp
          (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
      have h := lintegral_occupationRadialReturn_cartesian_norm_sq c ϑ 0 (a := a) ha hk
      exact h
    _ = ∫⁻ z, B z ∂ν.prod (occupationLogMassProduct 0) := (lintegral_prod _ hB.aemeasurable).symm
    _ = _ := by
      exact he.lintegral_comp_emb e.symm.measurableEmbedding
        (fun z : SpectatorRest 0 n => ENNReal.ofReal (∑ i, ‖U i z‖ ^ 2))

private theorem spectatorRestReturn_memLp (c : Constants) (ϑ : Cutoff) (n : ℕ)
    (U : RestColumn n)
    (hU : RestColumnScreened n U)
    (i : Spins 2) : MemLp (fun z => spectatorRestReturn c ϑ n U z i) 2 (activeCartesianVolume n) := by
  apply memLp_two_of_lintegral_sq (spectatorRestReturn_measurable c ϑ n U i).aemeasurable
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (∑ j, ‖spectatorRestReturn c ϑ n U z j‖ ^ 2)
        ∂activeCartesianVolume n :=
      lintegral_mono fun z => ENNReal.ofReal_le_ofReal
        (Finset.single_le_sum (f := fun j => ‖spectatorRestReturn c ϑ n U z j‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    _ = ∫⁻ z, ENNReal.ofReal (∑ j, ‖U j z‖ ^ 2) ∂spectatorRestVolume 0 n :=
      spectatorRestReturn_normSq c ϑ n U hU
    _ < ∞ := by
      rw [lintegral_spinColumn_norm_sq (μ := spectatorRestVolume 0 n) (J := Spins 2)
        (f := fun z j => U j z) (fun j => Lp.memLp (U j))]
      exact ENNReal.ofReal_lt_top

private def spectatorRestReturnLp (c : Constants) (ϑ : Cutoff) (n : ℕ)
    (U : RestColumn n)
    (hU : RestColumnScreened n U)
    (i : Spins 2) : Lp ℂ 2 (activeCartesianVolume n) :=
  (spectatorRestReturn_memLp c ϑ n U hU i).toLp _

private theorem spectatorRestReturnLp_norm_le (c : Constants) (ϑ : Cutoff) (n : ℕ)
    (U : RestColumn n)
    (hU : RestColumnScreened n U)
    (i : Spins 2) : ‖spectatorRestReturnLp c ϑ n U hU i‖ ^ 2 ≤ ∑ j, ‖U j‖ ^ 2 := by
  let f : PairWithSpectators n → ℂ := fun z => spectatorRestReturn c ϑ n U z i
  have hf : MemLp f 2 (activeCartesianVolume n) := spectatorRestReturn_memLp c ϑ n U hU i
  change ‖hf.toLp f‖ ^ 2 ≤ ∑ j, ‖U j‖ ^ 2
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun j _ => sq_nonneg ‖U j‖)).mp
  have hnorm : ENNReal.ofReal (‖hf.toLp f‖ ^ 2) =
      ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂activeCartesianVolume n := by
    rw [← Recognition.sqRepEq hf, Recognition.sqNorm hf]
    exact ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow (by decide))
      (Eventually.of_forall fun z => sq_nonneg ‖f z‖)
  calc
    _ = _ := hnorm
    _ ≤ ∫⁻ z, ENNReal.ofReal (∑ j, ‖spectatorRestReturn c ϑ n U z j‖ ^ 2)
        ∂activeCartesianVolume n :=
      lintegral_mono fun z => ENNReal.ofReal_le_ofReal
        (Finset.single_le_sum (f := fun j => ‖spectatorRestReturn c ϑ n U z j‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    _ = ∫⁻ z, ENNReal.ofReal (∑ j, ‖U j z‖ ^ 2) ∂spectatorRestVolume 0 n :=
      spectatorRestReturn_normSq c ϑ n U hU
    _ = _ := by
      rw [lintegral_spinColumn_norm_sq (μ := spectatorRestVolume 0 n) (J := Spins 2)
        (f := fun z j => U j z) (fun j => Lp.memLp (U j))]
      simp only [Lp.toLp_coeFn]

open private maskedStarRestLp from QG.Scalar.Scattering.Delay.DelayStarPhase
open private maskedSpectator from QG.Scalar.Scattering.Delay.DelayStarSections
open private measurableSet_spinScreened ae_radialProductOperator_screen
  from QG.Scalar.Scattering.Radial.OccupationRadialValid

private theorem maskedStarRestLp_screen (ϑ : Cutoff) (W : Windows) (n : ℕ)
    (v : x.H.E) (a : Spins n) :
    ∀ᵐ z ∂spectatorRestVolume 0 n, SpinScreened z.1.2.2 (fun i => maskedStarRestLp ϑ W n v a i z) := by
  let e := restAssoc 0 n
  let ν : Measure (Shell n) := volume
  let μ := occupationLogMassProduct 0
  let f := maskedStarRestLp ϑ W n v a
  have he := (restAssoc_preserving 0 n).symm e
  have hrep : ∀ᵐ z ∂ν.prod μ, ∀ i : Spins 2,
      f i (e.symm z) = delayMaskedSpectatorRestWave ϑ W n v a (e.symm z) i :=
    he.quasiMeasurePreserving.ae (ae_all_iff.mpr fun i =>
      (delayMaskedSpectatorRestWave_memLp ϑ W n v a i).coeFn_toLp)
  have hset := measurableSet_spinScreened
    (measurable_snd.comp measurable_fst |>.comp
      (measurable_snd : Measurable (Prod.snd : Shell n × OccupationLogMassSpace 0 → _)))
    (fun i => (Lp.stronglyMeasurable (f i)).measurable.comp e.symm.measurable)
  have hh : ∀ᵐ z : Shell n × OccupationLogMassSpace 0 ∂ν.prod μ,
      SpinScreened z.2.1.2 (fun i => f i (e.symm z)) := by
    apply (ae_prod_iff_ae_ae hset).mpr
    filter_upwards [delayMaskedSpectator_star_domain W ϑ n v a, ae_ae_of_ae_prod hrep]
      with k hk hfk
    filter_upwards [hfk, occupationRestWave_screen_of_ordered c ϑ 0 hk.1] with z hf hs
    change SpinScreened z.1.2 (fun i => f i (e.symm (k,z)))
    rw [funext hf]
    exact hs
  exact (restAssoc_preserving 0 n).quasiMeasurePreserving.ae hh

private theorem productRadialPhase_screen (ϑ : Cutoff) (n : ℕ) (t : ℝ)
    (U : RestColumn n)
    (hU : RestColumnScreened n U) :
    ∀ᵐ z ∂spectatorRestVolume 0 n, SpinScreened z.1.2.2
      (fun i => productRadialPhase ϑ (measurable_fst.comp measurable_snd :
        Measurable (fun b : Shell n × RestBase 0 => b.2.1)) t (U i) z) := by
  let h := (measurable_fst.comp measurable_snd :
    Measurable (fun b : Shell n × RestBase 0 => b.2.1))
  filter_upwards [hU, ae_all_iff.mpr fun i => productRadialPhase_ae ϑ h t (U i)] with z hz he
  rw [funext he]
  exact spinScreened_const_mul _ hz

private def maskedStarRestEvolution (ϑ : Cutoff) (W : Windows) (n : ℕ) (v : x.H.E)
    (a : Spins n) (t : ℝ) (i : Spins 2) : Lp ℂ 2 (spectatorRestVolume 0 n) :=
  productRadialConjugate ϑ (measurable_fst.comp measurable_snd :
    Measurable (fun b : Shell n × RestBase 0 => b.2.1)) (starRadialOperator ϑ) (t / c.hbar)
      (maskedStarRestLp ϑ W n v a i)

private theorem maskedStarRestEvolution_screen (ϑ : Cutoff) (W : Windows) (n : ℕ)
    (v : x.H.E) (a : Spins n) (t : ℝ) :
    ∀ᵐ z ∂spectatorRestVolume 0 n, SpinScreened z.1.2.2
      (fun i => maskedStarRestEvolution ϑ W n v a t i z) := by
  let μ := (volume : Measure (Shell n)).prod (restBaseVolume 0)
  let h := (measurable_fst.comp measurable_snd :
    Measurable (fun b : Shell n × RestBase 0 => b.2.1))
  have h₁ := productRadialPhase_screen ϑ n (t / c.hbar) _ (maskedStarRestLp_screen ϑ W n v a)
  have h₂ := ae_radialProductOperator_screen (μ := μ) (measurable_snd.comp measurable_snd :
    Measurable (fun b : Shell n × RestBase 0 => b.2.2)) (starRadialOperator ϑ) _ h₁
  exact productRadialPhase_screen ϑ n (-(t / c.hbar)) _ h₂

private def maskedStarRestDifference (ϑ : Cutoff) (W : Windows) (n : ℕ) (v : x.H.E)
    (a : Spins n) (out : Bool) (t : ℝ) (i : Spins 2) : Lp ℂ 2 (spectatorRestVolume 0 n) :=
  maskedStarRestEvolution ϑ W n v a t i - (if out then Complex.I else -Complex.I) •
    maskedStarRestLp ϑ W n v a i

private theorem maskedStarRestDifference_screen (ϑ : Cutoff) (W : Windows) (n : ℕ)
    (v : x.H.E) (a : Spins n) (out : Bool) (t : ℝ) :
    ∀ᵐ z ∂spectatorRestVolume 0 n, SpinScreened z.1.2.2
      (fun i => maskedStarRestDifference ϑ W n v a out t i z) := by
  let A := maskedStarRestEvolution ϑ W n v a t
  let B := maskedStarRestLp ϑ W n v a
  let σ : ℂ := if out then Complex.I else -Complex.I
  filter_upwards [maskedStarRestEvolution_screen ϑ W n v a t, maskedStarRestLp_screen ϑ W n v a,
    ae_all_iff.mpr fun i => Lp.coeFn_sub (A i) (σ • B i),
    ae_all_iff.mpr fun i => Lp.coeFn_smul σ (B i)] with z hA hB hsub hsmul
  have h (i : Spins 2) : maskedStarRestDifference ϑ W n v a out t i z =
      A i z + -σ * B i z := by
    change (A i - σ • B i) z = _
    rw [hsub i, Pi.sub_apply, hsmul i, Pi.smul_apply, smul_eq_mul, neg_mul, sub_eq_add_neg]
  rw [funext h]
  intro j k
  exact Boson.screen_add (hA j k) (spinScreened_const_mul (-σ) hB j k)

/-- The signed convergence survives exact screened reconstruction to
physical Cartesian variables. -/
theorem delayMaskedStar_return_tendsto (ϑ : Cutoff) (W : Windows) (n : ℕ)
    (v : x.H.E) (a : Spins n) (out : Bool) (i : Spins 2) :
    Tendsto (fun t => spectatorRestReturnLp c ϑ n (maskedStarRestDifference ϑ W n v a out t)
      (maskedStarRestDifference_screen ϑ W n v a out t) i) (times out) (𝓝 0) := by
  have hdiff (j : Spins 2) :
      Tendsto (fun t => maskedStarRestDifference ϑ W n v a out t j) (times out) (𝓝 0) := by
    have h : Tendsto (fun t => maskedStarRestEvolution ϑ W n v a t j) (times out)
        (𝓝 ((if out then Complex.I else -Complex.I) • maskedStarRestLp ϑ W n v a j)) :=
      delayMaskedStar_rest_tendsto ϑ W n v a j out
    have hz := h.sub (tendsto_const_nhds (x :=
      (if out then Complex.I else -Complex.I) • maskedStarRestLp ϑ W n v a j))
    simpa only [maskedStarRestDifference, sub_self] using hz
  have hb := tendsto_finsetSum Finset.univ fun j _ => (hdiff j).norm.pow 2
  simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero] at hb
  let R (t : ℝ) := spectatorRestReturnLp c ϑ n _ (maskedStarRestDifference_screen ϑ W n v a out t) i
  have hs : Tendsto (fun t => ‖R t‖ ^ 2) (times out) (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun t =>
      spectatorRestReturnLp_norm_le c ϑ n _ (maskedStarRestDifference_screen ϑ W n v a out t) i) hb
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

end QG.Scalar.Scattering
