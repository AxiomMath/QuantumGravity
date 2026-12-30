import QG.Scalar.Scattering.Delay.DelayStarForms

/-! Bounded linear active columns and their screened return. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.RadialDelay Canonical.LogMass

variable {c : Constants} {x : Realized c}

open private ActiveColumn from QG.Scalar.Scattering.Delay.DelayStarSchur
open private AllActiveColumns from QG.Scalar.Scattering.Delay.DelayStarQuartic
open private rawActiveColumns starActiveColumns rawActiveColumns_ae starActiveColumns_ae
  from QG.Scalar.Scattering.Delay.DelayStarForms
open private maskedStarRestLp spectatorRestActiveMomentum spectatorRestActiveMomentum_volume
  from QG.Scalar.Scattering.Delay.DelayStarPhase
open private PairWithSpectators activeCartesianVolume activeRestCoordinates activeRestCoordinates_quasi
  spectatorRestReturn spectatorRestReturnLp spectatorRestReturn_memLp spectatorRestReturnLp_norm_le
  RestColumn RestColumnScreened maskedStarRestLp_screen from QG.Scalar.Scattering.Delay.DelayStarReturn
open private maskedStarRestLp_return maskedStarRestOp_return from QG.Scalar.Scattering.Delay.DelayStarCartesian
open private restWave_of_shell_add restWave_of_shell_smul
  from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private RestBase SpectatorRest spectatorRestVolume restBaseVolume restAssoc restAssoc_preserving
  append_swap_volume_preserving lintegral_cartesian_spectator_norm from QG.Scalar.Scattering.Radial.RadialSpectator
open private maskedSpectator maskedSpectator_cartesian_norm_le from QG.Scalar.Scattering.Delay.DelayStarSections
open private lintegral_spinColumn_norm_sq from QG.Scalar.Scattering.Radial.OccupationRadialBounds
open private lintegral_sector_norm_sq_eq_diag from QG.Scalar.Scattering.Radial.OccupationRadialSector
open private radialReconstruct_pointwise_add radialReconstruct_pointwise_smul ae_radialProductOperator_screen
  from QG.Scalar.Scattering.Radial.OccupationRadialValid

set_option maxHeartbeats 1000000

private def maskedRestFullMomentum (c : Constants) (ϑ : Cutoff) (n : ℕ)
    (z : SpectatorRest 0 n) : Shell (2+n) :=
  Fin.append (c.hbar⁻¹ • spectatorRestActiveMomentum ϑ n z) z.1.1

private theorem maskedRestFullMomentum_quasi (c : Constants) (ϑ : Cutoff) (n : ℕ) :
    QuasiMeasurePreserving (maskedRestFullMomentum c ϑ n) (spectatorRestVolume 0 n) volume :=
  (append_swap_volume_preserving 2 n).quasiMeasurePreserving.comp
    ((QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id (volume : Measure (Shell n)))
      (quasiMeasurePreserving_smul (volume : Measure (Shell 2)) (inv_ne_zero c.quantum.ne'))).comp
        (spectatorRestActiveMomentum_volume ϑ n))

private def maskedRestInputLinear (ϑ : Cutoff) (W : Windows) (n : ℕ) (a : Spins n) :
    x.H.E →ₗ[ℂ] RestColumn n where
  toFun v := maskedStarRestLp ϑ W n v a
  map_add' v w := by
    let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    funext i
    apply Lp.ext
    let V (v : x.H.E) := maskedStarRestLp ϑ W n v a i
    change V (v+w) =ᵐ[spectatorRestVolume 0 n] (V v + V w : Lp ℂ 2 (spectatorRestVolume 0 n))
    filter_upwards [(delayMaskedSpectatorRestWave_memLp ϑ W n (v+w) a i).coeFn_toLp,
      (delayMaskedSpectatorRestWave_memLp ϑ W n v a i).coeFn_toLp,
      (delayMaskedSpectatorRestWave_memLp ϑ W n w a i).coeFn_toLp, Lp.coeFn_add (V v) (V w),
      (maskedRestFullMomentum_quasi c ϑ n).ae (S.wave_add (2+n) v w)]
      with z hvw hv hw hsum h
    rw [hsum, Pi.add_apply, show V (v+w) z = _ from hvw, show V v z = _ from hv, show V w z = _ from hw]
    apply restWave_of_shell_add
    let p := spectatorRestActiveMomentum ϑ n z
    change maskedSpectator W n (v + w) a z.1.1 p =
      maskedSpectator W n v a z.1.1 p + maskedSpectator W n w a z.1.1 p
    funext j
    have hj := congrFun h (Fin.append j a)
    change x.F.wave (2+n) (v+w) (Fin.append (c.hbar⁻¹ • p) z.1.1) (Fin.append j a) = _ at hj
    by_cases hp : Q₂ c W (2+n) p <;>
      simp [maskedSpectator, restrictPair, hp, spectator, invariant, hj, mul_add, maskedRestFullMomentum, p, S]
  map_smul' b v := by
    let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    funext i
    apply Lp.ext
    let V (v : x.H.E) := maskedStarRestLp ϑ W n v a i
    change V (b • v) =ᵐ[spectatorRestVolume 0 n] (b • V v : Lp ℂ 2 (spectatorRestVolume 0 n))
    filter_upwards [(delayMaskedSpectatorRestWave_memLp ϑ W n (b • v) a i).coeFn_toLp,
      (delayMaskedSpectatorRestWave_memLp ϑ W n v a i).coeFn_toLp, Lp.coeFn_smul b (V v),
      (maskedRestFullMomentum_quasi c ϑ n).ae (S.wave_smul (2+n) b v)]
      with z hbv hv hb h
    rw [hb, Pi.smul_apply, smul_eq_mul, show V (b • v) z = _ from hbv, show V v z = _ from hv]
    apply restWave_of_shell_smul
    let p := spectatorRestActiveMomentum ϑ n z
    change maskedSpectator W n (b • v) a z.1.1 p = b • maskedSpectator W n v a z.1.1 p
    funext j
    have hj := congrFun h (Fin.append j a)
    change x.F.wave (2+n) (b • v) (Fin.append (c.hbar⁻¹ • p) z.1.1) (Fin.append j a) = _ at hj
    by_cases hp : Q₂ c W (2+n) p <;>
      simp [maskedSpectator, restrictPair, hp, spectator, invariant, hj, smul_eq_mul,
        mul_left_comm _ b, maskedRestFullMomentum, p, S]

private theorem maskedRestInput_sum_sq (ϑ : Cutoff) (W : Windows) (n : ℕ) (v : x.H.E)
    (a : Spins n) : ∑ i, ‖maskedStarRestLp ϑ W n v a i‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let F (z : SpectatorRest 0 n) := delayMaskedSpectatorRestWave ϑ W n v a z
  let A (z : SpectatorRest 0 n) := ENNReal.ofReal (∑ i, ‖F z i‖ ^ 2)
  let ν : Measure (Shell n) := volume
  let μ := occupationLogMassProduct 0
  let e := restAssoc 0 n
  have he := (restAssoc_preserving 0 n).symm e
  have hf (i : Spins 2) : MemLp (fun z => F z i) 2 (spectatorRestVolume 0 n) :=
    delayMaskedSpectatorRestWave_memLp ϑ W n v a i
  have hA : AEMeasurable A (spectatorRestVolume 0 n) := by
    simpa only [A, Finset.sum_apply] using
      (Finset.aemeasurable_sum Finset.univ fun i _ => (hf i).aemeasurable.norm.pow_const 2).ennreal_ofReal
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ‖v‖)).mp
  calc
    _ = ∫⁻ z, A z ∂spectatorRestVolume 0 n := (lintegral_spinColumn_norm_sq hf).symm
    _ = ∫⁻ z, A (e.symm z) ∂ν.prod μ :=
      he.lintegral_map_equiv A e.symm
    _ = ∫⁻ k : Shell n, ∫⁻ z, A (e.symm (k,z)) ∂μ :=
      lintegral_prod _ (hA.comp_quasiMeasurePreserving he.quasiMeasurePreserving)
    _ ≤ ∫⁻ k : Shell n, ∫⁻ p : Shell 2,
        ENNReal.ofReal (∑ j, ‖cartesian c (spectator x v k a) p j‖ ^ 2) := by
      apply lintegral_mono_ae
      filter_upwards [delayMaskedSpectator_star_domain W ϑ n v a] with k hk
      have hh := lintegral_occupationRestWave_cartesian_norm_sq c ϑ 0 hk.1
      refine hh.le.trans ?_
      apply lintegral_mono
      intro p
      exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (maskedSpectator_cartesian_norm_le W n v a k p j) 2)
    _ ≤ ∑ b : Spins n, ∫⁻ k : Shell n, ∫⁻ p : Shell 2,
        ENNReal.ofReal (∑ j, ‖cartesian c (spectator x v k b) p j‖ ^ 2) :=
      Finset.single_le_sum (f := fun b : Spins n => ∫⁻ k : Shell n, ∫⁻ p : Shell 2,
        ENNReal.ofReal (∑ j, ‖cartesian c (spectator x v k b) p j‖ ^ 2))
        (fun _ _ => bot_le) (Finset.mem_univ a)
    _ = ENNReal.ofReal (sectorInner (x.F.wave (2+n) v) (x.F.wave (2+n) v)).re := by
      rw [lintegral_cartesian_spectator_norm 2 n v, lintegral_sector_norm_sq_eq_diag (x.F.valid (2+n) v).1]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      let hs := fock_sector_diagonal_hasSum x.F v
      rw [← hs.tsum_eq]
      exact hs.summable.le_tsum (2+n) (fun j _ => sectorInner_diag_nonneg (x.F.wave j v))

private def screenedRestColumns (n : ℕ) : Submodule ℂ (RestColumn n) where
  carrier := {U | RestColumnScreened n U}
  zero_mem' := by
    change RestColumnScreened n 0
    filter_upwards [ae_all_iff.mpr fun i : Spins 2 =>
      Lp.coeFn_zero ℂ 2 (spectatorRestVolume 0 n)] with z hz
    have he : (fun i : Spins 2 => (0 : RestColumn n) i z) = 0 := funext hz
    rw [he]
    intro j i
    exact Boson.screen_zero _
  add_mem' {U V} hU hV := by
    change RestColumnScreened n (U + V)
    filter_upwards [hU, hV, ae_all_iff.mpr fun i : Spins 2 => Lp.coeFn_add (U i) (V i)]
      with z hU hV hz
    have he : (fun i : Spins 2 => (U + V) i z) = (fun i => U i z) + fun i => V i z :=
      funext hz
    rw [he]
    intro j i
    exact Boson.screen_add (hU j i) (hV j i)
  smul_mem' b U hU := by
    change RestColumnScreened n (b • U)
    filter_upwards [hU, ae_all_iff.mpr fun i : Spins 2 => Lp.coeFn_smul b (U i)]
      with z hU hz
    have he : (fun i : Spins 2 => (b • U) i z) = b • fun i => U i z := funext hz
    rw [he]
    exact spinScreened_const_mul b hU

private def screenedRestReturnLinear (c : Constants) (ϑ : Cutoff) (n : ℕ) :
    screenedRestColumns n →ₗ[ℂ] (Spins 2 → ActiveColumn n) where
  toFun U := spectatorRestReturnLp c ϑ n U.val U.property
  map_add' U V := by
    funext i
    apply Lp.ext
    let R (u : screenedRestColumns n) := spectatorRestReturnLp c ϑ n u.val u.property i
    have hr (u : screenedRestColumns n) : R u =ᵐ[activeCartesianVolume n]
        fun z => spectatorRestReturn c ϑ n u.val z i :=
      (spectatorRestReturn_memLp c ϑ n u.val u.property i).coeFn_toLp
    have h := ae_all_iff.mpr fun j : Spins 2 => Lp.coeFn_add (U.val j) (V.val j)
    filter_upwards [hr (U+V), hr U, hr V, Lp.coeFn_add (R U) (R V),
      (activeRestCoordinates_quasi c ϑ n).ae h] with z huv hu hv hadd hz
    change R (U+V) z = (R U + R V) z
    rw [huv, hadd, Pi.add_apply, hu, hv]
    unfold spectatorRestReturn
    have he : (fun j : Spins 2 => (U + V).val j (activeRestCoordinates c ϑ n z)) =
        (fun j => U.val j (activeRestCoordinates c ϑ n z)) + fun j => V.val j (activeRestCoordinates c ϑ n z) :=
      funext hz
    rw [he, radialReconstruct_pointwise_add, add_div]
  map_smul' b U := by
    funext i
    apply Lp.ext
    let R (u : screenedRestColumns n) := spectatorRestReturnLp c ϑ n u.val u.property i
    have hr (u : screenedRestColumns n) : R u =ᵐ[activeCartesianVolume n]
        fun z => spectatorRestReturn c ϑ n u.val z i :=
      (spectatorRestReturn_memLp c ϑ n u.val u.property i).coeFn_toLp
    have h := ae_all_iff.mpr fun j : Spins 2 => Lp.coeFn_smul b (U.val j)
    filter_upwards [hr (b • U), hr U, Lp.coeFn_smul b (R U),
      (activeRestCoordinates_quasi c ϑ n).ae h] with z hbu hu hsmul hz
    change R (b • U) z = (b • R U) z
    rw [hbu, hsmul, Pi.smul_apply, smul_eq_mul, hu]
    unfold spectatorRestReturn
    have he : (fun j : Spins 2 => (b • U).val j (activeRestCoordinates c ϑ n z)) =
        b • (fun j => U.val j (activeRestCoordinates c ϑ n z)) := funext hz
    rw [he, radialReconstruct_pointwise_smul, mul_div_assoc]

private def maskedRestInputScreened (ϑ : Cutoff) (W : Windows) (n : ℕ) (a : Spins n) :
    x.H.E →ₗ[ℂ] screenedRestColumns n :=
  (maskedRestInputLinear ϑ W n a).codRestrict _ fun v => by
    change RestColumnScreened n (maskedStarRestLp ϑ W n v a)
    exact maskedStarRestLp_screen ϑ W n v a

private def activeRestStar (ϑ : Cutoff) (n : ℕ) :
    Lp ℂ 2 (spectatorRestVolume 0 n) →L[ℂ] Lp ℂ 2 (spectatorRestVolume 0 n) :=
  radialProductOperator ((volume : Measure (Shell n)).prod (restBaseVolume 0)) (starRadialOperator ϑ)

private def screenedRestStar (ϑ : Cutoff) (n : ℕ) :
    screenedRestColumns n →ₗ[ℂ] screenedRestColumns n :=
  ((LinearMap.pi fun i : Spins 2 => (activeRestStar ϑ n).toLinearMap.comp
      ((LinearMap.proj i).comp (screenedRestColumns n).subtype))).codRestrict _
    (fun u => ae_radialProductOperator_screen (μ := (volume : Measure (Shell n)).prod (restBaseVolume 0))
        (measurable_snd.comp measurable_snd : Measurable (fun b : Shell n × RestBase 0 => b.2.2))
        (starRadialOperator ϑ) u.val u.property)

private theorem maskedRestInputScreened_norm (ϑ : Cutoff) (W : Windows) (n : ℕ) (a : Spins n)
    (v : x.H.E) : ‖maskedRestInputScreened ϑ W n a v‖ ≤ ‖v‖ := by
  change ‖maskedStarRestLp ϑ W n v a‖ ≤ ‖v‖
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (Finset.single_le_sum (fun j _ => sq_nonneg ‖maskedStarRestLp ϑ W n v a j‖)
    (Finset.mem_univ i)).trans (maskedRestInput_sum_sq ϑ W n v a)

private def screenedRestReturnCLM (c : Constants) (ϑ : Cutoff) (n : ℕ) :
    screenedRestColumns n →L[ℂ] (Spins 2 → ActiveColumn n) :=
  (screenedRestReturnLinear c ϑ n).mkContinuous (Real.sqrt (Fintype.card (Spins 2))) (by
    intro U
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    change ‖spectatorRestReturnLp c ϑ n U.val U.property i‖ ^ 2 ≤ _
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    refine (spectatorRestReturnLp_norm_le c ϑ n U.val U.property i).trans ?_
    calc
      _ ≤ ∑ j : Spins 2, ‖U‖ ^ 2 := Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (f := U.val) j) 2
      _ = _ := by simp)

private def maskedRestInputCLM (ϑ : Cutoff) (W : Windows) (n : ℕ) (a : Spins n) :
    x.H.E →L[ℂ] screenedRestColumns n :=
  (maskedRestInputScreened ϑ W n a).mkContinuous 1
    (fun v => by simpa only [one_mul] using maskedRestInputScreened_norm ϑ W n a v)

private def screenedRestStarCLM (ϑ : Cutoff) (n : ℕ) :
    screenedRestColumns n →L[ℂ] screenedRestColumns n :=
  (screenedRestStar ϑ n).mkContinuous ‖activeRestStar ϑ n‖ (by
    intro U
    change ‖fun i => activeRestStar ϑ n (U.val i)‖ ≤ _
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    intro i
    exact ((activeRestStar ϑ n).le_opNorm (U.val i)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (f := U.val) i) (norm_nonneg _)))

private def rawActiveColumnsCLM (ϑ : Cutoff) (W : Windows) (n : ℕ) :
    x.H.E →L[ℂ] AllActiveColumns n :=
  ContinuousLinearMap.pi fun a => (screenedRestReturnCLM c ϑ n).comp
    (maskedRestInputCLM ϑ W n a)

private def starActiveColumnsCLM (ϑ : Cutoff) (W : Windows) (n : ℕ) :
    x.H.E →L[ℂ] AllActiveColumns n :=
  ContinuousLinearMap.pi fun a => (screenedRestReturnCLM c ϑ n).comp
    ((screenedRestStarCLM ϑ n).comp (maskedRestInputCLM ϑ W n a))

private theorem rawActiveColumnsCLM_eq (ϑ : Cutoff) (W : Windows) (n : ℕ) (v : x.H.E) :
    rawActiveColumnsCLM ϑ W n v = rawActiveColumns W n v := by
  funext a i
  apply Lp.ext
  let U := maskedRestInputCLM ϑ W n a v
  change spectatorRestReturnLp c ϑ n U.val U.property i =ᵐ[activeCartesianVolume n] _
  refine (spectatorRestReturn_memLp c ϑ n U.val U.property i).coeFn_toLp.trans ?_
  filter_upwards [maskedStarRestLp_return ϑ W n v a, rawActiveColumns_ae W n v a i]
    with z hr hraw
  change spectatorRestReturn c ϑ n (maskedStarRestLp ϑ W n v a) z i = rawActiveColumns W n v a i z
  rw [hraw]
  simp only [spectatorRestReturn, cartesian, hr]

private theorem starActiveColumnsCLM_eq (ϑ : Cutoff) (W : Windows) (n : ℕ) (v : x.H.E) :
    starActiveColumnsCLM ϑ W n v = starActiveColumns ϑ W n v := by
  funext a i
  apply Lp.ext
  let U := screenedRestStarCLM ϑ n (maskedRestInputCLM ϑ W n a v)
  change spectatorRestReturnLp c ϑ n U.val U.property i =ᵐ[activeCartesianVolume n] _
  refine (spectatorRestReturn_memLp c ϑ n U.val U.property i).coeFn_toLp.trans ?_
  filter_upwards [maskedStarRestOp_return ϑ W n v a, starActiveColumns_ae ϑ W n v a i]
    with z hr hstar
  change spectatorRestReturn c ϑ n (fun i => activeRestStar ϑ n (maskedStarRestLp ϑ W n v a i)) z i =
    starActiveColumns ϑ W n v a i z
  rw [hstar]
  simp only [spectatorRestReturn, cartesian, activeRestStar]
  exact congrArg (fun f : Spins 2 → ℂ => f i / (jac c (c.hbar • z.2) : ℂ)) hr

end QG.Scalar.Scattering
