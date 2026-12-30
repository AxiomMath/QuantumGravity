import QG.Scalar.Scattering.Radial.RadialSpectator
import QG.Scalar.Scattering.Radial.OccupationRadialValid

/-! The screened Cartesian return with arbitrary active arity and unchanged spectators. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.LogMass

variable {c : Constants} {x : Realized c}
set_option maxHeartbeats 700000

open private RestBase SpectatorRest spectatorRestVolume restBaseVolume restAssoc
  restAssoc_preserving occupationCoordinates_cartesian_quasi
  measurable_radialReconstruct_with_parameter memLp_two_of_lintegral_sq
  from QG.Scalar.Scattering.Radial.RadialSpectator
open private lintegral_spinColumn_norm_sq from QG.Scalar.Scattering.Radial.OccupationRadialBounds

private abbrev LowerClockCartesian (m n : ℕ) := Shell n × Shell (2+m)

private def lowerClock_cartesianMeasure (m n : ℕ) : Measure (LowerClockCartesian m n) :=
  (volume : Measure (Shell n)).prod volume

private def lowerClock_restCoordinates (c : Constants) (ϑ : Cutoff) (m n : ℕ)
    (z : LowerClockCartesian m n) : SpectatorRest m n :=
  (restAssoc m n).symm (z.1, occupationLogMassCoordinates ϑ (n := m) (c.hbar • z.2))

private theorem lowerClock_restCoordinates_quasi (c : Constants) (ϑ : Cutoff) (m n : ℕ) :
    QuasiMeasurePreserving (lowerClock_restCoordinates c ϑ m n) (lowerClock_cartesianMeasure m n)
      (spectatorRestVolume m n) :=
  ((restAssoc_preserving m n).symm (restAssoc m n)).quasiMeasurePreserving.comp
    (QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id _)
      (occupationCoordinates_cartesian_quasi c ϑ m))

private abbrev LowerClockRestColumn (m n : ℕ) := Spins (2+m) → Lp ℂ 2 (spectatorRestVolume m n)

private def LowerClockRestScreened (m n : ℕ) (U : LowerClockRestColumn m n) : Prop :=
  ∀ᵐ z ∂spectatorRestVolume m n, SpinScreened z.1.2.2 (fun i => U i z)

private def lowerClock_cartesianReturn (c : Constants) (ϑ : Cutoff) (m n : ℕ)
    (U : LowerClockRestColumn m n)
    (z : LowerClockCartesian m n) (i : Spins (2+m)) : ℂ :=
  radialReconstruct (c.hbar • z.2) (fun j => U j (lowerClock_restCoordinates c ϑ m n z)) i /
    (jac c (c.hbar • z.2) : ℂ)

private theorem lowerClock_cartesianReturn_measurable (c : Constants) (ϑ : Cutoff) (m n : ℕ)
    (U : LowerClockRestColumn m n) (i : Spins (2+m)) :
    Measurable (fun z => lowerClock_cartesianReturn c ϑ m n U z i) := by
  let p (z : LowerClockCartesian m n) : Shell (2+m) := c.hbar • z.2
  have hp : Measurable p := (measurable_const_smul _).comp measurable_snd
  refine (measurable_radialReconstruct_with_parameter (m := m) hp
    (fun j => (Lp.stronglyMeasurable (U j)).measurable.comp
      (lowerClock_restCoordinates_quasi c ϑ m n).measurable) i).div ?_
  unfold jac
  fun_prop

/-- The physical return preserves the squared joint (L^2) norm summed
over screened spin columns. No spectator normalization is introduced. -/
private theorem lowerClock_cartesianReturn_normSq (c : Constants) (ϑ : Cutoff) (m n : ℕ)
    (U : LowerClockRestColumn m n)
    (hU : LowerClockRestScreened m n U) :
    (∫⁻ z, ENNReal.ofReal (∑ i, ‖lowerClock_cartesianReturn c ϑ m n U z i‖ ^ 2) ∂lowerClock_cartesianMeasure m n) =
      ∫⁻ z, ENNReal.ofReal (∑ i, ‖U i z‖ ^ 2) ∂spectatorRestVolume m n := by
  let e : SpectatorRest m n ≃ᵐ Shell n × OccupationLogMassSpace m := restAssoc m n
  let ν : Measure (Shell n) := volume
  let A (z : LowerClockCartesian m n) := ENNReal.ofReal (∑ i, ‖lowerClock_cartesianReturn c ϑ m n U z i‖ ^ 2)
  let B (z : Shell n × OccupationLogMassSpace m) := ENNReal.ofReal (∑ i, ‖U i (e.symm z)‖ ^ 2)
  have hA : Measurable A := (Finset.measurable_sum _ fun i _ =>
    (lowerClock_cartesianReturn_measurable c ϑ m n U i).norm.pow_const _).ennreal_ofReal
  have hB : Measurable B := (Finset.measurable_sum _ fun i _ =>
    ((Lp.stronglyMeasurable (U i)).measurable.comp e.symm.measurable).norm.pow_const _).ennreal_ofReal
  have he : MeasurePreserving e.symm (ν.prod (occupationLogMassProduct m)) (spectatorRestVolume m n) :=
    (restAssoc_preserving m n).symm e
  have hs : ∀ᵐ z : Shell n × OccupationLogMassSpace m ∂ν.prod (occupationLogMassProduct m),
      SpinScreened z.2.1.2 (fun i => U i (e.symm z)) :=
    he.quasiMeasurePreserving.ae hU
  have hface := ae_ae_of_ae_prod hs
  change (∫⁻ z, A z ∂ν.prod volume) = _
  calc
    _ = ∫⁻ k, ∫⁻ p, A (k,p) := lintegral_prod _ hA.aemeasurable
    _ = ∫⁻ k, ∫⁻ z, B (k,z) ∂occupationLogMassProduct m := by
      apply lintegral_congr_ae
      filter_upwards [hface] with k hk
      let a (z : OccupationLogMassSpace m) (i : Spins (2+m)) := U i (e.symm (k,z))
      have ha (i : Spins (2+m)) : Measurable (fun z => a z i) :=
        (Lp.stronglyMeasurable (U i)).measurable.comp
          (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
      have h := lintegral_occupationRadialReturn_cartesian_norm_sq c ϑ m (a := a) ha hk
      exact h
    _ = ∫⁻ z, B z ∂ν.prod (occupationLogMassProduct m) := (lintegral_prod _ hB.aemeasurable).symm
    _ = _ := by
      exact he.lintegral_comp_emb e.symm.measurableEmbedding
        (fun z : SpectatorRest m n => ENNReal.ofReal (∑ i, ‖U i z‖ ^ 2))

private theorem lowerClock_cartesianReturn_memLp (c : Constants) (ϑ : Cutoff) (m n : ℕ)
    (U : LowerClockRestColumn m n)
    (hU : LowerClockRestScreened m n U)
    (i : Spins (2+m)) : MemLp (fun z => lowerClock_cartesianReturn c ϑ m n U z i) 2 (lowerClock_cartesianMeasure m n) := by
  apply memLp_two_of_lintegral_sq (lowerClock_cartesianReturn_measurable c ϑ m n U i).aemeasurable
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (∑ j, ‖lowerClock_cartesianReturn c ϑ m n U z j‖ ^ 2)
        ∂lowerClock_cartesianMeasure m n :=
      lintegral_mono fun z => ENNReal.ofReal_le_ofReal
        (Finset.single_le_sum (f := fun j => ‖lowerClock_cartesianReturn c ϑ m n U z j‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    _ = ∫⁻ z, ENNReal.ofReal (∑ j, ‖U j z‖ ^ 2) ∂spectatorRestVolume m n :=
      lowerClock_cartesianReturn_normSq c ϑ m n U hU
    _ < ∞ := by
      rw [lintegral_spinColumn_norm_sq (μ := spectatorRestVolume m n) (J := Spins (2+m))
        (f := fun z j => U j z) (fun j => Lp.memLp (U j))]
      exact ENNReal.ofReal_lt_top

private def lowerClock_cartesianReturnLp (c : Constants) (ϑ : Cutoff) (m n : ℕ)
    (U : LowerClockRestColumn m n)
    (hU : LowerClockRestScreened m n U)
    (i : Spins (2+m)) : Lp ℂ 2 (lowerClock_cartesianMeasure m n) :=
  (lowerClock_cartesianReturn_memLp c ϑ m n U hU i).toLp _

private theorem lowerClock_cartesianReturnLp_norm_le (c : Constants) (ϑ : Cutoff) (m n : ℕ)
    (U : LowerClockRestColumn m n)
    (hU : LowerClockRestScreened m n U)
    (i : Spins (2+m)) : ‖lowerClock_cartesianReturnLp c ϑ m n U hU i‖ ^ 2 ≤ ∑ j, ‖U j‖ ^ 2 := by
  let f : LowerClockCartesian m n → ℂ := fun z => lowerClock_cartesianReturn c ϑ m n U z i
  have hf : MemLp f 2 (lowerClock_cartesianMeasure m n) := lowerClock_cartesianReturn_memLp c ϑ m n U hU i
  change ‖hf.toLp f‖ ^ 2 ≤ ∑ j, ‖U j‖ ^ 2
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun j _ => sq_nonneg ‖U j‖)).mp
  have hnorm : ENNReal.ofReal (‖hf.toLp f‖ ^ 2) =
      ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂lowerClock_cartesianMeasure m n := by
    rw [← Recognition.sqRepEq hf, Recognition.sqNorm hf]
    exact ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow (by decide))
      (Eventually.of_forall fun z => sq_nonneg ‖f z‖)
  calc
    _ = _ := hnorm
    _ ≤ ∫⁻ z, ENNReal.ofReal (∑ j, ‖lowerClock_cartesianReturn c ϑ m n U z j‖ ^ 2)
        ∂lowerClock_cartesianMeasure m n :=
      lintegral_mono fun z => ENNReal.ofReal_le_ofReal
        (Finset.single_le_sum (f := fun j => ‖lowerClock_cartesianReturn c ϑ m n U z j‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    _ = ∫⁻ z, ENNReal.ofReal (∑ j, ‖U j z‖ ^ 2) ∂spectatorRestVolume m n :=
      lowerClock_cartesianReturn_normSq c ϑ m n U hU
    _ = _ := by
      rw [lintegral_spinColumn_norm_sq (μ := spectatorRestVolume m n) (J := Spins (2+m))
        (f := fun z j => U j z) (fun j => Lp.memLp (U j))]
      simp only [Lp.toLp_coeFn]

open private radialReconstruct_pointwise_add radialReconstruct_pointwise_smul
  from QG.Scalar.Scattering.Radial.OccupationRadialValid

private def lowerClock_screenedColumns (m n : ℕ) : Submodule ℂ (LowerClockRestColumn m n) where
  carrier := {U | LowerClockRestScreened m n U}
  zero_mem' := by
    change LowerClockRestScreened m n 0
    filter_upwards [ae_all_iff.mpr fun i : Spins (2+m) =>
      Lp.coeFn_zero ℂ 2 (spectatorRestVolume m n)] with z hz
    have he : (fun i : Spins (2+m) => (0 : LowerClockRestColumn m n) i z) = 0 := funext hz
    rw [he]
    intro j i
    exact Boson.screen_zero _
  add_mem' {U V} hU hV := by
    change LowerClockRestScreened m n (U + V)
    filter_upwards [hU, hV, ae_all_iff.mpr fun i : Spins (2+m) => Lp.coeFn_add (U i) (V i)]
      with z hU hV hz
    have he : (fun i : Spins (2+m) => (U + V) i z) = (fun i => U i z) + fun i => V i z :=
      funext hz
    rw [he]
    intro j i
    exact Boson.screen_add (hU j i) (hV j i)
  smul_mem' b U hU := by
    change LowerClockRestScreened m n (b • U)
    filter_upwards [hU, ae_all_iff.mpr fun i : Spins (2+m) => Lp.coeFn_smul b (U i)]
      with z hU hz
    have he : (fun i : Spins (2+m) => (b • U) i z) = b • fun i => U i z := funext hz
    rw [he]
    exact spinScreened_const_mul b hU

private def lowerClock_cartesianReturnLinear (c : Constants) (ϑ : Cutoff) (m n : ℕ) :
    lowerClock_screenedColumns m n →ₗ[ℂ] (Spins (2+m) → Lp ℂ 2 (lowerClock_cartesianMeasure m n)) where
  toFun U := lowerClock_cartesianReturnLp c ϑ m n U.val U.property
  map_add' U V := by
    funext i
    apply Lp.ext
    let R (u : lowerClock_screenedColumns m n) := lowerClock_cartesianReturnLp c ϑ m n u.val u.property i
    have hr (u : lowerClock_screenedColumns m n) : R u =ᵐ[lowerClock_cartesianMeasure m n]
        fun z => lowerClock_cartesianReturn c ϑ m n u.val z i :=
      (lowerClock_cartesianReturn_memLp c ϑ m n u.val u.property i).coeFn_toLp
    have h := ae_all_iff.mpr fun j : Spins (2+m) => Lp.coeFn_add (U.val j) (V.val j)
    filter_upwards [hr (U+V), hr U, hr V, Lp.coeFn_add (R U) (R V),
      (lowerClock_restCoordinates_quasi c ϑ m n).ae h] with z huv hu hv hadd hz
    change R (U+V) z = (R U + R V) z
    rw [huv, hadd, Pi.add_apply, hu, hv]
    unfold lowerClock_cartesianReturn
    have he : (fun j : Spins (2+m) => (U + V).val j (lowerClock_restCoordinates c ϑ m n z)) =
        (fun j => U.val j (lowerClock_restCoordinates c ϑ m n z)) + fun j => V.val j (lowerClock_restCoordinates c ϑ m n z) :=
      funext hz
    rw [he, radialReconstruct_pointwise_add, add_div]
  map_smul' b U := by
    funext i
    apply Lp.ext
    let R (u : lowerClock_screenedColumns m n) := lowerClock_cartesianReturnLp c ϑ m n u.val u.property i
    have hr (u : lowerClock_screenedColumns m n) : R u =ᵐ[lowerClock_cartesianMeasure m n]
        fun z => lowerClock_cartesianReturn c ϑ m n u.val z i :=
      (lowerClock_cartesianReturn_memLp c ϑ m n u.val u.property i).coeFn_toLp
    have h := ae_all_iff.mpr fun j : Spins (2+m) => Lp.coeFn_smul b (U.val j)
    filter_upwards [hr (b • U), hr U, Lp.coeFn_smul b (R U),
      (lowerClock_restCoordinates_quasi c ϑ m n).ae h] with z hbu hu hsmul hz
    change R (b • U) z = (b • R U) z
    rw [hbu, hsmul, Pi.smul_apply, smul_eq_mul, hu]
    unfold lowerClock_cartesianReturn
    have he : (fun j : Spins (2+m) => (b • U).val j (lowerClock_restCoordinates c ϑ m n z)) =
        b • (fun j => U.val j (lowerClock_restCoordinates c ϑ m n z)) := funext hz
    rw [he, radialReconstruct_pointwise_smul, mul_div_assoc]

private def lowerClock_cartesianReturnCLM (c : Constants) (ϑ : Cutoff) (m n : ℕ) :
    lowerClock_screenedColumns m n →L[ℂ] (Spins (2+m) → Lp ℂ 2 (lowerClock_cartesianMeasure m n)) :=
  (lowerClock_cartesianReturnLinear c ϑ m n).mkContinuous (Real.sqrt (Fintype.card (Spins (2+m)))) (by
    intro U
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    change ‖lowerClock_cartesianReturnLp c ϑ m n U.val U.property i‖ ^ 2 ≤ _
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    refine (lowerClock_cartesianReturnLp_norm_le c ϑ m n U.val U.property i).trans ?_
    calc
      _ ≤ ∑ j : Spins (2+m), ‖U‖ ^ 2 := Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (f := U.val) j) 2
      _ = _ := by simp)

end QG.Scalar.Scattering
