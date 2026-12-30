import QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
import QG.Scalar.Scattering.Delay.DelayStarPhase

/-! The actual finite-occupation input on joint spectator and active rest coordinates. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.LogMass

variable {c : Constants} {x : Realized c}

open private RestBase SpectatorRest spectatorRestVolume restAssoc restAssoc_preserving
  append_swap_volume_preserving spectatorRestWave memLp_spectatorRestWave lintegral_cartesian_spectator_norm
  from QG.Scalar.Scattering.Radial.RadialSpectator
open private LowerClockRestColumn LowerClockRestScreened lowerClock_screenedColumns
  from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private restWave_of_shell_add restWave_of_shell_smul
  from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private measurableSet_spinScreened from QG.Scalar.Scattering.Radial.OccupationRadialValid
open private lintegral_spinColumn_norm_sq from QG.Scalar.Scattering.Radial.OccupationRadialBounds
open private lintegral_sector_norm_sq_eq_diag from QG.Scalar.Scattering.Radial.OccupationRadialSector

set_option maxHeartbeats 950000

private def lowerClock_restInputLp (ϑ : Cutoff) (m n : ℕ) (v : x.H.E) (a : Spins n) :
    LowerClockRestColumn m n := fun i => (memLp_spectatorRestWave ϑ m n v a i).toLp _

private def lowerClock_restActiveMomentum (ϑ : Cutoff) (m n : ℕ) (z : SpectatorRest m n) :
    Shell (2+m) := occupationLogMassShell ϑ (z.1.2, z.2)

private theorem lowerClock_restActiveMomentum_quasi (ϑ : Cutoff) (m n : ℕ) :
    QuasiMeasurePreserving (fun z : SpectatorRest m n => (z.1.1, lowerClock_restActiveMomentum ϑ m n z))
      (spectatorRestVolume m n) ((volume : Measure (Shell n)).prod volume) := by
  have hvol : occupationPacketMeasure m ≪ (volume : Measure (Shell (2+m))) :=
    withDensity_absolutelyContinuous _ _
  exact (QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id (volume : Measure (Shell n)))
    ((quasiMeasurePreserving_occupationLogMassShell ϑ m).mono_right hvol)).comp
      (restAssoc_preserving m n).quasiMeasurePreserving

private def lowerClock_restFullMomentum (c : Constants) (ϑ : Cutoff) (m n : ℕ)
    (z : SpectatorRest m n) : Shell ((2+m)+n) :=
  Fin.append (c.hbar⁻¹ • lowerClock_restActiveMomentum ϑ m n z) z.1.1

private theorem lowerClock_restFullMomentum_quasi (c : Constants) (ϑ : Cutoff) (m n : ℕ) :
    QuasiMeasurePreserving (lowerClock_restFullMomentum c ϑ m n) (spectatorRestVolume m n) volume :=
  (append_swap_volume_preserving (2+m) n).quasiMeasurePreserving.comp
    ((QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id (volume : Measure (Shell n)))
      (quasiMeasurePreserving_smul (volume : Measure (Shell (2+m))) (inv_ne_zero c.quantum.ne'))).comp
        (lowerClock_restActiveMomentum_quasi ϑ m n))

private def lowerClock_restInputLinear (ϑ : Cutoff) (m n : ℕ) (a : Spins n) :
    x.H.E →ₗ[ℂ] LowerClockRestColumn m n where
  toFun v := lowerClock_restInputLp ϑ m n v a
  map_add' v w := by
    let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    funext i
    apply Lp.ext
    let V (v : x.H.E) := lowerClock_restInputLp ϑ m n v a i
    change V (v+w) =ᵐ[spectatorRestVolume m n] (V v + V w : Lp ℂ 2 (spectatorRestVolume m n))
    filter_upwards [(memLp_spectatorRestWave ϑ m n (v+w) a i).coeFn_toLp,
      (memLp_spectatorRestWave ϑ m n v a i).coeFn_toLp, (memLp_spectatorRestWave ϑ m n w a i).coeFn_toLp,
      Lp.coeFn_add (V v) (V w), (lowerClock_restFullMomentum_quasi c ϑ m n).ae (S.wave_add (2+m+n) v w)]
      with z hvw hv hw hsum h
    rw [hsum, Pi.add_apply, show V (v+w) z = _ from hvw, show V v z = _ from hv, show V w z = _ from hw]
    apply restWave_of_shell_add
    let p := lowerClock_restActiveMomentum ϑ m n z
    change spectator x (v+w) z.1.1 a p = spectator x v z.1.1 a p + spectator x w z.1.1 a p
    funext j
    have hj := congrFun h (Fin.append j a)
    change x.F.wave (2+m+n) (v+w) (Fin.append (c.hbar⁻¹ • p) z.1.1) (Fin.append j a) = _ at hj
    simp only [spectator, invariant, Pi.add_apply, hj, mul_add]
    rfl
  map_smul' b v := by
    let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    funext i
    apply Lp.ext
    let V (v : x.H.E) := lowerClock_restInputLp ϑ m n v a i
    change V (b • v) =ᵐ[spectatorRestVolume m n] (b • V v : Lp ℂ 2 (spectatorRestVolume m n))
    filter_upwards [(memLp_spectatorRestWave ϑ m n (b • v) a i).coeFn_toLp,
      (memLp_spectatorRestWave ϑ m n v a i).coeFn_toLp, Lp.coeFn_smul b (V v),
      (lowerClock_restFullMomentum_quasi c ϑ m n).ae (S.wave_smul (2+m+n) b v)]
      with z hbv hv hb h
    rw [hb, Pi.smul_apply, smul_eq_mul, show V (b • v) z = _ from hbv, show V v z = _ from hv]
    apply restWave_of_shell_smul
    let p := lowerClock_restActiveMomentum ϑ m n z
    change spectator x (b • v) z.1.1 a p = b • spectator x v z.1.1 a p
    funext j
    have hj := congrFun h (Fin.append j a)
    change x.F.wave (2+m+n) (b • v) (Fin.append (c.hbar⁻¹ • p) z.1.1) (Fin.append j a) = _ at hj
    simp only [spectator, invariant, Pi.smul_apply, smul_eq_mul, hj, mul_left_comm _ b]
    rfl

private theorem lowerClock_restInput_screen (ϑ : Cutoff) (m n : ℕ) (v : x.H.E)
    (a : Spins n) : LowerClockRestScreened m n (lowerClock_restInputLp ϑ m n v a) := by
  let e := restAssoc m n
  let ν : Measure (Shell n) := volume
  let μ := occupationLogMassProduct m
  let f := lowerClock_restInputLp ϑ m n v a
  have he := (restAssoc_preserving m n).symm e
  have hrep : ∀ᵐ z ∂ν.prod μ, ∀ i : Spins (2+m),
      f i (e.symm z) = spectatorRestWave ϑ m n v a (e.symm z) i :=
    he.quasiMeasurePreserving.ae (ae_all_iff.mpr fun i =>
      (memLp_spectatorRestWave ϑ m n v a i).coeFn_toLp)
  have hset := measurableSet_spinScreened
    (measurable_snd.comp measurable_fst |>.comp
      (measurable_snd : Measurable (Prod.snd : Shell n × OccupationLogMassSpace m → _)))
    (fun i => (Lp.stronglyMeasurable (f i)).measurable.comp e.symm.measurable)
  have hh : ∀ᵐ z : Shell n × OccupationLogMassSpace m ∂ν.prod μ,
      SpinScreened z.2.1.2 (fun i => f i (e.symm z)) := by
    apply (ae_prod_iff_ae_ae hset).mpr
    filter_upwards [spectator_cartesian_ordered (2+m) n v a, ae_ae_of_ae_prod hrep]
      with k hk hfk
    filter_upwards [hfk, occupationRestWave_screen_of_ordered c ϑ m hk] with z hf hs
    change SpinScreened z.1.2 (fun i => f i (e.symm (k,z)))
    rw [funext hf]
    exact hs
  exact (restAssoc_preserving m n).quasiMeasurePreserving.ae hh

private theorem lowerClock_restInput_sum_sq (ϑ : Cutoff) (m n : ℕ) (v : x.H.E)
    (a : Spins n) : ∑ i, ‖lowerClock_restInputLp ϑ m n v a i‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let F (z : SpectatorRest m n) := spectatorRestWave ϑ m n v a z
  let A (z : SpectatorRest m n) := ENNReal.ofReal (∑ i, ‖F z i‖ ^ 2)
  let ν : Measure (Shell n) := volume
  let μ := occupationLogMassProduct m
  let e := restAssoc m n
  have he := (restAssoc_preserving m n).symm e
  have hf (i : Spins (2+m)) : MemLp (fun z => F z i) 2 (spectatorRestVolume m n) :=
    memLp_spectatorRestWave ϑ m n v a i
  have hA : AEMeasurable A (spectatorRestVolume m n) := by
    simpa only [A, Finset.sum_apply] using
      (Finset.aemeasurable_sum Finset.univ fun i _ => (hf i).aemeasurable.norm.pow_const 2).ennreal_ofReal
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ‖v‖)).mp
  calc
    _ = ∫⁻ z, A z ∂spectatorRestVolume m n := (lintegral_spinColumn_norm_sq hf).symm
    _ = ∫⁻ z, A (e.symm z) ∂ν.prod μ :=
      he.lintegral_map_equiv A e.symm
    _ = ∫⁻ k : Shell n, ∫⁻ z, A (e.symm (k,z)) ∂μ :=
      lintegral_prod _ (hA.comp_quasiMeasurePreserving he.quasiMeasurePreserving)
    _ ≤ ∫⁻ k : Shell n, ∫⁻ p : Shell (2+m),
        ENNReal.ofReal (∑ j, ‖cartesian c (spectator x v k a) p j‖ ^ 2) := by
      apply lintegral_mono_ae
      filter_upwards [spectator_cartesian_ordered (2+m) n v a] with k hk
      exact (lintegral_occupationRestWave_cartesian_norm_sq c ϑ m hk).le
    _ ≤ ∑ b : Spins n, ∫⁻ k : Shell n, ∫⁻ p : Shell (2+m),
        ENNReal.ofReal (∑ j, ‖cartesian c (spectator x v k b) p j‖ ^ 2) :=
      Finset.single_le_sum (f := fun b : Spins n => ∫⁻ k : Shell n, ∫⁻ p : Shell (2+m),
        ENNReal.ofReal (∑ j, ‖cartesian c (spectator x v k b) p j‖ ^ 2))
        (fun _ _ => bot_le) (Finset.mem_univ a)
    _ = ENNReal.ofReal (sectorInner (x.F.wave (2+m+n) v) (x.F.wave (2+m+n) v)).re := by
      rw [lintegral_cartesian_spectator_norm (2+m) n v, lintegral_sector_norm_sq_eq_diag (x.F.valid (2+m+n) v).1]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      let hs := fock_sector_diagonal_hasSum x.F v
      rw [← hs.tsum_eq]
      exact hs.summable.le_tsum (2+m+n) (fun j _ => sectorInner_diag_nonneg (x.F.wave j v))

private def lowerClock_restInputCLM (ϑ : Cutoff) (m n : ℕ) (a : Spins n) :
    x.H.E →L[ℂ] lowerClock_screenedColumns m n :=
  ((lowerClock_restInputLinear ϑ m n a).codRestrict _ (lowerClock_restInput_screen ϑ m n · a)).mkContinuous 1 (by
    intro v
    rw [one_mul]
    change ‖lowerClock_restInputLp ϑ m n v a‖ ≤ ‖v‖
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (Finset.single_le_sum (fun j _ => sq_nonneg ‖lowerClock_restInputLp ϑ m n v a j‖)
      (Finset.mem_univ i)).trans (lowerClock_restInput_sum_sq ϑ m n v a))

end QG.Scalar.Scattering
