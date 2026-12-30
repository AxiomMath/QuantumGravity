import QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
import QG.Scalar.Scattering.Radial.SoftRadialComponent

/-! The scalar Cartesian pullback in the exact occupation half-density. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.LogMass

open private SpectatorRest spectatorRestVolume restAssoc restAssoc_preserving
  memLp_two_of_lintegral_sq from QG.Scalar.Scattering.Radial.RadialSpectator
open private LowerClockCartesian lowerClock_cartesianMeasure lowerClock_screenedColumns
  lowerClock_cartesianReturn lowerClock_cartesianReturn_memLp lowerClock_cartesianReturnLp
  lowerClock_restCoordinates from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private LowerClockCartesianL2 lowerClock_cartesianRow
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private ae_occupationChart_cartesian lintegral_lp_norm_sq
  from QG.Scalar.Scattering.Radial.OccupationRadialIntertwine
open private softComponent_density from QG.Scalar.Scattering.Radial.SoftRadialComponent
open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp

private def lateCartesianCoordinates (c : Constants) (ϑ : Cutoff) {m n : ℕ}
    (z : SpectatorRest m n) : LowerClockCartesian m n :=
  (z.1.1, c.hbar⁻¹ • occupationLogMassShell ϑ (z.1.2, z.2))

private theorem lateCartesianCoordinates_quasi (c : Constants) (ϑ : Cutoff) (m n : ℕ) :
    QuasiMeasurePreserving (lateCartesianCoordinates c ϑ)
      (spectatorRestVolume m n) (lowerClock_cartesianMeasure m n) := by
  have hs := (quasiMeasurePreserving_occupationLogMassShell ϑ m).mono_right
    (withDensity_absolutelyContinuous (volume : Measure (Shell (2+m)))
      (fun p => ENNReal.ofReal (onShell p)))
  have hc := (quasiMeasurePreserving_smul (volume : Measure (Shell (2+m)))
    (inv_ne_zero c.quantum.ne')).comp hs
  exact (QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id (volume : Measure (Shell n))) hc).comp
    (restAssoc_preserving m n).quasiMeasurePreserving

private def lateCartesianPullValue (c : Constants) (ϑ : Cutoff) {m n : ℕ}
    (u : LowerClockCartesianL2 m n) (z : SpectatorRest m n) : ℂ :=
  let p := occupationLogMassShell ϑ (z.1.2, z.2)
  (halfDensity (2+m) (massAt ϑ z.2) (momentumAt ϑ z.1.2.1 z.2).1 : ℂ) *
    ((jac c p : ℂ) * u (lateCartesianCoordinates c ϑ z))

private theorem measurable_lateCartesianPullValue (c : Constants) (ϑ : Cutoff) {m n : ℕ}
    (u : LowerClockCartesianL2 m n) : Measurable (lateCartesianPullValue c ϑ u) := by
  have hDensity : Measurable (fun z : SpectatorRest m n =>
      halfDensity (2+m) (massAt ϑ z.2) (momentumAt ϑ z.1.2.1 z.2).1) := by
    unfold halfDensity momentumAt massAt
    fun_prop
  have hJac : Measurable (jac c : Shell (2+m) → ℝ) := by
    unfold jac
    fun_prop
  have hShell : Measurable (fun z : SpectatorRest m n => occupationLogMassShell ϑ (z.1.2, z.2)) :=
    (measurable_occupationLogMassShell ϑ m).comp
      (measurable_fst.snd.prodMk measurable_snd)
  exact (Complex.continuous_ofReal.measurable.comp hDensity).mul
    ((Complex.continuous_ofReal.measurable.comp (hJac.comp hShell)).mul
      ((Lp.stronglyMeasurable u).measurable.comp (lateCartesianCoordinates_quasi c ϑ m n).measurable))

private theorem lintegral_lateCartesianPull_sq (c : Constants) (ϑ : Cutoff) {m n : ℕ}
    (u : LowerClockCartesianL2 m n) :
    (∫⁻ z, ENNReal.ofReal (‖lateCartesianPullValue c ϑ u z‖ ^ 2) ∂spectatorRestVolume m n) =
      ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2) ∂lowerClock_cartesianMeasure m n := by
  let e := restAssoc m n
  let A (z : SpectatorRest m n) := ENNReal.ofReal (‖lateCartesianPullValue c ϑ u z‖ ^ 2)
  let B (z : Shell n × OccupationLogMassSpace m) := A (e.symm z)
  let G (z : LowerClockCartesian m n) := ENNReal.ofReal (‖u z‖ ^ 2)
  have hB : Measurable B :=
    ((measurable_lateCartesianPullValue c ϑ u).norm.pow_const 2).ennreal_ofReal.comp e.symm.measurable
  have hG : Measurable G :=
    ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).ennreal_ofReal
  change (∫⁻ z, A z ∂spectatorRestVolume m n) = ∫⁻ z, G z ∂(volume : Measure (Shell n)).prod volume
  calc
    _ = ∫⁻ z, B z ∂(volume : Measure (Shell n)).prod (occupationLogMassProduct m) :=
      ((restAssoc_preserving m n).symm e).lintegral_comp_emb e.symm.measurableEmbedding A |>.symm
    _ = ∫⁻ k, ∫⁻ z, B (k,z) ∂occupationLogMassProduct m := lintegral_prod _ hB.aemeasurable
    _ = ∫⁻ k, ∫⁻ p, G (k,p) := by
      apply lintegral_congr
      intro k
      let F (p : Shell (2+m)) := ENNReal.ofReal (jac c p ^ 2) * G (k, c.hbar⁻¹ • p)
      have hJ : Measurable (fun p : Shell (2+m) => ENNReal.ofReal (jac c p ^ 2)) := by
        unfold jac
        fun_prop
      have hGk : Measurable (fun p : Shell (2+m) => G (k,p)) :=
        hG.comp (measurable_const.prodMk measurable_id)
      have hF : Measurable F := hJ.mul (hGk.comp (measurable_const_smul _))
      calc
        _ = ∫⁻ z, occupationLogMassWeight ϑ z * F (occupationLogMassShell ϑ z)
            ∂occupationLogMassProduct m := by
          apply lintegral_congr
          intro z
          change A ((k,z.1),z.2) = _
          simp only [A, lateCartesianPullValue, lateCartesianCoordinates, F, G,
            occupationLogMassWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            mul_pow, sq_abs, ENNReal.ofReal_mul (sq_nonneg _)]
        _ = ∫⁻ p, F p ∂occupationPacketMeasure m :=
          lintegral_occupationLogMassProduct_shell ϑ m hF
        _ = _ := lintegral_occupationPacketMeasure_cartesian c m hGk
    _ = _ := (lintegral_prod _ hG.aemeasurable).symm

private theorem memLp_lateCartesianPull (c : Constants) (ϑ : Cutoff) {m n : ℕ}
    (u : LowerClockCartesianL2 m n) :
    MemLp (lateCartesianPullValue c ϑ u) 2 (spectatorRestVolume m n) := by
  apply memLp_two_of_lintegral_sq (measurable_lateCartesianPullValue c ϑ u).aemeasurable
  rw [lintegral_lateCartesianPull_sq, lintegral_lp_norm_sq]
  exact ENNReal.ofReal_lt_top

/-- Pull a scalar Cartesian row back with both physical density factors. -/
def lateCartesianPull (c : Constants) (ϑ : Cutoff) (m n : ℕ) :
    LowerClockCartesianL2 m n →ₗᵢ[ℂ] Lp ℂ 2 (spectatorRestVolume m n) where
  toFun u := (memLp_lateCartesianPull c ϑ u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(memLp_lateCartesianPull c ϑ (u+v)).coeFn_toLp,
      (memLp_lateCartesianPull c ϑ u).coeFn_toLp, (memLp_lateCartesianPull c ϑ v).coeFn_toLp,
      Lp.coeFn_add ((memLp_lateCartesianPull c ϑ u).toLp _)
        ((memLp_lateCartesianPull c ϑ v).toLp _),
      (lateCartesianCoordinates_quasi c ϑ m n).ae (Lp.coeFn_add u v)] with z hsum hu hv h₁ h₂
    rw [hsum, h₁]
    simp only [Pi.add_apply, hu, hv, lateCartesianPullValue, h₂, mul_add]
  map_smul' b u := by
    apply Lp.ext
    filter_upwards [(memLp_lateCartesianPull c ϑ (b • u)).coeFn_toLp,
      (memLp_lateCartesianPull c ϑ u).coeFn_toLp,
      Lp.coeFn_smul b ((memLp_lateCartesianPull c ϑ u).toLp _),
      (lateCartesianCoordinates_quasi c ϑ m n).ae (Lp.coeFn_smul b u)] with z hsmul hu h₁ h₂
    simp only [RingHom.id_apply]
    rw [hsmul, h₁]
    simp only [Pi.smul_apply, smul_eq_mul, hu, lateCartesianPullValue, h₂]
    ring
  norm_map' u := by
    let v := (memLp_lateCartesianPull c ϑ u).toLp (lateCartesianPullValue c ϑ u)
    change ‖v‖ = ‖u‖
    have hv : ENNReal.ofReal (‖v‖ ^ 2) = ENNReal.ofReal (‖u‖ ^ 2) := by
      rw [← lintegral_lp_norm_sq v, ← lintegral_lp_norm_sq u,
        ← lintegral_lateCartesianPull_sq c ϑ u]
      exact lintegral_congr_ae ((memLp_lateCartesianPull c ϑ u).coeFn_toLp.fun_comp
        (fun a : ℂ => ENNReal.ofReal (‖a‖ ^ 2)))
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp hv)

theorem lateCartesianPull_ae (c : Constants) (ϑ : Cutoff) (m n : ℕ)
    (u : LowerClockCartesianL2 m n) :
    ∀ᵐ z ∂spectatorRestVolume m n,
      let p := occupationLogMassShell ϑ (z.1.2,z.2)
      lateCartesianPull c ϑ m n u z =
        (halfDensity (2+m) (massAt ϑ z.2) (momentumAt ϑ z.1.2.1 z.2).1 : ℂ) *
          ((jac c p : ℂ) * u (z.1.1,c.hbar⁻¹ • p)) :=
  (memLp_lateCartesianPull c ϑ u).coeFn_toLp

private theorem lateCartesianPullValue_row (c : Constants) (ϑ : Cutoff) {m n : ℕ}
    (i : Spins (2+m)) (y : lowerClock_screenedColumns m n) (u : LowerClockCartesianL2 m n)
    (z : SpectatorRest m n) (hq : total z.1.2.2 = (1, 0))
    (hp : massShell (occupationLogMassShell ϑ (z.1.2, z.2)))
    (hu : u (lateCartesianCoordinates c ϑ z) =
      lowerClock_cartesianReturn c ϑ m n y.val (lateCartesianCoordinates c ϑ z) i) :
    lateCartesianPullValue c ϑ u z =
      ∑ k, fixedTotalSpinCoeff (momentumAt ϑ z.1.2.1 z.2) z.1.2.2 k i * y.val k z := by
  let p := occupationLogMassShell ϑ (z.1.2, z.2)
  let q := lateCartesianCoordinates c ϑ z
  have hpq : c.hbar • q.2 = p := smul_inv_smul₀ c.quantum.ne' p
  have hInv := occupationLogMassCoordinates_shell ϑ (z.1.2,z.2) hq
  have hBack : lowerClock_restCoordinates c ϑ m n q = z := by
    change (restAssoc m n).symm (q.1, occupationLogMassCoordinates ϑ (c.hbar • q.2)) = z
    rw [hpq, hInv]
    rfl
  have hJac := Complex.ofReal_ne_zero.mpr (jac_pos_of_legs c hp.1).ne'
  change (halfDensity (2+m) (massAt ϑ z.2) (momentumAt ϑ z.1.2.1 z.2).1 : ℂ) *
      ((jac c p : ℂ) * u q) = _
  change u q = lowerClock_cartesianReturn c ϑ m n y.val q i at hu
  rw [hu, lowerClock_cartesianReturn, hBack, hpq, mul_div_cancel₀ _ hJac]
  exact softComponent_density ϑ (z := (z.1.2, z.2)) hq hp (fun j => y.val j z) i

theorem lateCartesianPull_row (c : Constants) (ϑ : Cutoff) (m n : ℕ)
    (i : Spins (2+m)) (y : lowerClock_screenedColumns m n) :
    ∀ᵐ z ∂spectatorRestVolume m n,
      lateCartesianPull c ϑ m n (lowerClock_cartesianRow c ϑ m n i y) z =
        ∑ k, fixedTotalSpinCoeff (momentumAt ϑ z.1.2.1 z.2) z.1.2.2 k i * y.val k z := by
  let u := lowerClock_cartesianRow c ϑ m n i y
  have hu : ∀ᵐ z ∂lowerClock_cartesianMeasure m n,
      u z = lowerClock_cartesianReturn c ϑ m n y.val z i :=
    (lowerClock_cartesianReturn_memLp c ϑ m n y.val y.property i).coeFn_toLp
  have hRest := (restAssoc_preserving m n).quasiMeasurePreserving
  have hq := hRest.ae (quasiMeasurePreserving_snd.ae (ae_occupationLogMassProduct_restTotal m))
  have hMassCartesian : ∀ᵐ k : Shell (2+m) ∂volume, massShell (c.hbar • k) :=
    (quasiMeasurePreserving_smul (volume : Measure (Shell (2+m))) c.quantum.ne').ae
      (ae_shell_massShell c (by omega))
  have hMass := hRest.ae (quasiMeasurePreserving_snd.ae
    (ae_occupationChart_cartesian c ϑ m hMassCartesian))
  filter_upwards [lateCartesianPull_ae c ϑ m n u,
    (lateCartesianCoordinates_quasi c ϑ m n).ae hu, hq, hMass] with z hz hRow hq hp
  change massShell (c.hbar • (c.hbar⁻¹ • occupationLogMassShell ϑ (z.1.2, z.2))) at hp
  rw [smul_inv_smul₀ c.quantum.ne'] at hp
  exact hz.trans (lateCartesianPullValue_row c ϑ i y u z hq hp hRow)

end QG.Scalar.Scattering
