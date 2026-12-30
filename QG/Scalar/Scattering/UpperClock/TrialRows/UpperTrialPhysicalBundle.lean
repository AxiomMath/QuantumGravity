import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialSpatialCarrier
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle

/-! The positive physical Fock space in the raw Cartesian trial chart.
The last wave vector is reconstructed from its exact spectral total. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Scalar.Binding
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering

open BindingSourceCoefficients (Cartesian Coefficients)
open BindingSourceBundle (Tagged MomentumBundle bundle bundle_ae)
open BindingSourceFubini (cartesianFubini ae_cartesianFubini)
open CellFrame (atSpatial)
open private norm_lp_sq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle

variable {c : Constants} (x : Realized c)

private theorem trialJacobian_pos (c : Constants) : 0 < (c.hbar ^ 3)⁻¹ :=
  inv_pos.mpr (pow_pos c.quantum 3)

private def trialNormalization (c : Constants) : ℝ := ((c.hbar ^ 3)⁻¹) ^ (1 / 2 : ℝ)

private theorem trialSpatialChart_quasi (c : Constants) (n : ℕ) :
    Measure.QuasiMeasurePreserving (trialSpatialChart c n)
      (volume : Measure (Cartesian n)) volume := by
  apply (trialSpatialChart_measurePreserving c n).quasiMeasurePreserving.mono _ (Measure.AbsolutelyContinuous.refl _)
  change (volume : Measure (Space3 × Shell n)) ≪ (trialSpatialMeasure c).prod volume
  rw [trialSpatialMeasure, Measure.prod_smul_left]
  exact Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr (trialJacobian_pos c)).ne'

private theorem trialLpNorm (c : Constants) (n : ℕ)
    (f : Lp ℂ 2 (volume : Measure (Shell (n+1)))) :
    eLpNorm f 2 volume = ENNReal.ofReal (trialNormalization c) *
      eLpNorm (f ∘ trialSpatialChart c n) 2 (volume : Measure (Cartesian n)) := by
  rw [← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f)
    (trialSpatialChart_measurePreserving c n), trialSpatialMeasure, Measure.prod_smul_left,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num), smul_eq_mul]
  congr 1
  rw [show ((1 : ℝ≥0∞) / 2).toReal = (1 / 2 : ℝ) by simp,
    ENNReal.ofReal_rpow_of_pos (trialJacobian_pos c), trialNormalization]

private theorem trialPullback_memLp (c : Constants) (n : ℕ)
    (f : Lp ℂ 2 (volume : Measure (Shell (n+1)))) :
    MemLp ((trialNormalization c : ℂ) • (f ∘ trialSpatialChart c n)) 2
      (volume : Measure (Cartesian n)) := by
  have hn : 0 ≤ trialNormalization c := Real.rpow_nonneg (trialJacobian_pos c).le _
  rw [memLp_iff, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg hn, ← trialLpNorm c n f]
  exact (Lp.memLp f).eLpNorm_lt_top

private def trialPullbackFun (c : Constants) (n : ℕ)
    (f : Lp ℂ 2 (volume : Measure (Shell (n+1)))) : Lp ℂ 2 (volume : Measure (Cartesian n)) :=
  (trialPullback_memLp c n f).toLp _

private theorem trialPullbackFun_ae (c : Constants) (n : ℕ)
    (f : Lp ℂ 2 (volume : Measure (Shell (n+1)))) :
    trialPullbackFun c n f =ᵐ[volume] (trialNormalization c : ℂ) • (f ∘ trialSpatialChart c n) :=
  (trialPullback_memLp c n f).coeFn_toLp

private def trialPullback (c : Constants) (n : ℕ) :
    Lp ℂ 2 (volume : Measure (Shell (n+1))) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Cartesian n)) where
  toFun := trialPullbackFun c n
  map_add' f g := by
    apply Lp.ext
    filter_upwards [trialPullbackFun_ae c n (f + g), trialPullbackFun_ae c n f,
      trialPullbackFun_ae c n g, Lp.coeFn_add (trialPullbackFun c n f) (trialPullbackFun c n g),
      (trialSpatialChart_quasi c n).ae (Lp.coeFn_add f g)] with z hfg hf hg hsum hsrc
    simp only [hfg, hsum, Pi.add_apply, Pi.smul_apply, Function.comp_apply, hsrc, hf, hg, smul_add]
  map_smul' b f := by
    apply Lp.ext
    filter_upwards [trialPullbackFun_ae c n (b • f), trialPullbackFun_ae c n f,
      Lp.coeFn_smul b (trialPullbackFun c n f),
      (trialSpatialChart_quasi c n).ae (Lp.coeFn_smul b f)] with z hbf hf hsmul hsrc
    rw [RingHom.id_apply, hbf, hsmul, Pi.smul_apply, Pi.smul_apply, Function.comp_apply, hsrc,
      Pi.smul_apply, hf]
    exact smul_comm (trialNormalization c : ℂ) b (f (trialSpatialChart c n z))
  norm_map' f := by
    have hn : 0 ≤ trialNormalization c := Real.rpow_nonneg (trialJacobian_pos c).le _
    change ‖(trialPullback_memLp c n f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg hn, ← trialLpNorm c n f, Lp.norm_def]

private def trialSectors : QG.Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

private def trialSpin (n : ℕ) (σ : Spins (n+1)) :
    x.H.E →ₗ[ℂ] Lp ℂ 2 (volume : Measure (Cartesian n)) :=
  (trialPullback c n).toLinearMap.comp ((trialSectors x).coordinate ⟨n+1, σ⟩)

private def trialCoefficients (n : ℕ) : x.H.E →ₗ[ℂ] Coefficients n where
  toFun v := ⟨fun σ => trialSpin x n σ v, Memℓp.all _⟩
  map_add' u v := lp.ext (funext fun σ => (trialSpin x n σ).map_add u v)
  map_smul' b v := lp.ext (funext fun σ => (trialSpin x n σ).map_smul b v)

private theorem trialCoefficients_ae (n : ℕ) (v : x.H.E) (σ : Spins (n+1)) :
    ∀ᵐ z ∂(volume : Measure (Cartesian n)), trialCoefficients x n v σ z =
      (trialNormalization c : ℂ) * x.F.wave (n+1) v (atSpatial c z.1 z.2) σ := by
  let f := (trialSectors x).coordinate ⟨n+1, σ⟩ v
  have h := (trialSpatialChart_quasi c n).ae ((trialSectors x).coordinate_ae ⟨n+1, σ⟩ v)
  filter_upwards [trialPullbackFun_ae c n f, h] with z hz hrep
  change trialPullbackFun c n f z = _
  change f (atSpatial c z.1 z.2) = _ at hrep
  change trialPullbackFun c n f z = (trialNormalization c : ℂ) * f (atSpatial c z.1 z.2) at hz
  rwa [hrep] at hz

private theorem trialCoefficients_inner (n : ℕ) (u v : x.H.E) :
    ⟪trialCoefficients x n u, trialCoefficients x n v⟫_ℂ =
      ⟪BindingSourceCoefficients.coefficients x.F n u, BindingSourceCoefficients.coefficients x.F n v⟫_ℂ := by
  simp only [lp.inner_eq_tsum]
  apply tsum_congr
  intro σ
  change ⟪trialPullback c n ((trialSectors x).coordinate ⟨n+1, σ⟩ u),
    trialPullback c n ((trialSectors x).coordinate ⟨n+1, σ⟩ v)⟫_ℂ =
      ⟪BindingSourceCoefficients.pullback c n ((trialSectors x).coordinate ⟨n+1, σ⟩ u),
        BindingSourceCoefficients.pullback c n ((trialSectors x).coordinate ⟨n+1, σ⟩ v)⟫_ℂ
  rw [LinearIsometry.inner_map_map, LinearIsometry.inner_map_map]

/-- The physical subspace with its vacuum wave removed. -/
def trialPositive : Submodule ℂ x.H.E := (x.F.number.P {(0 : ℝ)}).ker

instance : CompleteSpace (trialPositive x) :=
  (x.F.number.P {(0 : ℝ)}).isClosed_ker.completeSpace_coe

private theorem trialPositive_wave (v : trialPositive x) : x.F.wave 0 (v : x.H.E) =ᵐ[volume] 0 := by
  have hv : x.F.number.P {(0 : ℝ)} (v : x.H.E) = 0 := v.property
  have h0 : x.F.wave 0 0 =ᵐ[volume] 0 := by
    simpa only [zero_smul, trialSectors] using (trialSectors x).wave_smul 0 0 (0 : x.H.E)
  filter_upwards [x.F.count {(0 : ℝ)} (measurableSet_singleton _) 0 v, h0] with q hq hz
  simpa only [Nat.cast_zero, mem_singleton_iff, ite_true, hv, hz] using hq.symm

private theorem trialHasSum (u v : trialPositive x) :
    HasSum (fun n => ⟪trialCoefficients x n u, trialCoefficients x n v⟫_ℂ)
      ⟪(u : x.H.E), (v : x.H.E)⟫_ℂ := by
  simpa only [trialCoefficients_inner] using
    BindingSourceCoefficients.coefficients_tagged_inner x.F u v (trialPositive_wave x v)

private theorem trialHasSum_sq (v : trialPositive x) :
    HasSum (fun n => ‖trialCoefficients x n v‖ ^ 2) (‖(v : x.H.E)‖ ^ 2) := by
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    using Complex.hasSum_re (trialHasSum x v v)

private def trialTagged : trialPositive x →ₗᵢ[ℂ] Tagged where
  toFun v := ⟨fun n => trialCoefficients x n v, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, ← Real.rpow_natCast, Nat.cast_ofNat] using
      (trialHasSum_sq x v).summable)⟩
  map_add' u v := lp.ext (funext fun n => (trialCoefficients x n).map_add u v)
  map_smul' z u := lp.ext (funext fun n => (trialCoefficients x n).map_smul z u)
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_lp_sq]
    exact (trialHasSum_sq x v).tsum_eq

/-- Physical positive Fock states embedded isometrically into the full
Cartesian bundle used for the reserve and axial class constructions. -/
def trialPositiveBundle : trialPositive x →ₗᵢ[ℂ] MomentumBundle :=
  bundle.toLinearIsometry.comp (trialTagged x)

/-- Its coefficients are the physical waves in the precise trial chart. -/
theorem trialPositiveBundle_ae (v : trialPositive x) (n : ℕ) (σ : Spins (n+1)) :
    ∀ᵐ P : Space3 ∂volume, ∀ᵐ q : Shell n ∂volume,
      trialPositiveBundle x v P n σ q =
        (trialNormalization c : ℂ) * x.F.wave (n+1) v (atSpatial c P q) σ := by
  let f := trialCoefficients x n v σ
  filter_upwards [bundle_ae (trialTagged x v) n σ, ae_cartesianFubini n f,
    Measure.ae_ae_eq_curry_of_prod (trialCoefficients_ae x n v σ)] with P hP hf hg
  change trialPositiveBundle x v P n σ = cartesianFubini n f P at hP
  exact (hP ▸ hf).trans hg

end QG.Scalar.Scattering
