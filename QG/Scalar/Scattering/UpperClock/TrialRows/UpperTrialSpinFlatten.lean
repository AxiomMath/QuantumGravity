import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialActiveSpin
import Mathlib.MeasureTheory.Measure.Count

/-! Counting measure moves the spectator spin out of a finite polarization
fibre without changing the Cartesian Hilbert norm. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace QG.Scalar.Scattering

variable {X I J : Type*} [MeasurableSpace X] [MeasurableSpace J]
  [MeasurableSingletonClass J] [Fintype I] [Fintype J] (μ : Measure X)

private abbrev Fibre := EuclideanSpace ℂ (I × J)
private abbrev Active := EuclideanSpace ℂ I

private def flatten (f : X → Fibre (I := I) (J := J)) (z : X × J) : Active (I := I) :=
  WithLp.toLp 2 (fun i => f z.1 (i, z.2))

private def gather (g : X × J → Active (I := I)) (x : X) : Fibre (I := I) (J := J) :=
  WithLp.toLp 2 (fun ij => g (x, ij.2) ij.1)

private theorem flatten_measurable {f : X → Fibre (I := I) (J := J)} (hf : Measurable f) :
    Measurable (flatten f) := by
  apply measurable_from_prod_countable_left
  intro j
  exact ((EuclideanSpace.equiv I ℂ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun i =>
      (EuclideanSpace.proj (i,j)).continuous.measurable.comp hf))

omit [MeasurableSingletonClass J] in
private theorem gather_measurable {g : X × J → Active (I := I)} (hg : Measurable g) :
    Measurable (gather g) :=
  (EuclideanSpace.equiv (I × J) ℂ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun ij => (EuclideanSpace.proj ij.1).continuous.measurable.comp
      (hg.comp (measurable_id.prodMk measurable_const)))

private theorem flatten_energy {f : X → Fibre (I := I) (J := J)} (hf : Measurable f) :
    ∫⁻ z, ‖flatten f z‖ₑ ^ 2 ∂(μ.prod (count : Measure J)) =
      ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [lintegral_prod _ (((flatten_measurable hf).enorm).pow_const _).aemeasurable]
  apply lintegral_congr
  intro x
  simp only [lintegral_count, tsum_fintype, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rfl

private theorem flatten_memLp (u : Lp (Fibre (I := I) (J := J)) 2 μ) :
    MemLp (flatten u) 2 (μ.prod count) := by
  have hm : AEStronglyMeasurable (flatten u) (μ.prod count) := (flatten_measurable (Lp.stronglyMeasurable u).measurable).aestronglyMeasurable
  rw [memLp_iff]
  have hu := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hm]
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, flatten_energy μ (Lp.stronglyMeasurable u).measurable]
    using hu

private theorem gather_memLp (v : Lp (Active (I := I)) 2 (μ.prod (count : Measure J))) :
    MemLp (gather v) 2 μ := by
  have hm : AEStronglyMeasurable (gather v) μ := (gather_measurable (Lp.stronglyMeasurable v).measurable).aestronglyMeasurable
  rw [memLp_iff]
  have hv := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have he := flatten_energy μ (gather_measurable (Lp.stronglyMeasurable v).measurable)
  have heq : flatten (gather v) = v := by
    funext z
    ext i
    rfl
  rw [heq] at he
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hm]
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, ← he] using hv

omit [MeasurableSingletonClass J] [Fintype I] in
private theorem flatten_congr {f g : X → Fibre (I := I) (J := J)} (h : f =ᵐ[μ] g) :
    flatten f =ᵐ[μ.prod count] flatten g :=
  (quasiMeasurePreserving_fst (ν := (count : Measure J))).ae h |>.mono
    fun z hz => congrArg (fun a => WithLp.toLp 2 (fun i => a (i,z.2))) hz

private def flattenLinear :
    Lp (Fibre (I := I) (J := J)) 2 μ →ₗ[ℂ] Lp (Active (I := I)) 2 (μ.prod (count : Measure J)) where
  toFun u := (flatten_memLp μ u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(flatten_memLp μ (u+v)).coeFn_toLp,
      Lp.coeFn_add ((flatten_memLp μ u).toLp _) ((flatten_memLp μ v).toLp _),
      (flatten_memLp μ u).coeFn_toLp, (flatten_memLp μ v).coeFn_toLp,
      flatten_congr μ (Lp.coeFn_add u v)] with z h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.add_apply, h₃, h₄, h₅]
    rfl
  map_smul' a u := by
    apply Lp.ext
    filter_upwards [(flatten_memLp μ (a • u)).coeFn_toLp,
      Lp.coeFn_smul a ((flatten_memLp μ u).toLp _),
      (flatten_memLp μ u).coeFn_toLp, flatten_congr μ (Lp.coeFn_smul a u)]
      with z h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₁, h₂, Pi.smul_apply, h₃, h₄]
    rfl

/-- The finite spectator-spin sum is exactly a counting-measure coordinate of L². -/
def trialSpinFlattenEquiv :
    Lp (Fibre (I := I) (J := J)) 2 μ ≃ₗᵢ[ℂ] Lp (Active (I := I)) 2 (μ.prod (count : Measure J)) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := flattenLinear μ
      norm_map' := fun u => by
        change ‖(flatten_memLp μ u).toLp _‖ = ‖u‖
        rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero
          ENNReal.ofNat_ne_top (flatten_memLp μ u).aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable u)]
        simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, flatten_energy μ (Lp.stronglyMeasurable u).measurable] }
    (fun v => by
      refine ⟨(gather_memLp μ v).toLp _, Lp.ext ?_⟩
      filter_upwards [(flatten_memLp μ ((gather_memLp μ v).toLp _)).coeFn_toLp,
        flatten_congr μ (gather_memLp μ v).coeFn_toLp] with z h₁ h₂
      exact h₁.trans (h₂.trans (by ext i; rfl)))

theorem trialSpinFlattenEquiv_ae_eq (u : Lp (Fibre (I := I) (J := J)) 2 μ) :
    (trialSpinFlattenEquiv μ u : X × J → Active (I := I)) =ᵐ[μ.prod count]
      fun z => WithLp.toLp 2 (fun i => u z.1 (i,z.2)) :=
  (flatten_memLp μ u).coeFn_toLp

theorem trialSpinFlattenEquiv_symm_ae_eq (v : Lp (Active (I := I)) 2 (μ.prod (count : Measure J))) :
    ((trialSpinFlattenEquiv μ).symm v : X → Fibre (I := I) (J := J)) =ᵐ[μ]
      fun x => WithLp.toLp 2 (fun ij => v (x, ij.2) ij.1) := by
  have h := trialSpinFlattenEquiv_ae_eq μ ((trialSpinFlattenEquiv μ).symm v)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  filter_upwards [ae_ae_of_ae_prod h] with x hx
  have hx' := ae_count_iff.mp hx
  ext ij
  exact (congrArg (fun a : Active (I := I) => a ij.1) (hx' ij.2)).symm

end QG.Scalar.Scattering
