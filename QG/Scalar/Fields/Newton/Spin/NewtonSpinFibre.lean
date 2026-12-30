import QG.Scalar.Fields.Newton.Spin.NewtonSpinInsert
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini

/-! Bochner L² sections of the Cartesian active-spin carrier. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Fields

open ScalarModel Scattering
open private eLpNorm_two_pow memLp_two_iff measurable_of_dist_right from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini

set_option autoImplicit false

variable {X : Type} [MeasurableSpace X] {τ : Measure X} {j : ℕ}

local notation "ν" => (volume : Measure (Shell j))

local instance : SecondCountableTopology ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.isEmbedding.secondCountableTopology

local instance (n : ℕ) : IsSeparable (volume : Measure (Shell n)) :=
  isSeparable_of_sigmaFinite _

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

local instance (n : ℕ) : MeasurableSpace (NewtonSpin n) := borel _
local instance (n : ℕ) : BorelSpace (NewtonSpin n) := ⟨rfl⟩

private def spinFibreSection (u : TrialActiveSpinL2 τ j) (x : X) : NewtonSpin j :=
  if hx : MemLp (fun k => u (x, k)) 2 ν then hx.toLp _ else 0

private theorem spinFibreSection_measurable (u : TrialActiveSpinL2 τ j) :
    Measurable (spinFibreSection u) := by
  have hu := (Lp.stronglyMeasurable u).measurable
  have hslice (x : X) : Measurable (fun k => u (x, k)) :=
    hu.comp (measurable_const.prodMk measurable_id)
  have hmem : MeasurableSet {x | MemLp (fun k => u (x, k)) 2 ν} := by
    simp_rw [memLp_two_iff (hslice _).aestronglyMeasurable]
    exact measurableSet_lt ((hu.enorm.pow_const _).lintegral_prod_right') measurable_const
  refine measurable_of_dist_right fun v => ?_
  let D (z : X × Shell j) := u z - v z.2
  have hD : Measurable D := hu.sub ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
  let H (x : X) := ∫⁻ k, ‖D (x, k)‖ₑ ^ (2 : ℝ) ∂ν
  have hH : Measurable H := (hD.enorm.pow_const _).lintegral_prod_right'
  have hdist : (fun x => dist (spinFibreSection u x) v) =
      {x | MemLp (fun k => u (x, k)) 2 ν}.piecewise
        (fun x => ((H x) ^ (2 : ℝ)⁻¹).toReal) (fun _ => dist 0 v) := by
    funext x
    by_cases hx : MemLp (fun k => u (x, k)) 2 ν
    · have hx' : x ∈ {x | MemLp (fun k => u (x, k)) 2 ν} := hx
      rw [piecewise_eq_of_mem _ _ _ hx', spinFibreSection, dite_eq_left hx, Lp.dist_def,
        eLpNorm_congr_ae (hx.coeFn_toLp.sub (ae_eq_rfl (f := ⇑v)))]
      change (eLpNorm (fun k => D (x, k)) 2 ν).toReal = _
      have hsliceD : AEStronglyMeasurable (fun k => D (x, k)) ν :=
        (hD.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        ENNReal.ofNat_ne_top hsliceD]
      simp only [H, ENNReal.toReal_ofNat, one_div]
    · have hx' : x ∉ {x | MemLp (fun k => u (x, k)) 2 ν} := hx
      rw [piecewise_eq_of_notMem _ _ _ hx', spinFibreSection, dite_eq_right hx]
  rw [hdist]
  exact ((hH.pow_const _).ennreal_toReal).piecewise hmem measurable_const

private theorem spinFibreSection_ae_memLp (u : TrialActiveSpinL2 τ j) :
    ∀ᵐ x ∂τ, MemLp (fun k => u (x, k)) 2 ν := by
  have hu := (Lp.stronglyMeasurable u).measurable
  have hfin : (∫⁻ x, ∫⁻ k, ‖u (x, k)‖ₑ ^ (2 : ℕ) ∂ν ∂τ) < ∞ := by
    rw [← lintegral_prod _ (hu.enorm.pow_const (2 : ℕ)).aemeasurable]
    exact (memLp_two_iff (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  filter_upwards [ae_lt_top (hu.enorm.pow_const (2 : ℕ)).lintegral_prod_right' hfin.ne] with x hx
  exact (memLp_two_iff (hu.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hx

private theorem spinFibreSection_mass (u : TrialActiveSpinL2 τ j) :
    (∫⁻ x, ‖spinFibreSection u x‖ₑ ^ (2 : ℕ) ∂τ) = ‖u‖ₑ ^ (2 : ℕ) := by
  rw [Lp.enorm_def u, eLpNorm_two_pow (Lp.aestronglyMeasurable u),
    lintegral_prod _ ((Lp.stronglyMeasurable u).measurable.enorm.pow_const (2 : ℕ)).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [spinFibreSection_ae_memLp u] with x hx
  rw [spinFibreSection, dite_eq_left hx, Lp.enorm_toLp, eLpNorm_two_pow hx.aestronglyMeasurable]

private theorem spinFibreSection_memLp (u : TrialActiveSpinL2 τ j) :
    MemLp (spinFibreSection u) 2 τ := by
  apply (memLp_two_iff (spinFibreSection_measurable u).aestronglyMeasurable).mpr
  rw [spinFibreSection_mass]
  exact ENNReal.pow_lt_top enorm_lt_top

private def spinFibreLp (u : TrialActiveSpinL2 τ j) : Lp (NewtonSpin j) 2 τ :=
  (spinFibreSection_memLp u).toLp _

private theorem spinFibreLp_ae (u : TrialActiveSpinL2 τ j) :
    ∀ᵐ x ∂τ, ∀ᵐ k ∂ν, spinFibreLp u x k = u (x, k) := by
  filter_upwards [(spinFibreSection_memLp u).coeFn_toLp, spinFibreSection_ae_memLp u] with x h hx
  change spinFibreLp u x = spinFibreSection u x at h
  rw [h, spinFibreSection, dite_eq_left hx]
  exact hx.coeFn_toLp

/-- Curry a Cartesian spin amplitude into its active-spin L² fibre over each
spectator coordinate. Tonelli's theorem preserves the full product norm. -/
def newtonSpinFibre (τ : Measure X) (j : ℕ) : TrialActiveSpinL2 τ j →ₗᵢ[ℂ] Lp (NewtonSpin j) 2 τ where
  toFun := spinFibreLp
  map_add' u v := by
    apply Lp.ext
    filter_upwards [spinFibreLp_ae (u + v), spinFibreLp_ae u, spinFibreLp_ae v,
      Lp.coeFn_add (spinFibreLp u) (spinFibreLp v),
      Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_add u v)] with x huv hu hv hsum hadd
    change spinFibreLp (u + v) x = (spinFibreLp u + spinFibreLp v) x
    rw [hsum, Pi.add_apply]
    apply Lp.ext
    filter_upwards [huv, hu, hv, hadd, Lp.coeFn_add (spinFibreLp u x) (spinFibreLp v x)]
      with k h₁ h₂ h₃ h₄ h₅
    simp only [h₁, h₂, h₃, h₅, Pi.add_apply]
    exact h₄
  map_smul' a u := by
    apply Lp.ext
    filter_upwards [spinFibreLp_ae (a • u), spinFibreLp_ae u,
      Lp.coeFn_smul a (spinFibreLp u), Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_smul a u)]
      with x hau hu hsmul hmul
    change spinFibreLp (a • u) x = (a • spinFibreLp u) x
    rw [hsmul, Pi.smul_apply]
    apply Lp.ext
    filter_upwards [hau, hu, hmul, Lp.coeFn_smul a (spinFibreLp u x)] with k h₁ h₂ h₃ h₄
    simp only [h₁, h₂, h₄, Pi.smul_apply]
    exact h₃
  norm_map' u := by
    have h : ‖spinFibreLp u‖ₑ ^ (2 : ℕ) = ‖u‖ₑ ^ (2 : ℕ) := by
      rw [spinFibreLp, Lp.enorm_toLp, eLpNorm_two_pow (spinFibreSection_memLp u).aestronglyMeasurable,
        spinFibreSection_mass]
    have hsq := congrArg ENNReal.toReal h
    simp only [ENNReal.toReal_pow, toReal_enorm] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Almost every curried fibre is represented by the original active-spin slice. -/
theorem newtonSpinFibre_ae (τ : Measure X) (j : ℕ) (u : TrialActiveSpinL2 τ j) :
    ∀ᵐ x ∂τ, ∀ᵐ k : Shell j ∂volume, (newtonSpinFibre τ j u x) k = u (x, k) :=
  spinFibreLp_ae u

end QG.Scalar.Fields
