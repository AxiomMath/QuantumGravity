import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairFibre
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialDirectOperator
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreAdjoint

/-! Strong split-group decay for a measured family of compact Cartesian rows. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open private splitPairFibreEnergy_measurable from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairFibre
open private fibrePhase_measurable fibrePhase_norm from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreDispersion
open private trialMemLp_section from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreAdjoint
open private spatialTrialDirectColumn_measurable from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialDirectDispersion

variable {B X Y : Type*} [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace Y]
variable (σ : Measure B) [SFinite σ] (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]

local notation "μin" => μ.prod (volume : Measure Space3)
local notation "atBase" => (measurable_const.prodMk measurable_id)

set_option maxHeartbeats 750000 in
/-- Integrate the exact split phase on the relative Cartesian coordinate
and then the outgoing Hilbert square norm on the conserved base. The
Hilbert–Schmidt cost is uniform in the base and independent of time. -/
theorem splitPairDirectColumn_normSq_tendsto (ϑ : Cutoff) (ε η : Bool)
    {a b : B × X → Space3} {ω : B × X → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hω : Measurable ω)
    (hP : ∀ᵐ p ∂σ, ∀ᵐ x ∂μ, ε ≠ η → b (p,x) + a (p,x) ≠ 0)
    {P : B × X → Space3} (hmP : Measurable P) {E : B × X → ℝ} (hmE : Measurable E)
    {K : B × (Y × (X × Space3)) → ℂ} (hmK : Measurable K)
    {g : B × (X × Space3) → ℂ} (hmg : Measurable g) (hg : MemLp g 2 (σ.prod μin))
    {M : ℝ} (hK : ∀ᵐ p ∂σ, MemLp (fun z => K (p,z)) 2 (ν.prod μin) ∧
      (∫ z, ‖K (p,z)‖^2 ∂ν.prod μin) ≤ M) :
    Tendsto (fun t : ℝ => ∫ y,
      ‖spatialTrialDirectColumn μ P E K
        (fun z => cis (-(t * splitPairFibreEnergy ε η a b ω ((z.1,z.2.1),z.2.2))) * g z) 0 y‖^2
          ∂σ.prod ν) (cocompact ℝ) (𝓝 0) := by
  let j (z : B × (X × Space3)) := ((z.1,z.2.1),z.2.2)
  have hj : Measurable j := (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  let A (t : ℝ) (z : B × (X × Space3)) := cis (-(t * splitPairFibreEnergy ε η a b ω (j z))) * g z
  let Q (t : ℝ) := spatialTrialDirectColumn μ P E K (A t) 0
  have hmA (t : ℝ) : Measurable (A t) :=
    (fibrePhase_measurable (((splitPairFibreEnergy_measurable ε η ha hb hω).comp hj).const_mul t).neg).mul hmg
  have hgA (t : ℝ) : MemLp (A t) 2 (σ.prod μin) :=
    hg.congr_norm (hmA t).aestronglyMeasurable (Eventually.of_forall fun z => by
      simp only [A, norm_mul, fibrePhase_norm, one_mul])
  have hQ (t : ℝ) : MemLp (Q t) 2 (σ.prod ν) :=
    (spatialTrialDirectColumn_bound σ μ ν hmP hmE hmK (hmA t) (hgA t) hK 0).1
  let G (p : B) := ∫ z, ‖g (p,z)‖^2 ∂μin
  let F (t : ℝ) (p : B) := ∫ y, ‖Q t (p,y)‖^2 ∂ν
  have hG : Integrable G σ := (hg.integrable_norm_pow (by norm_num)).integral_prod_left
  have hgi := trialMemLp_section hg
  have hfibreA (p : B) (hp : MemLp (fun z => g (p,z)) 2 μin) (t : ℝ) :
      MemLp (fun z => A t (p,z)) 2 μin :=
    hp.congr_norm ((hmA t).comp atBase).aestronglyMeasurable (Eventually.of_forall fun z => by
      simp only [A, norm_mul, fibrePhase_norm, one_mul])
  have hbound (t : ℝ) : ∀ᵐ p ∂σ, F t p ≤ M * G p := by
    filter_upwards [hK, hgi] with p hp hgp
    calc
      F t p ≤ (∫ z, ‖K (p,z)‖^2 ∂ν.prod μin) * (∫ z, ‖A t (p,z)‖^2 ∂μin) :=
        spatialTrialKernelColumn_normSq_le μ ν (fun x => P (p,x)) (fun x => E (p,x))
          (hmK.comp atBase) hp.1 (hfibreA p hgp t) 0
      _ ≤ M * G p := by
        simp only [A, norm_mul, fibrePhase_norm, one_mul]
        exact mul_le_mul_of_nonneg_right hp.2 (integral_nonneg fun _ => sq_nonneg _)
  let : (cocompact ℝ).IsCountablyGenerated := by rw [cocompact_eq_atBot_atTop]; infer_instance
  have hF : Tendsto (fun t : ℝ => ∫ p, F t p ∂σ) (cocompact ℝ) (𝓝 (∫ _ : B, 0 ∂σ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => M * G p)
      (Eventually.of_forall fun t => ((hQ t).aestronglyMeasurable.norm.pow 2).integral_prod_right')
      (Eventually.of_forall fun t => (hbound t).mono fun p hp => by
        rwa [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]) (hG.const_mul M) ?_
    filter_upwards [hK, hgi, hP] with p hp hgp hnp
    let N (y : Y) := ∫ z, ‖K (p,y,z)‖^2 ∂μin
    have hKi := hp.1.integrable_norm_pow (by norm_num)
    have hN : Integrable N ν := hKi.integral_prod_left
    have hsec (t : ℝ) : AEStronglyMeasurable (fun y => Q t (p,y)) ν :=
      (spatialTrialDirectColumn_measurable μ hmP hmE hmK (hmA t) 0 |>.comp atBase).aestronglyMeasurable
    have hinner : Tendsto (F · p) (cocompact ℝ) (𝓝 (∫ _ : Y, 0 ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun y => N y * G p)
        (Eventually.of_forall fun t => (hsec t).norm.pow 2) ?_ (hN.mul_const (G p)) ?_
      · refine Eventually.of_forall fun t => ?_
        filter_upwards [hKi.prod_right_ae] with y hy
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h := spatialTrialKernelColumn_pointwise_bound μ (fun x => P (p,x)) (fun x => E (p,x))
          (K := fun z => K (p,z)) (hmK.comp atBase) (hfibreA p hgp t) 0 y hy
        simpa only [Q, spatialTrialDirectColumn, N, G, A, Function.comp_apply, id_eq,
          norm_mul, fibrePhase_norm, one_mul] using h
      · filter_upwards [hKi.prod_right_ae] with y hy
        have hmy : Measurable (fun z : X × Space3 => K (p,y,z)) := hmK.comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        have hky : MemLp (fun z : X × Space3 => K (p,y,z)) 2 μin :=
          (memLp_two_iff_integrable_sq_norm hmy.aestronglyMeasurable).mpr hy
        have h := tendsto_splitPairFibre_oscillation μ ϑ ε η
          (a := fun z => a (p,z)) (b := fun z => b (p,z)) (ω := fun z => ω (p,z))
          (ha.comp atBase) (hb.comp atBase) (hω.comp atBase) hnp
          (f := fun z => K (p,y,z) * g (p,z)) (hmy.mul (hmg.comp atBase)) (hky.integrable_mul hgp)
        have h' : Tendsto (fun t => Q t (p,y)) (cocompact ℝ) (𝓝 0) := by
          refine h.congr fun t => ?_
          unfold Q spatialTrialDirectColumn spatialTrialKernelColumn A
          apply integral_congr_ae
          exact Eventually.of_forall fun z => by
            simp only [j, splitPairFibreEnergy, zero_mul, neg_zero, cis, Complex.ofReal_zero,
              mul_zero, Complex.exp_zero, one_mul]
            rw [mul_left_comm]
        simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h'.norm.pow 2
    simpa only [integral_zero] using hinner
  rw [integral_zero] at hF
  exact hF.congr fun t => (integral_prod _ ((hQ t).integrable_norm_pow (by norm_num))).symm

end QG.Scalar.Scattering
