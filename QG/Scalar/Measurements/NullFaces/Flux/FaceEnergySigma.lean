import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCoordinates

/-! Continuity of the negative affine current in the original energy topology. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff Topology NNReal ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b : ℝ} {z : Label} {D : Diamond e b z} {positive : Bool}

open scoped InnerProductSpace
attribute [local instance] faceMasterSpeciesCountable faceMasterModeCountable
  faceMasterModeMeasurable faceMasterModeSingleton

variable {B : ℝ} {F G : Profile}

private theorem faceDerivative_sub (hb : 0 < B) (hF : energyDomain positive B F)
    (hG : energyDomain positive B G) :
    (faceDerivative_memLp (faceEnergy_sub hb hF hG)).toLp _ =
      (faceDerivative_memLp hF).toLp _ - (faceDerivative_memLp hG).toLp _ := by
  have h (j : ModeIndex) : ∀ᵐ t ∂(volume.restrict (Ioo 0 B)),
      deriv ((F-G) j) t = deriv (F j) t - deriv (G j) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (hF.2.1 j).ae_differentiableAt,
      ae_restrict_of_ae (hG.2.1 j).ae_differentiableAt] with t ht hd hd'
    have ht' : t ∈ uIcc 0 B := by rw [uIcc_of_le hb.le]; exact Ioo_subset_Icc_self ht
    exact ((hd ht').hasDerivAt.sub (hd' ht').hasDerivAt).deriv
  have he : ∀ᵐ p ∂faceAffineMeasure B, ∀ j, deriv ((F-G) j) p.2 =
      deriv (F j) p.2 - deriv (G j) p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr h)
  rw [← MemLp.toLp_sub]
  apply Lp.ext
  filter_upwards [he,(faceDerivative_memLp (faceEnergy_sub hb hF hG)).coeFn_toLp,
    ((faceDerivative_memLp hF).sub (faceDerivative_memLp hG)).coeFn_toLp] with p hp hu hv
  rw [hu,hv]
  exact hp p.1

theorem faceEnergy_sub_eq (hb : 0 < B) (hF : energyDomain positive B F)
    (hG : energyDomain positive B G) :
    faceEnergy (faceEnergy_sub hb hF hG) = faceEnergy hF - faceEnergy hG := by
  have he : (faceAngular_memLp (faceEnergy_sub hb hF hG)).toLp _ =
      (faceAngular_memLp hF).toLp _ - (faceAngular_memLp hG).toLp _ := by
    rw [← MemLp.toLp_sub]
    apply Lp.ext
    filter_upwards [(faceAngular_memLp (faceEnergy_sub hb hF hG)).coeFn_toLp,
      ((faceAngular_memLp hF).sub (faceAngular_memLp hG)).coeFn_toLp] with p hu hv
    rw [hu,hv]
    simp only [faceMasterProfile,faceMasterCentrifugal,Pi.sub_apply,sub_div,mul_sub]
  unfold faceEnergy
  rw [he,faceDerivative_sub hb hF hG]
  rfl

theorem faceEnergy_dist_sq (hb : 0 < B) (hF : energyDomain positive B F)
    (hG : energyDomain positive B G) :
    dist (faceEnergy hF) (faceEnergy hG) ^ 2 = (energyForm positive B (F-G)).toReal := by
  rw [dist_eq_norm,← faceEnergy_sub_eq hb,faceEnergy_norm_sq]

theorem facePosition_continuity (hb : 0 < B) (hF : energyDomain positive B F)
    (hG : energyDomain positive B G) :
    dist (facePosition hb hF) (facePosition hb hG) ≤ B * dist (faceEnergy hF) (faceEnergy hG) := by
  rw [dist_eq_norm,dist_eq_norm,← faceEnergy_sub_eq hb]
  have he : facePosition hb (faceEnergy_sub hb hF hG) = facePosition hb hF - facePosition hb hG :=
    MemLp.toLp_sub (facePosition_memLp hb hF) (facePosition_memLp hb hG)
  rw [← he]
  exact facePosition_norm hb _

private theorem faceAffineInner {f g : Profile}
    (hf : MemLp (faceMasterProfile f) 2 (faceAffineMeasure B))
    (hg : MemLp (faceMasterProfile g) 2 (faceAffineMeasure B)) :
    (fun p : ModeIndex × ℝ => ⟪hf.toLp _ p, hg.toLp _ p⟫_ℝ)
      =ᵐ[faceAffineMeasure B] fun p => f p.1 p.2 * g p.1 p.2 := by
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with p hu hv
  rw [hu,hv]
  exact real_inner_comm _ _

private theorem faceAffineIntegral {f : ModeIndex × ℝ → ℝ} (h : Integrable f (faceAffineMeasure B)) :
    (∫ p, f p ∂faceAffineMeasure B) = ∑' j, ∫ t in Ioo 0 B, f (j,t) := by
  unfold faceAffineMeasure at h ⊢
  rw [integral_prod _ h]
  convert integral_countable h.integral_prod_left using 1
  simp [measureReal_def]

theorem faceSigma_affine (hb : 0 < B) (hF : energyDomain positive B F)
    (hG : energyDomain positive B G) :
    faceSigma B F G =
      -(⟪facePosition hb hF,(faceEnergy hG).fst⟫_ℝ -
        ⟪(faceEnergy hF).fst,facePosition hb hG⟫_ℝ) := by
  have h₁ := faceAffineInner (facePosition_memLp hb hF) (faceDerivative_memLp hG)
  have h₂ := faceAffineInner (faceDerivative_memLp hF) (facePosition_memLp hb hG)
  have hI₁ := (L2.integrable_inner (𝕜 := ℝ) (facePosition hb hF) (faceEnergy hG).fst).congr h₁
  have hI₂ := (L2.integrable_inner (𝕜 := ℝ) (faceEnergy hF).fst (facePosition hb hG)).congr h₂
  change faceSigma B F G = -(⟪(facePosition_memLp hb hF).toLp _,(faceDerivative_memLp hG).toLp _⟫_ℝ -
    ⟪(faceDerivative_memLp hF).toLp _,(facePosition_memLp hb hG).toLp _⟫_ℝ)
  rw [L2.inner_def,L2.inner_def,integral_congr_ae h₁,integral_congr_ae h₂,
    ← integral_sub hI₁ hI₂]
  unfold faceMasterRadialDerivative
  rw [faceAffineIntegral (f := fun p => F p.1 p.2 * deriv (G p.1) p.2 -
    deriv (F p.1) p.2 * G p.1 p.2) (hI₁.sub hI₂)]
  unfold faceSigma
  congr 1
  refine tsum_congr fun j => ?_
  rw [intervalIntegral.integral_of_le hb.le,integral_Ioc_eq_integral_Ioo]

private theorem facePosition_tendsto (hb : 0 < B) (hF : energyDomain positive B F)
    {f : ℕ → Profile} (hf : ∀ n, energyDomain positive B (f n))
    (ht : Tendsto (fun n => faceEnergy (hf n)) atTop (𝓝 (faceEnergy hF))) :
    Tendsto (fun n => facePosition hb (hf n)) atTop (𝓝 (facePosition hb hF)) := by
  rw [tendsto_iff_dist_tendsto_zero] at ht ⊢
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => facePosition_continuity hb (hf n) hF)
    (by simpa only [mul_zero] using ht.const_mul B)

theorem faceSigma_tendsto (hb : 0 < B) (hF : energyDomain positive B F)
    (hG : energyDomain positive B G) {f g : ℕ → Profile}
    (hf : ∀ n, energyDomain positive B (f n)) (hg : ∀ n, energyDomain positive B (g n))
    (ht : Tendsto (fun n => faceEnergy (hf n)) atTop (𝓝 (faceEnergy hF)))
    (hu : Tendsto (fun n => faceEnergy (hg n)) atTop (𝓝 (faceEnergy hG))) :
    Tendsto (fun n => faceSigma B (f n) (g n)) atTop (𝓝 (faceSigma B F G)) := by
  have hD : Continuous (@WithLp.fst 2 (FaceAffineL2 B) (FaceAffineL2 B)) :=
    WithLp.continuous_fst _ _ _
  simp_rw [faceSigma_affine hb hF hG,faceSigma_affine hb (hf _) (hg _)]
  exact (((facePosition_tendsto hb hF hf ht).inner (𝕜 := ℝ)
    (hD.continuousAt.tendsto.comp hu)).sub ((hD.continuousAt.tendsto.comp ht).inner
    (𝕜 := ℝ) (facePosition_tendsto hb hG hg hu))).neg

end QG.Scalar.Measurements.Stations
