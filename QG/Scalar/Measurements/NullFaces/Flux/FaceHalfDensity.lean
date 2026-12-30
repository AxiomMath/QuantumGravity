import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergySigma

/-! Energy-dense physical reads approximate the entire prescribed half completion. -/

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

open private halfEnergyConstant_lt_top from QG.Scalar.Measurements.NullFaces.Flux.FaceWardDensity

theorem faceHalf_energy_bound (hb : 0 < B) (hF : energyDomain positive B F)
    (hG : energyDomain positive B G) :
    dist (faceHalf hF.1) (faceHalf hG.1) ≤
      Real.sqrt (halfEnergyConstant B).toReal * dist (faceEnergy hF) (faceEnergy hG) := by
  have he := faceEnergy_sub hb hF hG
  have h := ENNReal.toReal_mono (ENNReal.mul_lt_top (halfEnergyConstant_lt_top B) he.2.2).ne
    (faceHalfSq_le_energyForm hb he)
  rw [faceHalf_dist]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg,faceEnergy_dist_sq hb,halfNorm,
    Real.sq_sqrt ENNReal.toReal_nonneg,← ENNReal.toReal_mul]
  exact h

theorem faceHalf_of_energy_tendsto (hb : 0 < B) (hF : energyDomain positive B F)
    {f : ℕ → Profile} (hf : ∀ n, energyDomain positive B (f n))
    (ht : Tendsto (fun n => faceEnergy (hf n)) atTop (𝓝 (faceEnergy hF))) :
    Tendsto (fun n => faceHalf (hf n).1) atTop (𝓝 (faceHalf hF.1)) := by
  rw [tendsto_iff_dist_tendsto_zero] at ht ⊢
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => faceHalf_energy_bound hb (hf n) hF)
    (by simpa only [mul_zero] using ht.const_mul (Real.sqrt (halfEnergyConstant B).toReal))

variable {ι : Type} {r : ι → Profile}

theorem faceEnergy_approx (hb : 0 < B) (hr : ∀ i, energyDomain positive B (r i))
    (hd : ∀ G, energyDomain positive B G → ∀ ε > (0:ℝ),
      ∃ i, energyForm positive B (r i-G) < ENNReal.ofReal ε)
    (hF : energyDomain positive B F) :
    ∃ i : ℕ → ι, Tendsto (fun n => faceEnergy (hr (i n))) atTop (𝓝 (faceEnergy hF)) := by
  have h (n : ℕ) := hd F hF ((1/((n:ℝ)+1))^2) (by positivity)
  choose i hi using h
  refine ⟨i, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun _ => dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  apply le_of_sq_le_sq _ (by positivity)
  rw [faceEnergy_dist_sq hb]
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (hi n).le

/-- There is no density premise on arbitrary half traces. Only the AC energy domain is used. -/
theorem faceHalf_approx (hb : 0 < B) (hr : ∀ i, energyDomain positive B (r i))
    (hd : ∀ G, energyDomain positive B G → ∀ ε > (0:ℝ),
      ∃ i, energyForm positive B (r i-G) < ENNReal.ofReal ε)
    (hF : completed B F) :
    ∃ i : ℕ → ι, Tendsto (fun n => faceHalf (hr (i n)).1) atTop (𝓝 (faceHalf hF)) := by
  have h (n : ℕ) := hF.2.2 ((1/((n:ℝ)+1))^2) (by positivity)
  choose G hG hFG using h
  have he (n : ℕ) : energyDomain positive B (G n) := faceEnergyDomain_smooth hb (hG n)
  have hdG (n : ℕ) : ∃ i, dist (faceHalf (hr i).1) (faceHalf (he n).1) < 1/((n:ℝ)+1) := by
    obtain ⟨j,hj⟩ := faceEnergy_approx hb hr hd (he n)
    obtain ⟨l,hl⟩ := (Metric.tendsto_nhds.mp
      (faceHalf_of_energy_tendsto hb (he n) (fun m => hr (j m)) hj) _ (by positivity :
        (0:ℝ) < 1/((n:ℝ)+1))).exists
    exact ⟨_,hl⟩
  choose i hi using hdG
  have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨i, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun _ => dist_nonneg) _ (show Tendsto
    (fun n : ℕ => 1/((n:ℝ)+1) + 1/((n:ℝ)+1)) atTop (𝓝 0) by simpa using ht.add ht)
  intro n
  refine (dist_triangle _ (faceHalf (he n).1) _).trans (add_le_add (hi n).le ?_)
  rw [dist_comm,faceHalf_dist,halfNorm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt ENNReal.toReal_nonneg]
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (hFG n).le

end QG.Scalar.Measurements.Stations
