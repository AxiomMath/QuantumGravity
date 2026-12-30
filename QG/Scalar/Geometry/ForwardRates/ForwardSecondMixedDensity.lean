import QG.Scalar.Geometry.MassVariation.MassRayValueCoefficientCutoff
import QG.Scalar.Geometry.MassVariation.MassRayActualValueCoordinates
import QG.Scalar.Geometry.MassVariation.MassRayCanonicalResidual
import QG.Scalar.Geometry.MassVariation.MassRayFreeRates

/-! The differentiated mixed load on the affine free ray with the
stationary auxiliary fields frozen. -/

noncomputable section
open Filter Metric Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Geometry.Hamiltonian QG.Canonical
open private values_affine freeMetricValues from QG.Scalar.Geometry.MassVariation.MassRayActualValueCoordinates
open private densityJet_first_value densityJet_first_gradient from QG.Scalar.Geometry.MassVariation.RateExpansionFirst

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private abbrev LoadCoordinates := ValueCoordinates × (RateIndex → ℝ)

private def canonicalLoadPolynomial
    (K : RateIndex → RateIndex → ValueCoordinates → ℝ)
    (V : AuxiliarySlot → RateIndex → RateIndex → ValueCoordinates → ℝ) :
    AuxiliaryJet → LoadCoordinates → ℝ
  | .inl l => fun p => ∑ i, ∑ j, V l i j p.1 * p.2 i * p.2 j
  | .inr l => fun p => ∑ i, ∑ j, K i j p.1 * (rateGradientEntry l i * p.2 j + p.2 i * rateGradientEntry l j)

private theorem canonicalLoadPolynomial_smooth
    (K : RateIndex → RateIndex → ValueCoordinates → ℝ)
    (V : AuxiliarySlot → RateIndex → RateIndex → ValueCoordinates → ℝ)
    (hK : ∀ i j, ∀ n : ℕ, ContDiff ℝ n (K i j)) (hV : ∀ l i j, ∀ n : ℕ, ContDiff ℝ n (V l i j))
    (k : AuxiliaryJet) (n : ℕ) : ContDiff ℝ n (canonicalLoadPolynomial K V k) := by
  have hproj (i : RateIndex) : ContDiff ℝ n (fun p : LoadCoordinates => p.2 i) :=
    ((ContinuousLinearMap.proj i : (RateIndex → ℝ) →L[ℝ] ℝ).contDiff).comp contDiff_snd
  cases k with
  | inl l =>
    exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (((hV l i j n).comp contDiff_fst).mul (hproj i)).mul (hproj j)
  | inr l =>
    exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      ((hK i j n).comp contDiff_fst).mul ((contDiff_const.mul (hproj j)).add ((hproj i).mul contDiff_const))

private def frozenRayLoadCoordinates (y w : Amp) (a : Aux) (z : ℝ) (x : Space3) : LoadCoordinates :=
  ((baseDensityValues units y a x).coords, fun i => (baseDensityRates units y a x).entry i) +
    z • (freeMetricValues w x, fun i => freeMassRate w i x)

private theorem frozenRayLoadCoordinates_value (y w : Amp) (a : Aux)
    (hy : SmoothEnergy y) (hw : SmoothEnergy w) (z : ℝ) (x : Space3) :
    (frozenRayLoadCoordinates y w a z x).1 = (baseDensityValues units (y + z • w) a x).coords := by
  have h₀ := values_affine hy hw (fun _ => a) 0 x
  have hz := values_affine hy hw (fun _ => a) z x
  simp only [zero_smul,add_zero] at h₀
  dsimp only [frozenRayLoadCoordinates,Prod.fst_add,Prod.fst_smul]
  rw [h₀,hz]
  abel

private theorem frozenRayLoadCoordinates_rate (y w : Amp) (a : Aux)
    (hy : SmoothEnergy y) (hw : SmoothEnergy w) (ha : ∀ f ∈ auxFields a, Differentiable ℝ f)
    (z : ℝ) (x : Space3) (i : RateIndex) :
    (frozenRayLoadCoordinates y w a z x).2 i = (baseDensityRates units (y + z • w) a x).entry i := by
  simp only [frozenRayLoadCoordinates,Prod.snd_add,Pi.add_apply]
  have hY : SmoothEnergy (y + z • w) := fun n => x_add (hy n) (x_smul z (hw n))
  rw [baseDensityRates_eq_free_add hy ha,baseDensityRates_eq_free_add hY ha,freeMassRate_affine hy hw z]
  abel

private theorem canonicalLoadPolynomial_read
    (K : RateIndex → RateIndex → ValueCoordinates → ℝ)
    (V : AuxiliarySlot → RateIndex → RateIndex → ValueCoordinates → ℝ)
    (H : DensityValues) (D : DensityRates) (i : AuxiliaryJet)
    (hPos : 0 < H.metric.det)
    (hK : ∀ j k, K j k H.coords = rateEntry units H j k)
    (hV : ∀ l j k, V l j k H.coords = rateEntryVariation units H l j k) :
    canonicalLoadPolynomial K V i (H.coords, D.entry) =
      fderiv ℝ (densityAtJet units H D) 0 (unitJet i) := by
  cases i with
  | inl l =>
    simp only [canonicalLoadPolynomial,hV]
    exact (densityJet_first_value units _ _ hPos l).symm
  | inr l =>
    simp only [canonicalLoadPolynomial,hK]
    exact (densityJet_first_gradient units _ _ hPos l).symm

private theorem canonical_mixed_load_pointwise
    (K : RateIndex → RateIndex → ValueCoordinates → ℝ)
    (V : AuxiliarySlot → RateIndex → RateIndex → ValueCoordinates → ℝ)
    (hK : ∀ i j, ∀ n : ℕ, ContDiff ℝ n (K i j))
    (hV : ∀ l i j, ∀ n : ℕ, ContDiff ℝ n (V l i j))
    (y w : Amp) (a : Aux) (i : AuxiliaryJet) (x : Space3) {s : ℝ}
    (hRead : (fun z => canonicalLoadPolynomial K V i (frozenRayLoadCoordinates y w a z x)) =ᶠ[𝓝 s]
      fun z => canonicalLoadCoefficient units (y + z • w) a i x) :
    HasDerivAt (fun z => canonicalLoadCoefficient units (y + z • w) a i x)
      (fderiv ℝ (canonicalLoadPolynomial K V i) (frozenRayLoadCoordinates y w a s x)
        (freeMetricValues w x, fun j => freeMassRate w j x)) s := by
  have hLine : HasDerivAt (fun z => frozenRayLoadCoordinates y w a z x)
      (freeMetricValues w x, fun j => freeMassRate w j x) s := by
    simpa only [frozenRayLoadCoordinates,one_smul] using
      (((hasDerivAt_id' s).smul_const (freeMetricValues w x, fun j => freeMassRate w j x)).const_add
        ((baseDensityValues units y a x).coords,fun i => (baseDensityRates units y a x).entry i))
  have hS : ContDiff ℝ 1 (canonicalLoadPolynomial K V i) := by
    simpa using canonicalLoadPolynomial_smooth K V hK hV i 1
  have hD := ContDiff.differentiable_one hS (frozenRayLoadCoordinates y w a s x)
  exact (hD.hasFDerivAt.comp_hasDerivAt s hLine).congr_of_eventuallyEq hRead.symm

/-- The pointwise derivative of the canonical weak-load coefficient is the
chain rule of its explicit rate polynomial on the physical affine ray.
The extension can be chosen uniformly from the determinant margins. -/
theorem canonical_mixed_load_pointwise_of_determinant_margins
    (y w : Amp) (a : Aux) (hy : SmoothEnergy y) (hw : SmoothEnergy w)
    (ha : ∀ f ∈ auxFields a, Differentiable ℝ f) {m M r : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hDet : ∀ z ∈ ball (0 : ℝ) r, ∀ x,
      m ≤ (baseDensityValues units (y + z • w) a x).metric.det ∧
        (baseDensityValues units (y + z • w) a x).metric.det ≤ M) :
    ∃ K V,
      (∀ i j : RateIndex, ∀ n : ℕ, ContDiff ℝ n (K i j)) ∧
      (∀ l : AuxiliarySlot, ∀ i j : RateIndex, ∀ n : ℕ, ContDiff ℝ n (V l i j)) ∧
      ∀ (s : ℝ), s ∈ ball (0 : ℝ) r → ∀ (i : AuxiliaryJet) x,
        HasDerivAt (fun z => canonicalLoadCoefficient units (y + z • w) a i x)
          (fderiv ℝ (canonicalLoadPolynomial K V i) (frozenRayLoadCoordinates y w a s x)
            (freeMetricValues w x, fun j => freeMassRate w j x)) s := by
  classical
  choose K hK hKRead using fun i j => rateEntry_smooth_extension units i j hm hM
  choose V hV hVRead using fun l i j => rateEntryVariation_smooth_extension units l i j hm hM
  refine ⟨K,V,hK,hV,fun s hs i x => ?_⟩
  have hRead (z : ℝ) (hz : z ∈ ball (0 : ℝ) r) :
      canonicalLoadPolynomial K V i (frozenRayLoadCoordinates y w a z x) =
        canonicalLoadCoefficient units (y + z • w) a i x := by
    let H := baseDensityValues units (y + z • w) a x
    have hH : DensityValues.ofCoords H.coords = H := by cases H; rfl
    have hPos := hm.trans_le (hDet z hz x).1
    have h₁ := frozenRayLoadCoordinates_value y w a hy hw z x
    have h₂ := frozenRayLoadCoordinates_rate y w a hy hw ha z x
    have hK₀ (i j : RateIndex) : K i j (frozenRayLoadCoordinates y w a z x).1 = rateEntry units H i j := by
      rw [h₁]
      exact (hKRead i j H.coords (by rw [hH]; exact (hDet z hz x).1)
        (by rw [hH]; exact (hDet z hz x).2)).trans (by rw [hH])
    have hV₀ (l : AuxiliarySlot) (i j : RateIndex) :
        V l i j (frozenRayLoadCoordinates y w a z x).1 = rateEntryVariation units H l i j := by
      rw [h₁]
      exact (hVRead l i j H.coords (by rw [hH]; exact (hDet z hz x).1)
        (by rw [hH]; exact (hDet z hz x).2)).trans (by rw [hH])
    have hPair : frozenRayLoadCoordinates y w a z x =
        (H.coords, (baseDensityRates units (y + z • w) a x).entry) :=
      Prod.ext h₁ (funext h₂)
    exact hPair ▸ canonicalLoadPolynomial_read K V H _ i hPos
      (fun j k => h₁ ▸ hK₀ j k) (fun l j k => h₁ ▸ hV₀ l j k)
  exact canonical_mixed_load_pointwise K V hK hV y w a i x
    (mem_of_superset (isOpen_ball.mem_nhds hs) fun z hz => hRead z hz)

end QG.Scalar.Geometry.Dirichlet
