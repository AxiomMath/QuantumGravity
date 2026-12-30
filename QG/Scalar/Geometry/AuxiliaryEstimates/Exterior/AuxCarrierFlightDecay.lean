import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorJetNorm
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierEndCharge

/-! The sharp coordinate weights give the canonical spatial Fréchet weights. -/

noncomputable section
open Set QG.ScalarModel
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open Gauge QG.Canonical.Lab

private theorem norm_iteratedFDeriv_carrierSlice_le {f : Function4} {O : Set Four}
    (hO : IsOpen O) {t : ℝ} {x : Space3} (hp : (t,x) ∈ O) {n : ℕ}
    (hf : ContDiffOn ℝ n f O) :
    ‖iteratedFDeriv ℝ n (fun y => f (t,y)) x‖ ≤ ‖iteratedFDeriv ℝ n f (t,x)‖ := by
  let A : Space3 →L[ℝ] Four := (0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)
  let b : Four := (t,0)
  let g (p : Four) := f (p+b)
  let O' := (fun p : Four => p+b) ⁻¹' O
  let U := A ⁻¹' O'
  have hO' : IsOpen O' := hO.preimage (continuous_id.add continuous_const)
  have hU : IsOpen U := hO'.preimage A.continuous
  have hA (y : Space3) : A y + b = (t,y) := by simp [A,b]
  have hx : A x ∈ O' := by change A x+b ∈ O; rwa [hA]
  have hg : ContDiffOn ℝ n g O' :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ h => h)
  have he := A.iteratedFDerivWithin_comp_right hg hO'.uniqueDiffOn hU.uniqueDiffOn
    hx (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hU (show x ∈ U from hx),
    iteratedFDerivWithin_of_isOpen _ hO' hx] at he
  have hs : f ∘ (fun y => (t,y)) = g ∘ A := funext fun y => congrArg f (hA y).symm
  change ‖iteratedFDeriv ℝ n (f ∘ fun y => (t,y)) x‖ ≤ _
  rw [hs,he]
  have he' : iteratedFDeriv ℝ n g (A x) = iteratedFDeriv ℝ n f (t,x) := by
    rw [show g = fun p => f (p+b) from rfl, iteratedFDeriv_comp_add_right, hA]
  rw [he']
  have hNormA : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one
    (fun y => by simp [A,Prod.norm_def])
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg A) hNormA)

private theorem bracket_mul_endRateWeight_le_one (x : Space3) : bracket x * endRateWeight x ≤ 1 := by
  rw [endRateWeight, ← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity : 0 < 1 + ‖x‖)).mpr
  rw [one_mul, bracket, Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [norm_nonneg x]⟩

/-- The coordinate words at a fixed date yield the exact canonical
`Lab.decays` norm. The constant at order `n` may depend on the date and data. -/
theorem carrierSlice_decays_of_words {f : Function4} {O : Set Four} (hO : IsOpen O)
    {t : ℝ} (ht : ∀ x : Space3, (t,x) ∈ O) (k : ℕ)
    (hf : ∀ n : ℕ, ContDiffOn ℝ n f O)
    (h : ∀ n : ℕ, ∃ C ≥ 0, ∀ x (L : List Index), L.length = n →
      ‖exteriorD4Word L f (t,x)‖ ≤ C * endRateWeight x ^ (n+k)) :
    decays k (fun x => f (t,x)) := by
  intro n
  obtain ⟨C,hC,hWords⟩ := h n
  refine ⟨4^n*C,fun x => ?_⟩
  have hSpacetime : ‖iteratedFDeriv ℝ n f (t,x)‖ ≤ (4 : ℝ)^n * (C * endRateWeight x ^ (n+k)) := by
    apply exterior_multilinear_norm_le _ (by unfold endRateWeight; positivity)
    intro L
    rw [← exteriorD4Word_ofFn_eq_iteratedFDeriv hO (hf n) L (ht x)]
    exact hWords x (List.ofFn L) List.length_ofFn
  have hSpatial := (norm_iteratedFDeriv_carrierSlice_le hO (ht x) (hf n)).trans hSpacetime
  calc
    _ ≤ bracket x ^ (n+k) * (4^n * (C * endRateWeight x ^ (n+k))) :=
      mul_le_mul_of_nonneg_left hSpatial (by unfold bracket; positivity)
    _ = (4^n*C) * (bracket x * endRateWeight x) ^ (n+k) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by unfold bracket endRateWeight; positivity) (bracket_mul_endRateWeight_le_one x))

end QG.Scalar.Geometry.AuxiliaryPrice
