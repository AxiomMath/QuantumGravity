import QG.Scalar.Geometry.Radial.Evolution.RadialPrincipalSpectrum
import QG.Scalar.Geometry.Radial.Evolution.RadialInverseEnergy

/-! Hermitian spectra for the exact diagonal radial symmetrizer. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private def hermitianPart (d : Space3 → ℂ) (k : Space3) : ℂ :=
  (1/2 : ℂ) * (d k + conj (d (-k)))

private theorem hermitianPart_properties {d : Space3 → ℂ} (hd : Measurable d)
    (h₁ : Integrable d) (hp : MemLp (fun k => ‖k‖ * ‖d k‖) 1 volume) :
    Measurable (hermitianPart d) ∧ Integrable (hermitianPart d) ∧
      (∀ k, conj (hermitianPart d (-k)) = hermitianPart d k) ∧
      inverseReal (hermitianPart d) = inverseReal d ∧
      MemLp (fun k => ‖k‖ * ‖hermitianPart d k‖) 1 volume ∧
      lpNorm (fun k => ‖k‖ * ‖hermitianPart d k‖) 1 volume ≤
        lpNorm (fun k => ‖k‖ * ‖d k‖) 1 volume := by
  let d' (k : Space3) := conj (d (-k))
  have hd' : Measurable d' := Complex.continuous_conj.measurable.comp (hd.comp measurable_neg)
  have h₁' : Integrable d' := (Measure.measurePreserving_neg volume).integrable_comp_of_integrable
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp h₁)
  have hM : Measurable (hermitianPart d) := measurable_const.mul (hd.add hd')
  have hI : Integrable (hermitianPart d) := by
    change Integrable (fun k => (1/2 : ℂ) * ((d+d') k))
    exact (h₁.add h₁').const_mul _
  have hS (k : Space3) : conj (hermitianPart d (-k)) = hermitianPart d k := by
    simp only [hermitianPart, map_mul,map_add,map_div₀,map_one,Complex.conj_ofNat,
      Complex.conj_conj,neg_neg]
    ring
  refine ⟨hM,hI,hS,?_,?_⟩
  · funext x
    unfold inverseReal
    let f (k : Space3) := cis ⟪k,x⟫_ℝ * d k
    have hF : Integrable f := h₁.norm.mono' (by dsimp [f,cis]; fun_prop) (.of_forall fun k => by
      simp [f,cis,Complex.norm_exp,Complex.mul_re])
    have hFneg : Integrable (fun k => conj (f (-k))) :=
      (Measure.measurePreserving_neg volume).integrable_comp_of_integrable
        (Complex.conjCLE.toContinuousLinearMap.integrable_comp hF)
    have he (k : Space3) : cis ⟪k,x⟫_ℝ * hermitianPart d k =
        (1/2 : ℂ) * (f k + conj (f (-k))) := by
      have hcis : conj (cis ⟪-k,x⟫_ℝ) = cis ⟪k,x⟫_ℝ := by
        simp only [cis,inner_neg_left,← Complex.exp_conj,map_mul,Complex.conj_I,
          Complex.ofReal_neg,map_neg,Complex.conj_ofReal,neg_mul,mul_neg,neg_neg]
      simp only [f,hermitianPart,map_mul,hcis]
      ring
    change _ = (2 * Real.pi) ^ (-3/2 : ℝ) * (∫ k, f k).re
    simp_rw [he]
    rw [integral_const_mul,integral_add hF hFneg,integral_conj,integral_neg_eq_self f volume,
      Complex.mul_re,Complex.add_re,Complex.conj_re]
    norm_num
    left
    ring
  · let F (k : Space3) := ‖k‖ * ‖d k‖
    let G (k : Space3) := (1/2 : ℝ) * (F k + F (-k))
    have hPres := Measure.measurePreserving_neg (volume : Measure Space3)
    have hN : MemLp (fun k => F (-k)) 1 volume := hp.comp_measurePreserving hPres
    have hG : MemLp G 1 volume := (hp.add hN).const_mul _
    have hLe (k : Space3) : ‖k‖ * ‖hermitianPart d k‖ ≤ G k := by
      change _ ≤ (1/2 : ℝ) * (‖k‖ * ‖d k‖ + ‖-k‖ * ‖d (-k)‖)
      rw [norm_neg,hermitianPart,norm_mul]
      have hh : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num
      rw [hh]
      calc
        _ ≤ ‖k‖ * ((1/2 : ℝ) * (‖d k‖ + ‖d (-k)‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((norm_add_le _ _).trans_eq (by rw [Complex.norm_conj])) (by norm_num)) (norm_nonneg _)
        _ = _ := by ring
    have hNonneg (k : Space3) : 0 ≤ ‖k‖ * ‖hermitianPart d k‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hn (k : Space3) : ‖‖k‖ * ‖hermitianPart d k‖‖ ≤ G k :=
      (Real.norm_of_nonneg (hNonneg k)).trans_le (hLe k)
    have hFS : MemLp (fun k => ‖k‖ * ‖hermitianPart d k‖) 1 volume := by
      exact hG.mono' ((measurable_norm.mul hM.norm).aestronglyMeasurable) (.of_forall hn)
    refine ⟨hFS, (lpNorm_mono_real hG hn).trans ?_⟩
    have hEq : lpNorm (fun k => F (-k)) 1 volume = lpNorm F 1 volume := by
      change (eLpNorm (F ∘ (fun k => -k)) 1 volume).toReal = (eLpNorm F 1 volume).toReal
      rw [eLpNorm_comp_measurePreserving hp.aestronglyMeasurable hPres]
    change lpNorm ((1/2 : ℝ) • (F + fun k => F (-k))) 1 volume ≤ _
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    exact (mul_le_mul_of_nonneg_left (lpNorm_add_le hp (g := fun k => F (-k)) (by norm_num)) (by norm_num)).trans
      (by rw [hEq]; linarith)

/-- The decaying part of each diagonal symmetrizer entry has a Hermitian
integrable spectrum with one compact-date uniform Fourier moment. -/
theorem radial_principal_weight_hermitian_spectra_on_compact
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ (c : Component) (b : Option Axis), ∃ d : Space3 → ℂ,
      Measurable d ∧ Integrable d ∧ (∀ k, conj (d (-k)) = d k) ∧
      (fun x => radialPrincipalWeight A t x c b - 1) = inverseReal d ∧
      MemLp (fun k => ‖k‖ * ‖d k‖) 1 volume ∧
      lpNorm (fun k => ‖k‖ * ‖d k‖) 1 volume ≤ C := by
  obtain ⟨M,hM,hM'⟩ := radial_wave_coefficient_spectrum_on_compact A hK (1/2)
  obtain ⟨N,hN,hN'⟩ := radial_wave_coefficient_spectrum_on_compact A hK (-3/2)
  refine ⟨max M N,hM.trans (le_max_left _ _),fun t ht c b => ?_⟩
  obtain ⟨e,he,hIe,hPe,hEe,hBe⟩ := hM' t ht
  obtain ⟨f,hf,hIf,hPf,hEf,hBf⟩ := hN' t ht
  obtain ⟨hE,hI,hS,hInv,hL,hB⟩ := hermitianPart_properties he hIe hEe
  obtain ⟨hE',hI',hS',hInv',hL',hB'⟩ := hermitianPart_properties hf hIf hEf
  have hPlus : (fun x => (1 + (A.a t).2.1 x) * conf (A.D t) ‖x‖ ^ 2 - 1) =
      inverseReal (hermitianPart e) := by
    rw [hInv,← hPe]
    funext x
    rw [(radial_wave_coefficient_physical_readout A t x).1]
  have hMinus : (fun x => (1 + (A.a t).2.1 x) * (conf (A.D t) ‖x‖ ^ 6)⁻¹ - 1) =
      inverseReal (hermitianPart f) := by
    rw [hInv',← hPf]
    funext x
    rw [(radial_wave_coefficient_physical_readout A t x).2]
  rcases c with c | c <;> cases b <;> first
    | exact ⟨hermitianPart e,hE,hI,hS,hPlus,hL,(hB.trans hBe).trans (le_max_left M N)⟩
    | exact ⟨hermitianPart f,hE',hI',hS',hMinus,hL',(hB'.trans hBf).trans (le_max_right M N)⟩

end QG.Scalar.Geometry.Dirichlet
