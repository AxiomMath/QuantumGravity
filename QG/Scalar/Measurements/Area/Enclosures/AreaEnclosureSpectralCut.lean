import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureStandardSum
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCompactLeakage

/-! Actual momentum spectral cuts and compact profiles for the enlargement. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.Recognition
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory.Enlargement

open private areaEnclosureProjection_contract from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureLayerCake
open private areaEnclosureProjection_split from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureModularMoment

variable {H : Hilbert}

theorem highCut_contract (p : Spectrum H) (R : ℝ) (v : H.E) :
    ‖p.P (Ioi R) v‖ ≤ ‖v‖ :=
  areaEnclosureProjection_contract p v measurableSet_Ioi

/-- Low support is the fixed-point condition for the actual orthogonal
spectral projection. The endpoint R stays on the low side. -/
theorem highCut_zero_of_lowCut_fixed (p : Spectrum H) (R : ℝ) {v : H.E}
    (hLow : p.P (Iic R) v = v) : p.P (Ioi R) v = 0 := by
  have h := areaEnclosureProjection_split p R v
  rw [hLow] at h
  exact add_left_cancel (h.trans (add_zero v).symm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The actual white conjugation and the low-frequency projection specify
the simultaneous real and low-frequency fixed points. -/
def lowBandReal (L : E →L[ℂ] E) (J : E ≃ₛₗᵢ[starRingEnd ℂ] E) : Submodule ℝ E where
  carrier := {v | L v = v ∧ J v = v}
  zero_mem' := ⟨map_zero L, map_zero J⟩
  add_mem' := fun {x y} hx hy => by
    change L (x + y) = x + y ∧ J (x + y) = x + y
    exact ⟨by rw [map_add, hx.1, hy.1], by rw [map_add, hx.2, hy.2]⟩
  smul_mem' := fun r {v} hv => by
    change L ((r : ℂ) • v) = (r : ℂ) • v ∧ J ((r : ℂ) • v) = (r : ℂ) • v
    exact ⟨by rw [map_smul, hv.1], by rw [J.map_smulₛₗ, Complex.conj_ofReal, hv.2]⟩

theorem lowBandReal_closed (L : E →L[ℂ] E) (J : E ≃ₛₗᵢ[starRingEnd ℂ] E) :
    IsClosed (lowBandReal L J : Set E) :=
  (isClosed_eq L.continuous continuous_id).inter (isClosed_eq J.continuous continuous_id)

theorem lowBandReal_isotropic (L : E →L[ℂ] E) (J : E ≃ₛₗᵢ[starRingEnd ℂ] E) :
    Isotropic (lowBandReal L J) := by
  intro x hx y hy
  have hNorm : ‖x + Complex.I • y‖ = ‖x - Complex.I • y‖ := calc
    _ = ‖J (x + Complex.I • y)‖ := (J.norm_map _).symm
    _ = _ := by rw [map_add, J.map_smulₛₗ, Complex.conj_I, hx.2, hy.2, neg_smul, ← sub_eq_add_neg]
  have hPlus := norm_add_sq (𝕜 := ℂ) x (Complex.I • y)
  have hMinus := norm_sub_sq (𝕜 := ℂ) x (Complex.I • y)
  rw [inner_smul_right] at hPlus hMinus
  change _ = ‖x‖ ^ 2 + 2 * (Complex.I * ⟪x, y⟫_ℂ).re + ‖Complex.I • y‖ ^ 2 at hPlus
  change _ = ‖x‖ ^ 2 - 2 * (Complex.I * ⟪x, y⟫_ℂ).re + ‖Complex.I • y‖ ^ 2 at hMinus
  rw [Complex.mul_re, Complex.I_re, Complex.I_im] at hPlus hMinus
  nlinarith only [hPlus, hMinus, congrArg (fun t : ℝ => t ^ 2) hNorm]

theorem highCut_zero_on_lowBandReal (p : Spectrum H) (R : ℝ)
    (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E) (v : H.E)
    (hv : v ∈ lowBandReal (p.P (Iic R)) J) : p.P (Ioi R) v = 0 :=
  highCut_zero_of_lowCut_fixed p R hv.1

/-- Standardness and the closed graph on the original spectral carrier
after adjoining the exact real low-band fixed space. -/
theorem standard_sum_lowBand (p : Spectrum H) (R : ℝ)
    (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E) (K : Submodule ℝ H.E)
    {B α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hClosed : IsClosed (K : Set H.E)) (hSep : Separated K)
    (hDense : Dense (complexDomain K)) (hProp : ComplexPropagation K (p.P (Ioi R)) B α) :
    let C_R := lowBandReal (p.P (Iic R)) J
    let K_R := K ⊔ C_R
    Disjoint K C_R ∧ IsClosed (K_R : Set H.E) ∧ Separated K_R ∧
    IsClosed (tomitaGraph K_R) ∧ Dense (Prod.fst '' tomitaGraph K_R) ∧
    ∀ ⦃v w w' : H.E⦄, (v, w) ∈ tomitaGraph K_R → (v, w') ∈ tomitaGraph K_R → w = w' :=
  standard_sum hα hα₁ hClosed (lowBandReal_closed _ _) hSep hDense
    (lowBandReal_isotropic _ _) hProp (highCut_zero_on_lowBandReal p R J)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The existing compact-profile estimate supplies exactly the complex
propagation input of the closed-sum proof on the unchanged Hilbert carrier. -/
theorem complexPropagation_of_profiles (p : Spectrum H) (K : Submodule ℝ H.E)
    {D a b C₀ ℏ : ℝ} (hD : 0 ≤ D) (hab : a ≤ b) (ha : -D ≤ a) (hb : b ≤ D)
    (hC₀ : 0 ≤ C₀)
    (hProfiles : ∀ f ∈ K, ∀ g ∈ K, ∃ q : ℝ → F,
      MemLp q 2 (volume.restrict (Icc a b)) ∧
      Real.sqrt (∫ x in Icc a b, ‖q x‖ ^ 2) ≤ C₀ * (‖f‖ + ‖g‖) ∧
      p.law (f + Complex.I • g) =
        areaEnclosureRadialLaw (fun x => areaEnclosurePhysicalFourier ℏ a b q x)) :
    let α := areaRadialPropagationExponent
    let C := max 1 (Real.sqrt (2/ℏ) * ((Real.sqrt (2*Real.pi))⁻¹ * Real.sqrt (b-a)) * C₀)
    ∀ R ≥ (1 : ℝ), ComplexPropagation K (p.P (Ioi R))
      ((Real.log (592*C^(1-α))+(576*D+1)*(1-α))*R) α := by
  intro α C R hR f hf g hg
  obtain ⟨q, hq, hBound, hMeasure⟩ := hProfiles f hf g hg
  have hNorm : ‖f + Complex.I • g‖ ≤ ‖f‖ + ‖g‖ := by
    simpa only [norm_smul, Complex.norm_I, one_mul] using norm_add_le f (Complex.I • g)
  exact areaEnclosurePropagation_of_compactProfile p _ hD hab ha hb hC₀
    hNorm hq hBound hMeasure R hR

end QG.Scalar.Laboratory.Enlargement
