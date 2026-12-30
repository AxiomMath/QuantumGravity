import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosurePhysicalLeakage

/-! The enclosure inequalities on the actual compact-profile representation
once its radial law and Tomita graph are identified. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.Recognition
open scoped ENNReal

namespace QG.Scalar.Laboratory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {H : Hilbert}

/-- Dividing the physical amplitude by √p keeps the action normalization
as the factor √(2/ℏ) multiplying the compact interval transform. -/
def areaEnclosurePhysicalFourier (ℏ a b : ℝ) (q : ℝ → E) (z : ℂ) : E :=
  Real.sqrt (2/ℏ) • areaEnclosureCompactFourier a b q z

omit [CompleteSpace E] in
theorem areaEnclosurePhysicalFourier_differentiable {ℏ a b : ℝ} {q : ℝ → E}
    (hq : MemLp q 2 (volume.restrict (Icc a b))) :
    Differentiable ℂ (areaEnclosurePhysicalFourier ℏ a b q) := by
  have h := areaEnclosureCompactFourier_differentiable (hq.integrable (by norm_num))
  exact h.const_smul ((Real.sqrt (2/ℏ) : ℝ) : ℂ)

omit [CompleteSpace E] in
/-- The positive momentum measure in physical units. -/
theorem areaEnclosurePhysicalFourier_law {ℏ a b : ℝ} (hℏ : 0 < ℏ) (q : ℝ → E) :
    areaEnclosureRadialLaw (fun p => areaEnclosurePhysicalFourier ℏ a b q p) =
      (volume.restrict (Ioi 0)).withDensity
        (fun p : ℝ => ENNReal.ofReal ((2/ℏ)*p*‖areaEnclosureCompactFourier a b q p‖^2)) := by
  unfold areaEnclosureRadialLaw areaEnclosurePhysicalFourier
  congr 1
  funext p
  congr 1
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (div_nonneg (by norm_num) hℏ.le)]
  ring

theorem areaEnclosurePhysicalFourier_reflect_norm {ℏ a b : ℝ} (q : ℝ → E)
    (J : E →ₗᵢ[ℝ] E) (hJ : ∀ c : ℂ, ∀ y, J (c • y) = (star c) • J y)
    (p : ℝ) :
    ‖areaEnclosurePhysicalFourier ℏ a b (fun x => J (q x)) p‖ =
      ‖areaEnclosurePhysicalFourier ℏ a b q (-p : ℝ)‖ := by
  unfold areaEnclosurePhysicalFourier
  rw [areaEnclosureCompactFourier_reflect q J hJ]
  rw [← map_smul, J.norm_map]

/-- The original propagation estimate with the exact p>R projection.
The fixed compact offset interval and the profile L² control determine
the constant. The radial law is supplied by the physical representation. -/
theorem areaEnclosurePropagation_of_compactProfile (P : Spectrum H) (v : H.E)
    {D a b C₀ M ℏ : ℝ} (hD : 0 ≤ D) (hab : a ≤ b) (ha : -D ≤ a) (hb : b ≤ D)
    (hC₀ : 0 ≤ C₀) (hM : ‖v‖ ≤ M) {q : ℝ → E}
    (hq : MemLp q 2 (volume.restrict (Icc a b)))
    (hProfile : Real.sqrt (∫ x in Icc a b, ‖q x‖^2) ≤ C₀*M)
    (hLaw : P.law v = areaEnclosureRadialLaw (fun p => areaEnclosurePhysicalFourier ℏ a b q p)) :
    let α := areaRadialPropagationExponent
    let C := max 1 (Real.sqrt (2/ℏ) * ((Real.sqrt (2*Real.pi))⁻¹ * Real.sqrt (b-a)) * C₀)
    ∀ R ≥ (1 : ℝ), ‖v‖ ≤ Real.exp ((Real.log (592*C^(1-α))+(576*D+1)*(1-α))*R) *
      M^(1-α)*‖P.P (Ioi R) v‖^α := by
  intro α C R hR
  have hDiff := areaEnclosurePhysicalFourier_differentiable (ℏ := ℏ) hq
  exact areaEnclosurePropagation_of_radialLaw P v _ hDiff (le_max_left _ _) (by positivity)
    hM hR hLaw (fun z hz => areaEnclosureCompactFourier_physical_circle hD hab ha hb hC₀
      ((norm_nonneg v).trans hM) hq hProfile z hz)

/-- The original crossed spectral-projection estimate. The supplier gives
the compact profile and its actual reflected Tomita image for each unit
vector in the original high modular spectral projection, with the same
fixed offset interval, angular conjugation and uniform L² bound. -/
theorem areaEnclosureProjectionProduct_of_compactProfiles (K P : Spectrum H)
    {D a b C₀ ℏ : ℝ} (hD : 0 ≤ D) (hab : a ≤ b) (ha : -D ≤ a) (hb : b ≤ D)
    (hC₀ : 0 ≤ C₀)
    (J : E →ₗᵢ[ℝ] E) (hJ : ∀ c : ℂ, ∀ y, J (c • y) = (star c) • J y)
    (hProfile : ∀ u ≥ (1 : ℝ), ∀ v : H.E, K.P (Ioi u) v = v → ‖v‖ = 1 →
      ∃ sV : H.E, ∃ q : ℝ → E,
        MemLp q 2 (volume.restrict (Icc a b)) ∧
        Real.sqrt (∫ x in Icc a b, ‖q x‖^2) ≤ C₀*2 ∧
        ‖sV‖ ≤ Real.exp (-u/2) ∧
        P.law v = areaEnclosureRadialLaw (fun p => areaEnclosurePhysicalFourier ℏ a b q p) ∧
        P.law sV = areaEnclosureRadialLaw
          (fun p => areaEnclosurePhysicalFourier ℏ a b (fun x => J (q x)) p)) :
    let α := areaRadialPropagationExponent
    let C := max 1 (Real.sqrt (2/ℏ) * ((Real.sqrt (2*Real.pi))⁻¹ * Real.sqrt (b-a)) * C₀)
    ∀ T ≥ (1 : ℝ), ∀ u ≥ (1 : ℝ),
      ‖K.P (Ioi u) * P.P (Iic T)‖ ≤
        (296*C^(1-α)*(2 : ℝ)^(1-α)) * Real.exp (((576*D+1)*(1-α))*T-(α/2)*u) := by
  intro α C T hT u hu
  have hC : 0 ≤ C := (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  refine areaEnclosureProjectionProduct_of_unitVectors K P u T (by positivity) ?_
  intro v hv hUnit
  obtain ⟨sV, q, hq, hBound, hDecay, hLaw, hsLaw⟩ := hProfile u hu v hv hUnit
  let G := areaEnclosurePhysicalFourier ℏ a b q
  let GS := areaEnclosurePhysicalFourier ℏ a b (fun x => J (q x))
  have hGS : MemLp (fun x => J (q x)) 2 (volume.restrict (Icc a b)) :=
    J.toContinuousLinearMap.comp_memLp' hq
  refine areaEnclosureModularVector_of_radialLaw P v sV G GS
    (areaEnclosurePhysicalFourier_differentiable hq)
    ((areaEnclosurePhysicalFourier_differentiable hGS).continuous)
    (le_max_left _ _) (by positivity) hT hu hLaw hsLaw
    (areaEnclosurePhysicalFourier_reflect_norm q J hJ) ?_ hDecay
  intro z hz
  exact areaEnclosureCompactFourier_physical_circle hD hab ha hb hC₀
    (by norm_num) hq hBound z hz

end QG.Scalar.Laboratory
