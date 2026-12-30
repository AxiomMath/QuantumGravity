import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierMetricProjection

/-! Local uniqueness preserves both reality and metric symmetry in the
original compressed Galerkin dynamics. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 1000000

private def cylinderStateRealityProjection : CylinderReducedState →L[ℝ] CylinderReducedState :=
  ContinuousLinearMap.pi fun k => cylinderRealityProjection.comp (ContinuousLinearMap.proj k)

/-- Average the Fourier conjugate reflection and the metric transpose. -/
def cylinderRealMetricProjection : CylinderReducedState →L[ℝ] CylinderReducedState :=
  cylinderStateRealityProjection.comp cylinderMetricProjection

private theorem cylinderStateRealityProjection_fixed (u : CylinderReducedState) (hu : u.FourierReal) :
    cylinderStateRealityProjection u = u := by
  funext k
  exact (cylinderRealityProjection_eq_iff _).mpr ((cylinderRealityReflection_eq_iff _).mp (hu k))

private theorem cylinderRealMetricProjection_fourierReal (u : CylinderReducedState) :
    (cylinderRealMetricProjection u).FourierReal := fun k => cylinderRealityProjection_reality (cylinderMetricProjection u k)

private theorem cylinderRealMetricProjection_metricSymmetric (u : CylinderReducedState) :
    (cylinderRealMetricProjection u).MetricSymmetric := by
  have h := cylinderMetricProjection_metricSymmetric u
  exact ⟨fun i j => congrArg cylinderRealityProjection (h.1 i j),
    fun b i j => congrArg cylinderRealityProjection (h.2 b i j)⟩

/-- The joint fixed-point criterion imposes exactly Fourier reality and
metric symmetry. -/
theorem cylinderRealMetricProjection_eq_iff (u : CylinderReducedState) :
    cylinderRealMetricProjection u = u ↔ u.FourierReal ∧ u.MetricSymmetric := by
  constructor
  · intro h
    exact ⟨h ▸ cylinderRealMetricProjection_fourierReal u, h ▸ cylinderRealMetricProjection_metricSymmetric u⟩
  · rintro ⟨hReal,hSymm⟩
    change cylinderStateRealityProjection (cylinderMetricProjection u) = u
    rw [(cylinderMetricProjection_eq_iff _).mpr hSymm, cylinderStateRealityProjection_fixed u hReal]

/-- The harmonic Taylor fit already places every phase-space readout
inside the corresponding real Taylor radius. -/
theorem reducedTaylor_readout_mem_eball_of_fits {c : Constants} (P : ReducedTaylorData c)
    (s : ℕ) (a : ReducedComponent → HarmonicLp 1) (ha : P.Fits s a)
    (Q θ : ℝ) (x : Space3) (i : ReducedCoefficient) :
    (fun j => (evalMode Q (sourceDensity s (a j)) θ x).re) ∈
      eball (0 : ReducedComponent → ℝ) (P.radius i) := by
  let N := ‖(auxFourierNormalization : ℂ)‖ₑ
  have hFinite : N * ‖a‖ₑ ≠ (⊤ : ℝ≥0∞) := ENNReal.mul_ne_top enorm_ne_top enorm_ne_top
  have hNorm : ‖(fun j => (evalMode Q (sourceDensity s (a j)) θ x).re)‖ₑ ≤ N * ‖a‖ₑ := by
    rw [← ENNReal.ofReal_toReal hFinite, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    apply (pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).mpr
    intro j
    have h := evalMode_enorm_le (s := s) Q θ x
      (fun l => (sourceDensity_measurable s (a j) l).aestronglyMeasurable)
    rw [modeSourceNorm_sourceDensity] at h
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono hFinite (h.trans (mul_le_mul_right
      (enorm_le_iff_norm_le.mpr (norm_le_pi_norm a j)) _))
  have hOne : (1 : ℝ≥0∞) ≤ (Fintype.card ReducedComponent : ℝ≥0∞) := by norm_num
  have hTwo : 1 ≤ ENNReal.ofReal ((2 : ℝ)^s) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num))
  have hPrice : N * ‖a‖ₑ ≤ normalizedProductConstant s * ((Fintype.card ReducedComponent : ℝ≥0∞) * ‖a‖ₑ) := by
    unfold normalizedProductConstant
    refine mul_le_mul' ?_ ?_
    · simpa only [N, mul_one] using mul_le_mul_right hTwo N
    · simpa only [one_mul] using mul_le_mul_left hOne ‖a‖ₑ
  rw [mem_eball, edist_zero_right]
  exact ((hNorm.trans hPrice).trans_lt (ha i)).trans (P.inner_lt i)

/-- Every actual Galerkin trajectory that starts real and symmetric
remains so in a neighborhood of its entrance. The chart condition is
required on a neighborhood of the entrance state, and all its
quantifiers are those of the fitted Taylor readout. -/
theorem eventually_cylinderCompressed_real_symmetric {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
    (u : ℝ → CylinderReducedState) (hu₀ : (u 0).FourierReal ∧ (u 0).MetricSymmetric)
    (haR : ∀ j, ModeConjugateSymmetric (sourceDensity s (a j)))
    (haS : ∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i)))
    (hChart : ∀ᶠ w in 𝓝 (u 0), P.Fits s (configurationSources s n a w) ∧
      M.Fits s (configurationSources s n a w) ∧
      ‖cylinderMassSource M s (configurationSources s n a w)‖ < 1)
    (hu : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt u
      (fun k => cylinderCut n (cylinderCompressedField P M s n Q a (u t) k)) t) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (u t).FourierReal ∧ (u t).MetricSymmetric := by
  let R := cylinderRealMetricProjection
  let cut : CylinderReducedState →L[ℝ] CylinderReducedState :=
    ContinuousLinearMap.pi fun k => ((cylinderCut n).restrictScalars ℝ).comp (ContinuousLinearMap.proj k)
  let F := cut ∘ cylinderCompressedField P M s n Q a
  have hR (x : CylinderReducedState) : R (R x) = R x := (cylinderRealMetricProjection_eq_iff _).mpr
    ⟨cylinderRealMetricProjection_fourierReal x, cylinderRealMetricProjection_metricSymmetric x⟩
  have hAt := hChart.self_of_nhds
  have hF : ContDiffAt ℝ 1 F (u 0) := cut.contDiff.contDiffAt.comp (u 0)
    (contDiffAt_cylinderCompressedField P M s n Q a hAt.1 hAt.2.1 hAt.2.2)
  have hTang : ∀ᶠ x in 𝓝 (u 0), R x = x → R (F x) = F x := by
    filter_upwards [hChart] with x hx hr
    obtain ⟨hReality,hSymm⟩ := (cylinderRealMetricProjection_eq_iff x).mp hr
    obtain ⟨hvR,hvS⟩ := cylinderCompressedField_real_and_metricSymmetric P M s n Q a x hReality
      haR hx.1 hx.2.1 hx.2.2 (reducedTaylor_readout_mem_eball_of_fits P s _ hx.1 Q)
    have hSym := hvS haS hSymm
    refine (cylinderRealMetricProjection_eq_iff _).mpr ⟨?_, ?_⟩
    · intro k
      exact (cylinderRealityReflection_cut n _).trans (congrArg (cylinderCut n) (hvR k))
    · exact ⟨fun i j => congrArg (cylinderCut n) (hSym.1 i j),
        fun b i j => congrArg (cylinderCut n) (hSym.2 b i j)⟩
  filter_upwards [eventuallyEq_projected_of_hasDerivAt R hR F u
    ((cylinderRealMetricProjection_eq_iff _).mpr hu₀) hF hTang hu] with t ht
  exact (cylinderRealMetricProjection_eq_iff _).mp ht

end QG.Scalar.Geometry.AuxiliaryPrice
