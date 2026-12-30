import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhaseCompletion
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.BoundedBlockSpectrum

/-! Continuous calculus and spectral cuts on an asymptotically isometric realization. -/

noncomputable section
open Filter Set MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral
open scoped BoundedContinuousFunction CStarAlgebra Topology

namespace QG.Scalar.Scattering
open QG.Scalar.Binding.BoundedBlockSpectrum

variable {ι : Type*} {l : Filter ι} {G H : Hilbert}
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace PhaseRealization

variable {J : PhaseRealization l G H} {A A' : Op H} {B B' : Op G}

private theorem inducedIntertwines_add (h : J.Intertwines J A B)
    (h' : J.Intertwines J A' B') : J.Intertwines J (A + A') (B + B') := by
  intro v
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  have h₁ := tendsto_zero_iff_norm_tendsto_zero.mpr (h v)
  have h₂ := tendsto_zero_iff_norm_tendsto_zero.mpr (h' v)
  rw [← zero_add (0 : H.E)]
  refine (h₁.add h₂).congr fun t => ?_
  simp only [add_apply, map_add]
  abel

private theorem inducedIntertwines_mul (h : J.Intertwines J A B)
    (h' : J.Intertwines J A' B') : J.Intertwines J (A * A') (B * B') := by
  intro v
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  have h₁ := tendsto_zero_iff_norm_tendsto_zero.mpr (h (B' v))
  have h₂ := (A.continuous.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.mpr (h' v))
  rw [map_zero] at h₂
  rw [← zero_add (0 : H.E)]
  refine (h₂.add h₁).congr fun t => ?_
  simp only [Function.comp_apply, map_sub, mul_apply_eq_comp]
  abel

private theorem inducedIntertwines_closed (J : PhaseRealization l G H) :
    IsClosed {P : Op H × Op G | J.Intertwines J P.1 P.2} := by
  apply isClosed_iff_frequently.mpr
  intro P hP v
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := ‖v‖ + 1
  let δ := ε / (4 * C)
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hleft : ∀ᶠ Q : Op H × Op G in 𝓝 P, ‖P.1 - Q.1‖ < δ := by
    have h := ((continuous_const.sub continuous_fst).norm.tendsto P).eventually_lt_const
      (show ‖P.1 - P.1‖ < δ by simpa only [sub_self, norm_zero] using hδ)
    exact h
  have hright : ∀ᶠ Q : Op H × Op G in 𝓝 P, ‖Q.2 - P.2‖ < δ := by
    have h := ((continuous_snd.sub continuous_const).norm.tendsto P).eventually_lt_const
      (show ‖P.2 - P.2‖ < δ by simpa only [sub_self, norm_zero] using hδ)
    exact h
  obtain ⟨Q, hQ, hleftQ, hrightQ⟩ := (hP.and_eventually (hleft.and hright)).exists
  have hSmall : ‖(Q.2 - P.2) v‖ < δ * C := by
    calc
      _ ≤ ‖Q.2 - P.2‖ * ‖v‖ := (Q.2 - P.2).le_opNorm v
      _ ≤ ‖Q.2 - P.2‖ * C := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < δ * C := mul_lt_mul_of_pos_right hrightQ hC
  have hCv : ‖v‖ < C := lt_add_one _
  filter_upwards [(J.norm_tendsto v).eventually_lt_const hCv,
    (hQ v).eventually_lt_const (mul_pos hδ hC),
    (J.norm_tendsto ((Q.2 - P.2) v)).eventually_lt_const hSmall] with t hJ hErr hR
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hL : ‖(P.1 - Q.1) (J.family t v)‖ ≤ δ * C :=
    ((P.1 - Q.1).le_opNorm _).trans (mul_le_mul hleftQ.le hJ.le (norm_nonneg _) hδ.le)
  rw [sub_apply] at hL
  rw [sub_apply, map_sub] at hR
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (P.1 (J.family t v)) (Q.1 (J.family t v))
    (J.family t (P.2 v))
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (Q.1 (J.family t v)) (J.family t (Q.2 v))
    (J.family t (P.2 v))
  have hδC : δ * C = ε / 4 := by dsimp [δ]; field_simp
  linarith

private def inducedCompactCalculus {L : Hilbert} (T : Op L) (hT : IsSelfAdjoint T)
    {K : Set ℂ} (hK : spectrum ℂ T ⊆ K) : C(K, ℂ) →⋆ₐ[ℂ] Op L :=
  (cfcHom hT.isStarNormal).comp
    (ContinuousMap.compStarAlgHom' ℂ ℂ ⟨inclusion hK, continuous_inclusion hK⟩)

private theorem inducedCompactCalculus_continuous {L : Hilbert} (T : Op L) (hT : IsSelfAdjoint T)
    {K : Set ℂ} (hK : spectrum ℂ T ⊆ K) : Continuous (inducedCompactCalculus T hT hK) :=
  (cfcHom_continuous hT.isStarNormal).comp (ContinuousMap.continuous_precomp _)

private theorem inducedCompactCalculus_coordinate {L : Hilbert} (T : Op L) (hT : IsSelfAdjoint T)
    {K : Set ℂ} (hK : spectrum ℂ T ⊆ K) :
    inducedCompactCalculus T hT hK ((ContinuousMap.id ℂ).restrict K) = T :=
  cfcHom_id hT.isStarNormal

private theorem inducedCompactCalculus_bounded {L : Hilbert} (T : Op L) (hT : IsSelfAdjoint T)
    {K : Set ℂ} (hK : spectrum ℂ T ⊆ K) (f : ℝ →ᵇ ℂ) :
    (boundedSpectrum T hT).bounded f = inducedCompactCalculus T hT hK
      ⟨fun z => f z.val.re, f.continuous.comp (Complex.continuous_re.comp continuous_subtype_val)⟩ := by
  have hf : IsBoundedBorel (f : ℝ → ℂ) :=
    ⟨f.continuous.measurable, ‖f‖, BoundedContinuousFunction.norm_coe_le_norm f⟩
  rw [boundedSpectrum, marginalBounded _ measurable_subtype_coe hf]
  let g : C(spectrum ℝ T, ℂ) := ⟨f ∘ Subtype.val, f.continuous.comp continuous_subtype_val⟩
  change (continuousSpectrum (continuousCalculus T hT)).bounded g = _
  rw [continuousSpectrum_bounded]
  rfl

/-- Intertwining of bounded self-adjoint operators extends to the continuous
functional calculus by uniform approximation on the union of the spectra. -/
theorem Intertwines.boundedSpectrum_continuous (h : J.Intertwines J A B)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (f : ℝ →ᵇ ℂ) :
    J.Intertwines J ((boundedSpectrum A hA).bounded f) ((boundedSpectrum B hB).bounded f) := by
  let K := spectrum ℂ A ∪ spectrum ℂ B
  let : CompactSpace K := isCompact_iff_compactSpace.mp ((spectrum.isCompact A).union (spectrum.isCompact B))
  let CA := inducedCompactCalculus A hA (K := K) subset_union_left
  let CB := inducedCompactCalculus B hB (K := K) subset_union_right
  have hCA : Continuous CA := inducedCompactCalculus_continuous A hA _
  have hCB : Continuous CB := inducedCompactCalculus_continuous B hB _
  have hIdA : CA ((ContinuousMap.id ℂ).restrict K) = A := inducedCompactCalculus_coordinate A hA _
  have hIdB : CB ((ContinuousMap.id ℂ).restrict K) = B := inducedCompactCalculus_coordinate B hB _
  suffices hAll : ∀ g : C(K, ℂ), J.Intertwines J (CA g) (CB g) by
    rw [inducedCompactCalculus_bounded A hA (K := K) subset_union_left,
      inducedCompactCalculus_bounded B hB (K := K) subset_union_right]
    exact hAll _
  intro g
  induction g using ContinuousMap.induction_on_of_compact with
  | const r =>
    change J.Intertwines J (CA (algebraMap ℂ _ r)) (CB (algebraMap ℂ _ r))
    rw [AlgHomClass.commutes, AlgHomClass.commutes]
    intro v
    have he (t : ι) : (algebraMap ℂ (Op H) r) (J.family t v) -
        J.family t ((algebraMap ℂ (Op G) r) v) = 0 := by
      change r • J.family t v - J.family t (r • v) = 0
      rw [map_smul, sub_self]
    simpa only [he, norm_zero] using tendsto_const_nhds (x := (0 : ℝ))
  | id => rwa [hIdA, hIdB]
  | star_id => rwa [map_star, map_star, hIdA, hIdB, hA.star_eq, hB.star_eq]
  | add g₁ g₂ h₁ h₂ =>
    rw [map_add, map_add]
    exact inducedIntertwines_add h₁ h₂
  | mul g₁ g₂ h₁ h₂ =>
    rw [map_mul, map_mul]
    exact inducedIntertwines_mul h₁ h₂
  | frequently g hg =>
    let S := {P : Op H × Op G | J.Intertwines J P.1 P.2}
    let pair : C(K, ℂ) → Op H × Op G := fun z => (CA z, CB z)
    have hS : IsClosed S := inducedIntertwines_closed J
    have hp : Continuous pair := hCA.prodMk hCB
    have hpre : IsClosed (pair ⁻¹' S) := hS.preimage hp
    have hh : ∃ᶠ z in 𝓝 g, z ∈ pair ⁻¹' S := hg
    change g ∈ pair ⁻¹' S
    exact isClosed_iff_frequently.mp hpre g hh

/-- A strict spectral cut intertwines at a boundary with zero induced point projection. -/
theorem Intertwines.boundedSpectrum_Iio (h : J.Intertwines J A B)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (b : ℝ)
    (hb : (boundedSpectrum B hB).P {b} = 0) :
    J.Intertwines J ((boundedSpectrum A hA).P (Iio b)) ((boundedSpectrum B hB).P (Iio b)) :=
  trialIio_asymptoticCovariance _ _ J.family J.inner_tendsto (h.boundedSpectrum_continuous hA hB) b hb

/-- A half-open spectral cut intertwines when both induced boundary point projections vanish. -/
theorem Intertwines.boundedSpectrum_Ico (h : J.Intertwines J A B)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (a b : ℝ)
    (ha : (boundedSpectrum B hB).P {a} = 0) (hb : (boundedSpectrum B hB).P {b} = 0) :
    J.Intertwines J ((boundedSpectrum A hA).P (Ico a b)) ((boundedSpectrum B hB).P (Ico a b)) := by
  by_cases hab : a < b
  · exact trialIco_asymptoticCovariance _ _ J.family J.inner_tendsto
      (h.boundedSpectrum_continuous hA hB) hab ha hb
  · rw [Ico_eq_empty hab]
    have hEmpty {L : Hilbert} (S : Spectrum L) : S.P ∅ = 0 := by
      ext v : 1
      exact (lawZero S MeasurableSet.empty v).mp measure_empty
    rw [hEmpty, hEmpty]
    intro v
    simpa only [zero_apply, map_zero, sub_self, norm_zero] using
      tendsto_const_nhds (x := (0 : ℝ))

end PhaseRealization
end QG.Scalar.Scattering
