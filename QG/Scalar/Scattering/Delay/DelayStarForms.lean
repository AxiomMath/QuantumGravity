import QG.Scalar.Scattering.Delay.DelayStarQuartic
import QG.Scalar.Scattering.Delay.DelayStarCartesian

/-! Identification of the cut conserving forms with the canonical masked
entry at the exact energy cap of a logarithmic piece. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.RadialDelay Canonical.LogMass

variable {c : Constants} {x : Realized c}

open private ActiveColumn pairSlotTerm pairSlotTerm_integrable_bound from QG.Scalar.Scattering.Delay.DelayStarSchur
open private pairSlotMeasure pairSlot_coords_quasi AllActiveColumns activeCutQuartic activeCutQuartic_apply
  from QG.Scalar.Scattering.Delay.DelayStarQuartic
open private leftCartesian rightCartesian shellEnergySet measurableSet_shellEnergySet
  from QG.Scalar.Scattering.LowerClock.LiftIntegrability
open private invariant_cartesian_of_massShell from QG.Scalar.Scattering.Delay.ActiveRadialPairing
open private maskedSpectator maskedSpectatorInput invariant_maskedSpectatorInput maskedSpectatorInput_memLp
  maskedSpectatorInput_energy_support from QG.Scalar.Scattering.Delay.DelayStarSections

private def rawActiveColumns (W : Windows) (n : ℕ) (v : x.H.E) : AllActiveColumns n :=
  fun a i => (maskedSpectatorInput_memLp W n v a i).toLp (fun z => maskedSpectatorInput W n v a z.1 z.2 i)

private def starActiveColumns (ϑ : Cutoff) (W : Windows) (n : ℕ) (v : x.H.E) : AllActiveColumns n :=
  fun a i => (delayMaskedSpectator_star_cartesian_memLp ϑ W n v a i).toLp
    (fun z => cartesian c (transform ϑ none (maskedSpectator W n v a z.1)) z.2 i)

private theorem rawActiveColumns_ae (W : Windows) (n : ℕ) (v : x.H.E) (a : Spins n)
    (i : Spins 2) :
    rawActiveColumns W n v a i =ᵐ[(volume : Measure (Shell n)).prod volume]
      fun z => cartesian c (maskedSpectator W n v a z.1) z.2 i := by
  refine (maskedSpectatorInput_memLp W n v a i).coeFn_toLp.trans ?_
  have hj : ∀ᵐ p : Shell 2 ∂volume, jac c p ≠ 0 :=
    (ae_shell_massShell c (n := 2) (by decide)).mono fun p hp => by
      unfold jac
      exact (Finset.prod_pos fun j _ => Real.sqrt_pos.mpr
        (div_pos (mul_pos (by positivity) (norm_pos_iff.mpr (hp.1 j))) (pow_pos c.quantum _))).ne'
  have h : ∀ᵐ p : Shell 2 ∂volume, jac c (c.hbar • p) ≠ 0 :=
    (quasiMeasurePreserving_smul (volume : Measure (Shell 2)) c.quantum.ne').ae hj
  filter_upwards [quasiMeasurePreserving_snd.ae h] with z hz
  rw [← invariant_maskedSpectatorInput W n v a z.1]
  simp only [cartesian, invariant, inv_smul_smul₀ c.quantum.ne',
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hz)]

private theorem starActiveColumns_ae (ϑ : Cutoff) (W : Windows) (n : ℕ) (v : x.H.E)
    (a : Spins n) (i : Spins 2) :
    starActiveColumns ϑ W n v a i =ᵐ[(volume : Measure (Shell n)).prod volume]
      fun z => cartesian c (transform ϑ none (maskedSpectator W n v a z.1)) z.2 i :=
  (delayMaskedSpectator_star_cartesian_memLp ϑ W n v a i).coeFn_toLp

private theorem activeCutQuartic_section_eq (p : Packets x) (K : KernelRS 2 2)
    (hK : ∀ i j, Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2 i j))
    (D : ℝ) (hW : ShellWeightedMarginals p K D) (n : ℕ)
    (U V : AllActiveColumns n) (u v : Spins n → Shell n → Sector 2)
    (hu : ∀ a i, U a i =ᵐ[(volume : Measure (Shell n)).prod volume]
      fun z => cartesian c (u a z.1) z.2 i)
    (hv : ∀ a i, V a i =ᵐ[(volume : Measure (Shell n)).prod volume]
      fun z => cartesian c (v a z.1) z.2 i)
    (hI : ∀ a, Integrable (fun z : Shell n × (Shell 2 × Shell 2) =>
      contraction K (u a z.1) (v a z.1) z.2) ((volume : Measure (Shell n)).prod (p.measure 2 2)))
    (hcut : ∀ a, ∀ᵐ z : Shell n × (Shell 2 × Shell 2)
      ∂(volume : Measure (Shell n)).prod (p.measure 2 2),
      z.2 ∉ shellEnergySet 2 2 D → contraction K (u a z.1) (v a z.1) z.2 = 0) :
    activeCutQuartic p K hK D hW n U V = (Canonical.RadialForms.coefficient 2 2 n : ℂ) *
      ∑ a, ∫ k, Canonical.RadialForms.entry p K (u a k) (v a k) := by
  let ν : Measure (Shell n) := volume
  let μ := p.measure 2 2
  let ρ := pairSlotMeasure p D n
  let S := shellEnergySet 2 2 D
  let hμ := p.coarea 2 2 (by decide) (by decide)
  let := conservation_sigmaFinite hμ
  have hS := measurableSet_shellEnergySet 2 2 D
  have hρ : ρ = (ν.prod μ).restrict (Prod.snd ⁻¹' S) := by
    change ν.prod (μ.restrict S) = _
    rw [← univ_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  obtain ⟨hL, hR⟩ := pairSlot_coords_quasi p D n
  have hc : ∀ᵐ z : Shell n × (Shell 2 × Shell 2) ∂ρ,
      massShell z.2.1 ∧ massShell z.2.2 ∧ total z.2.1 = total z.2.2 :=
    (quasiMeasurePreserving_snd (μ := ν) (ν := μ.restrict S)).ae
      (ae_mono Measure.restrict_le_self hμ.1)
  rw [activeCutQuartic_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  let F (z : Shell n × (Shell 2 × Shell 2)) := contraction K (u a z.1) (v a z.1) z.2
  have hf (i j : Spins 2) : Integrable (pairSlotTerm c K i j (U a i) (V a j)) ρ :=
    (pairSlotTerm_integrable_bound p K hK D n i j (hW i j).choose_spec.choose_spec
      (U a i) (V a j)).1
  have hsum (i : Spins 2) :
      (∑ j, ∫ z, pairSlotTerm c K i j (U a i) (V a j) z ∂ρ) =
        ∫ z, ∑ j, pairSlotTerm c K i j (U a i) (V a j) z ∂ρ :=
    (integral_finsetSum Finset.univ (fun j _ => hf i j)).symm
  change (∑ i, ∑ j, ∫ z, pairSlotTerm c K i j (U a i) (V a j) z ∂ρ) = _
  simp_rw [hsum]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
  calc
    _ = ∫ z, F z ∂ρ := by
      apply integral_congr_ae
      filter_upwards [hc, ae_all_iff.mpr fun i => hL.ae (hu a i),
        ae_all_iff.mpr fun j => hR.ae (hv a j)] with z hz hzu hzv
      unfold F contraction
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have hleft := congrFun (invariant_cartesian_of_massShell (c := c) (u a z.1) hz.1) i
      have hright := congrFun (invariant_cartesian_of_massShell (c := c) (v a z.1) hz.2.1) j
      simp only [pairSlotTerm]
      rw [hzu i, hzv j]
      simpa only [invariant, leftCartesian, rightCartesian] using
        congrArg₂ (fun l r => conj r * K z.2.1 z.2.2 i j * l) hleft hright
    _ = ∫ z, F z ∂ν.prod μ := by
      rw [hρ, ← integral_indicator (hS.preimage measurable_snd)]
      apply integral_congr_ae
      filter_upwards [hcut a] with z hz
      by_cases hs : z ∈ Prod.snd ⁻¹' S
      · exact Set.indicator_of_mem hs _
      · rw [Set.indicator_of_notMem hs]
        exact (hz hs).symm
    _ = _ := integral_prod F (hI a)

private theorem maskedSpectator_zero_outside_cut (p : Packets x) (W : Windows) (n : ℕ)
    {D : ℝ} (v : x.H.E) (hv : boundedEnergy x D v) (a : Spins n) :
    let μ := (volume : Measure (Shell n)).prod (p.measure 2 2)
    (∀ᵐ z : Shell n × (Shell 2 × Shell 2) ∂μ, z.2 ∉ shellEnergySet 2 2 D →
      maskedSpectator W n v a z.1 z.2.1 = 0) ∧
    (∀ᵐ z : Shell n × (Shell 2 × Shell 2) ∂μ, z.2 ∉ shellEnergySet 2 2 D →
      maskedSpectator W n v a z.1 z.2.2 = 0) := by
  let ν : Measure (Shell n) := volume
  let μ := p.measure 2 2
  have hμ := p.coarea 2 2 (by decide) (by decide)
  let := conservation_sigmaFinite hμ
  obtain ⟨hL, hR⟩ := ae_shell_projections hμ (local_marginals hμ)
  have hc := (quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae hμ.1
  have he := maskedSpectatorInput_energy_support W n v a hv
  constructor
  · filter_upwards [hc, (QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id ν) hL).ae he]
      with z hz hE hD
    have h : D < (total z.2.1).1 := lt_of_not_ge (fun h => hD ⟨h, hz.2.2 ▸ h⟩)
    rw [← invariant_maskedSpectatorInput W n v a z.1]
    have hzero : maskedSpectatorInput W n v a z.1 (c.hbar⁻¹ • z.2.1) = 0 := hE h
    funext i
    simp [invariant, hzero]
  · filter_upwards [hc, (QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id ν) hR).ae he]
      with z hz hE hD
    have h : D < (total z.2.2).1 := lt_of_not_ge (fun h => hD ⟨hz.2.2.symm ▸ h, h⟩)
    rw [← invariant_maskedSpectatorInput W n v a z.1]
    have hzero : maskedSpectatorInput W n v a z.1 (c.hbar⁻¹ • z.2.2) = 0 := hE h
    funext i
    simp [invariant, hzero]

private theorem originalPairWeightedMarginals (p : Packets x) (A : CollisionData) (D : ℝ) :
    ShellWeightedMarginals p (pairKernel A c false) D :=
  pairWeightedMarginals_of_fibreSchur p _ (measurable_pairKernel A c false)
    (pairFibreSchurBound_of_energy_normalized (pairFibreSchurBound_energyNormalized A c false D))

private def originalActiveCutQuartic (p : Packets x) (A : CollisionData) (D : ℝ) (n : ℕ) :
    AllActiveColumns n →L[ℂ] AllActiveColumns n →L⋆[ℂ] ℂ :=
  activeCutQuartic p (pairKernel A c false) (measurable_pairKernel A c false)
    D (originalPairWeightedMarginals p A D) n

private theorem originalActiveCutQuartic_left (p : Packets x) (A : CollisionData)
    (ϑ : Cutoff) (W : Windows) (n : ℕ) {D : ℝ} (u v : x.H.E)
    (hu : boundedEnergy x D u) (hv : boundedEnergy x D v) :
    originalActiveCutQuartic p A D n (rawActiveColumns W n u) (starActiveColumns ϑ W n v) =
      (Canonical.RadialForms.coefficient 2 2 n : ℂ) *
        ∑ a : Spins n, ∫ k, Canonical.RadialForms.entry p (pairKernel A c false)
          (maskedSpectator W n u a k) (transform ϑ none (maskedSpectator W n v a k)) := by
  apply activeCutQuartic_section_eq p _ _ D _ n _ _ _ _
    (rawActiveColumns_ae W n u) (starActiveColumns_ae ϑ W n v)
  · exact fun a => (delayMaskedStar_contractions_integrable p A ϑ W n u v hu hv a).1
  · intro a
    filter_upwards [(maskedSpectator_zero_outside_cut p W n u hu a).1] with z hz hD
    simp [contraction, hz hD]

private theorem originalActiveCutQuartic_right (p : Packets x) (A : CollisionData)
    (ϑ : Cutoff) (W : Windows) (n : ℕ) {D : ℝ} (u v : x.H.E)
    (hu : boundedEnergy x D u) (hv : boundedEnergy x D v) :
    originalActiveCutQuartic p A D n (starActiveColumns ϑ W n u) (rawActiveColumns W n v) =
      (Canonical.RadialForms.coefficient 2 2 n : ℂ) *
        ∑ a : Spins n, ∫ k, Canonical.RadialForms.entry p (pairKernel A c false)
          (transform ϑ none (maskedSpectator W n u a k)) (maskedSpectator W n v a k) := by
  apply activeCutQuartic_section_eq p _ _ D _ n _ _ _ _
    (starActiveColumns_ae ϑ W n u) (rawActiveColumns_ae W n v)
  · exact fun a => (delayMaskedStar_contractions_integrable p A ϑ W n u v hu hv a).2
  · intro a
    filter_upwards [(maskedSpectator_zero_outside_cut p W n v hv a).2] with z hz hD
    simp [contraction, hz hD]

private theorem originalActiveCutQuartic_raw (p : Packets x) (A : CollisionData)
    (W : Windows) (n : ℕ) {D : ℝ} (u v : x.H.E) (hu : boundedEnergy x D u) :
    originalActiveCutQuartic p A D n (rawActiveColumns W n u) (rawActiveColumns W n v) =
      (Canonical.RadialForms.coefficient 2 2 n : ℂ) *
        ∑ a : Spins n, ∫ k, Canonical.RadialForms.entry p (pairKernel A c false)
          (maskedSpectator W n u a k) (maskedSpectator W n v a k) := by
  have hμ := p.coarea 2 2 (by decide) (by decide)
  let := conservation_sigmaFinite hμ
  have hc := (quasiMeasurePreserving_snd (μ := (volume : Measure (Shell n)))
    (ν := p.measure 2 2)).ae hμ.1
  apply activeCutQuartic_section_eq p _ _ D _ n _ _ _ _
    (rawActiveColumns_ae W n u) (rawActiveColumns_ae W n v)
  · intro a
    let U := maskedSpectatorInput W n u a
    let V := maskedSpectatorInput W n v a
    let hW := originalPairWeightedMarginals p A D
    obtain ⟨hL, _⟩ := ae_shell_projections hμ (local_marginals hμ)
    have h := integrable_cartesian_contraction_of_weightedMarginals p (by decide : 2 ≤ 2)
      (by decide : 2 ≤ 2) (pairKernel A c false) (measurable_pairKernel A c false) hW U V
      (maskedSpectatorInput_memLp W n u a) (maskedSpectatorInput_memLp W n v a) (by
        filter_upwards [hc, (QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id
          (volume : Measure (Shell n))) hL).ae (maskedSpectatorInput_energy_support W n u a hu)]
          with z hz hE hD
        exact Or.inl (hE (hD.elim id (fun h => show D < (total z.2.1).1 by rwa [hz.2.2]))))
    simpa only [U, V, invariant_maskedSpectatorInput] using h
  · intro a
    filter_upwards [(maskedSpectator_zero_outside_cut p W n u hu a).1] with z hz hD
    simp [contraction, hz hD]

end QG.Scalar.Scattering
