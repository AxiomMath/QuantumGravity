import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairSpin

/-! The literal partition phase split between the two changing Cartesian legs. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellFrame Canonical.LogMass
open private signedPhaseFactor_splitPair from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairLabel
open private splitPairRowEnergy from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairRow

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
variable {m n s : ℕ} {R C : ℝ} {E : S → ℝ}

local notation "σ" => τ.prod (trialSpatialMeasure c)
local notation "vol" j => (volume : Measure (Shell j))

omit [SFinite τ] in
private theorem trialSpatialMeasure_singleton (x : Space3) : trialSpatialMeasure c {x} = 0 := by
  simp [trialSpatialMeasure]

/-- On the original measured incoming chart the opposite-sign exceptional
total is a single momentum for each frozen configuration. -/
theorem trialPairTotal_add_ae_ne_zero {A : S × Shell n → Space3} (hA : Measurable A) :
    ∀ᵐ p ∂σ, ∀ᵐ x ∂(vol n), trialPairTotal c p.2 x + A (p.1,x) ≠ 0 := by
  let g (z : (S × Shell n) × Space3) := trialPairTotal c z.2 z.1.2 + A z.1
  have hg : Measurable g := ((trialPairTotal_measurable c n).comp
    (measurable_snd.prodMk measurable_fst.snd)).add (hA.comp measurable_fst)
  have hm : MeasurableSet {z | g z ≠ 0} := (measurableSet_eq_fun hg measurable_const).compl
  have h : ∀ᵐ z ∂((τ.prod (vol n)).prod (trialSpatialMeasure c)), g z ≠ 0 := by
    refine (ae_prod_iff_ae_ae hm).mpr (Eventually.of_forall fun q => ?_)
    have hne : ∀ᵐ P ∂trialSpatialMeasure c, P ≠ c.hbar • ((∑ i, q.2 i) - A q) := by
      rw [ae_iff]
      simp only [not_not]
      exact trialSpatialMeasure_singleton c _
    filter_upwards [hne] with P hP
    intro hzero
    apply hP
    change c.hbar⁻¹ • P - (∑ i, q.2 i) + A q = 0 at hzero
    rw [sub_add_eq_add_sub, sub_eq_zero] at hzero
    rw [← (eq_sub_iff_add_eq.mpr hzero), smul_inv_smul₀ c.quantum.ne']
  let e : (S × Space3) × Shell n ≃ᵐ (S × Shell n) × Space3 :=
    MeasurableEquiv.prodAssoc.trans
      (((MeasurableEquiv.refl S).prodCongr MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc.symm)
  have he : MeasurePreserving e (Measure.prod σ (vol n)) ((τ.prod (vol n)).prod (trialSpatialMeasure c)) :=
    ((measurePreserving_prodAssoc τ (vol n) (trialSpatialMeasure c)).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id τ).prod (measurePreserving_swap
        (μ := trialSpatialMeasure c) (ν := vol n))).comp
        (measurePreserving_prodAssoc τ (trialSpatialMeasure c) (vol n)))
  exact ae_ae_of_ae_prod (he.quasiMeasurePreserving.ae h)

section Phase

variable {v : S × Shell n → Shell s} (hv : Measurable v) (p : SignedPhasePartition s)
variable (g₁ g₂ : Finset (Fin s)) (ε η : Bool)

private def freezeGroupOffset (g : Finset (Fin s)) (z : (S × Space3) × Shell n) : Space3 :=
  ∑ l ∈ g, v (z.1.1,z.2) l

include hv in
omit [SFinite τ] in
private theorem freezeGroupOffset_measurable (g : Finset (Fin s)) : Measurable (freezeGroupOffset (v := v) g) :=
  Finset.measurable_sum _ fun l _ =>
    (measurable_pi_apply l).comp (hv.comp (measurable_fst.fst.prodMk measurable_snd))

private def splitSecondOffset (z : (S × Space3) × Shell n) : Space3 :=
  trialPairTotal c z.1.2 z.2 + freezeGroupOffset (v := v) g₂ z

include hv in
omit [SFinite τ] in
private theorem splitSecondOffset_measurable : Measurable (splitSecondOffset c (v := v) g₂) :=
  ((trialPairTotal_measurable c n).comp (measurable_fst.snd.prodMk measurable_snd)).add
    (freezeGroupOffset_measurable hv g₂)

private def frozenPhaseEnergy (z : (S × Space3) × Shell n) : ℝ :=
  signedPhaseEnergy c p (v (z.1.1,z.2)) / c.hbar

include hv in
omit [SFinite τ] in
private theorem frozenPhaseEnergy_measurable : Measurable (frozenPhaseEnergy c (v := v) p) :=
  (((signedPhaseEnergy_continuous c p).measurable.comp hv).comp
    (measurable_fst.fst.prodMk measurable_snd)).div_const _

include hv in
private theorem splitSecondOffset_add_ae_ne_zero : ∀ᵐ u ∂σ, ∀ᵐ x ∂(vol n),
    ε ≠ η → splitSecondOffset c (v := v) g₂ (u,x) + freezeGroupOffset (v := v) g₁ (u,x) ≠ 0 := by
  have hA : Measurable (fun z : S × Shell n => (∑ l ∈ g₂, v z l) + ∑ l ∈ g₁, v z l) :=
    (Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).comp hv).add
      (Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).comp hv)
  filter_upwards [trialPairTotal_add_ae_ne_zero c τ hA] with u hu
  filter_upwards [hu] with x hx _
  simpa only [splitSecondOffset, freezeGroupOffset, add_assoc] using hx

/-- The phase is the signed partition of the unchanged labels and the
two moving legs, with one leg attached to each distinguished group. -/
def signedSplitPairActiveSpinPhase (t : ℝ) : TrialActiveSpinL2 τ (n+2) →L[ℂ] TrialActiveSpinL2 τ (n+2) :=
  splitPairActiveSpinPhase c τ ε η (freezeGroupOffset_measurable hv g₁)
    (splitSecondOffset_measurable c hv g₂) (frozenPhaseEnergy_measurable c hv p) t

omit [SFinite τ] in
theorem signedSplitPairActiveSpinPhase_norm (t : ℝ) (u : TrialActiveSpinL2 τ (n+2)) :
    ‖signedSplitPairActiveSpinPhase c τ hv p g₁ g₂ ε η t u‖ = ‖u‖ :=
  splitPairActiveSpinPhase_norm c τ ε η _ _ _ t u

omit [SFinite τ] in
theorem signedSplitPairActiveSpinPhase_norm_le (t : ℝ) :
    ‖signedSplitPairActiveSpinPhase c τ hv p g₁ g₂ ε η t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [signedSplitPairActiveSpinPhase_norm, one_mul]

theorem signedSplitPairActiveSpinPhase_ae (t : ℝ) (u : TrialActiveSpinL2 τ (n+2)) (d : Spins (n+2)) :
    (fun z : (S × Space3) × (Shell n × Space3) =>
      signedSplitPairActiveSpinPhase c τ hv p g₁ g₂ ε η t u (z.1.1, atSpatial c z.1.2 (Fin.snoc z.2.1 z.2.2)) d)
      =ᵐ[Measure.prod σ (Measure.prod (vol n) (volume : Measure Space3))]
      fun z => signedPhaseFactor c (signedPhaseAttachSplitPair p g₁ g₂ ε η) t
        (Fin.append (v (z.1.1,z.2.1)) ![z.2.2, trialPairTotal c z.1.2 z.2.1 - z.2.2]) *
          u (z.1.1, atSpatial c z.1.2 (Fin.snoc z.2.1 z.2.2)) d := by
  refine (splitPairActiveSpinPhase_ae c τ ε η (freezeGroupOffset_measurable hv g₁)
    (splitSecondOffset_measurable c hv g₂) (frozenPhaseEnergy_measurable c hv p) t u d).trans ?_
  refine Eventually.of_forall fun z => ?_
  exact congrArg (fun a : ℂ => a * u (z.1.1, atSpatial c z.1.2 (Fin.snoc z.2.1 z.2.2)) d)
    (signedPhaseFactor_splitPair c p g₁ g₂ ε η t (v (z.1.1,z.2.1)) (trialPairTotal c z.1.2 z.2.1) z.2.2).symm

variable {K : Spins (m+1) → Spins (n+2) → Shell (m+1) × Shell (n+2) → ℂ}
variable (hE : Measurable E) (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

/-- Strong zero limit for the split of the literal signed partition on
the measured Cartesian row, with the nondegeneracy proved in its measure. -/
theorem spatialTrialActiveSpinRow_signedSplitPair_tendsto (ϑ : Cutoff)
    (u : TrialActiveSpinL2 τ (n+2)) :
    Tendsto (fun t => spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0
      (signedSplitPairActiveSpinPhase c τ hv p g₁ g₂ ε η t u)) (cocompact ℝ) (𝓝 0) :=
  spatialTrialActiveSpinRow_splitPair_tendsto c τ hE hR hmK hC hK ε η
    (freezeGroupOffset_measurable hv g₁) (splitSecondOffset_measurable c hv g₂)
    (frozenPhaseEnergy_measurable c hv p) ϑ (splitSecondOffset_add_ae_ne_zero c τ hv g₁ g₂ ε η) u

end Phase

/-- The reverse Wick row has the same split decay on its literal entering
partition. Reversing the coefficient preserves its bound and supports. -/
theorem spatialTrialActiveSpinRow_adjoint_signedSplitPair_tendsto
    {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
    (hE : Measurable E) (hR : 0 ≤ R)
    (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
    (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    {v : S × Shell m → Shell s} (hv : Measurable v) (p : SignedPhasePartition s)
    (g₁ g₂ : Finset (Fin s)) (ε η : Bool) (ϑ : Cutoff) (u : TrialActiveSpinL2 τ (m+2)) :
    Tendsto (fun t => (spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0).adjoint
      (signedSplitPairActiveSpinPhase c τ hv p g₁ g₂ ε η t u)) (cocompact ℝ) (𝓝 0) := by
  have hmJ (d e) : Measurable (trialReverseSpinKernel K d e) :=
    Complex.continuous_conj.measurable.comp ((hmK e d).comp measurable_swap)
  have hCJ (d e z) : ‖trialReverseSpinKernel K d e z‖ ≤ C := by
    simpa only [trialReverseSpinKernel, trialReverseKernel, Complex.norm_conj] using hC e d (z.2,z.1)
  have hJ (d e) {z} (hz : trialReverseSpinKernel K d e z ≠ 0) :
      (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R) := by
    have h : K e d (z.2,z.1) ≠ 0 := fun h => hz (by simp [trialReverseSpinKernel, trialReverseKernel, h])
    exact (hK e d h).symm
  rw [spatialTrialActiveSpinRow_adjoint c τ hE hR hmK hC hK hmJ hCJ hJ]
  exact spatialTrialActiveSpinRow_signedSplitPair_tendsto c τ hv p g₁ g₂ ε η hE hR hmJ hCJ hJ ϑ u

end QG.Scalar.Scattering
