import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocal
import QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
import QG.Scalar.Fields.Occupation.LocalizerSum

/-! Transfer of bounded operator norms through the physical active Fock factor. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Witness QG.Scalar.Records
open private outsideHilbert maskedCoherent maskedCoherent_val maskedCoherent_total
  frequencySplit_exists bandJoin bandJoin_total from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private indicator_amp from QG.Scalar.Fields.Returns.Sharp.SharpReturnOutsideLaw
open private local_pair_zero from QG.Scalar.Fields.Returns.Sharp.SharpReturnLocalKick
open private sharpOffBand_projection_expVec from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection
open private bandIndicator bandIndicator_measurable sharpBandCount_eq_zero
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandCount
open private reached_localKick_exterior_phase
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberExterior

variable {H : Hilbert}

theorem impulse_active_projection (S : Sectors H) {V : Set Space3} (hV : MeasurableSet V) :
    (sharpOffBand S Vᶜ).starProjection =
      ((sharpBandCount Vᶜ hV.compl).spectral S).P ({0} : Set ℝ) := by
  apply onTotal S.total
  rintro ⟨f,hf⟩
  change (sharpOffBand S Vᶜ).starProjection (S.expVec f) = _
  rw [sharpOffBand_projection_expVec S hV.compl hf, compl_compl]
  apply S.ext
  intro n
  filter_upwards [S.exponential (indicator_amp hV hf) n, S.exponential hf n,
    (sharpBandCount Vᶜ hV.compl).spectral_event S ({0} : Set ℝ)
      (measurableSet_singleton _) n (S.expVec f)] with k h₁ h₂ h₃
  rw [h₁, h₃, h₂]
  have he : (sharpBandCount Vᶜ hV.compl).value n k ∈ ({0} : Set ℝ) ↔ ∀ j, k j ∈ V := by
    rw [Set.mem_singleton_iff, sharpBandCount_eq_zero]
    simp only [mem_compl_iff, not_not]
  funext σ
  by_cases hk : ∀ j, k j ∈ V
  · rw [ite_eq_left (he.mpr hk)]
    simp only [exponentialSector, indicator_of_mem (hk _)]
  · push Not at hk
    obtain ⟨j, hj⟩ := hk
    rw [ite_eq_right (fun he' => hj (he.mp he' j))]
    unfold exponentialSector
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [indicator_of_notMem hj]), zero_div]
    rfl

theorem impulse_active_wave (S : Sectors H) {V : Set Space3} (hV : MeasurableSet V)
    {v : H.E} (hv : v ∈ sharpOffBand S Vᶜ) (n : ℕ) :
    ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → ∀ j, k j ∈ V := by
  have hp := (sharpOffBand S Vᶜ).starProjection_eq_self_iff.mpr hv
  rw [impulse_active_projection S hV] at hp
  filter_upwards [(sharpBandCount Vᶜ hV.compl).spectral_event S ({0} : Set ℝ)
    (measurableSet_singleton _) n v] with k hk σ hσ
  rw [hp] at hk
  have h0 : (sharpBandCount Vᶜ hV.compl).value n k ∈ ({0} : Set ℝ) := by
    by_contra hn
    apply hσ
    rw [hk, ite_eq_right hn, Pi.zero_apply]
  rw [Set.mem_singleton_iff, sharpBandCount_eq_zero] at h0
  exact fun j => not_not.mp (h0 j)

theorem impulse_local_preserves_active (S : Sectors H) {V : Set Space3}
    (hV : MeasurableSet V) (U : Unitary H H)
    (hU : ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∈ V → f k = 0) → ∀ v,
      U (S.displacement f v) = S.displacement f (U v))
    {v : H.E} (hv : v ∈ sharpOffBand S Vᶜ) : U v ∈ sharpOffBand S Vᶜ := by
  apply (sharpOffBand S Vᶜ).starProjection_eq_self_iff.mp
  have hp := (sharpOffBand S Vᶜ).starProjection_eq_self_iff.mpr hv
  rw [impulse_active_projection S hV] at hp ⊢
  let E := (sharpBandCount Vᶜ hV.compl).spectral S
  have hwV : ∀ k ∈ V, bandIndicator Vᶜ k = 0 := by
    intro k hk
    simp [bandIndicator, hk]
  have he := impulse_law_of_phase (E := E) U fun s z =>
    reached_localKick_exterior_phase S hV (bandIndicator_measurable hV.compl) hwV U hU s z
  rw [← boundedInd E (measurableSet_singleton _) ] at hp ⊢
  rw [impulse_bounded_of_law E U he (indBB (measurableSet_singleton _)), hp]

set_option maxHeartbeats 500000 in
/-- An exterior-Weyl commutant preserving the active subspace acts on the
active factor of the physical Fock split. -/
theorem impulse_local_split (S : Sectors H) {V : Set Space3} (hV : MeasurableSet V)
    (T : Op H)
    (hT : ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∈ V → f k = 0) → ∀ v,
      T (S.displacement f v) = S.displacement f (T v))
    (hK : ∀ v ∈ sharpOffBand S Vᶜ, T v ∈ sharpOffBand S Vᶜ) :
    let J := (frequencySplit_exists S hV).choose
    ∃ T₀ : Op (outsideHilbert S Vᶜ),
      T = J.right.pull T₀ ∧ ∀ z, (T₀ z : H.E) = T z := by
  intro J
  let K := outsideHilbert S Vᶜ
  let T₀ : Op K := ((sharpOffBand S Vᶜ).orthogonalProjectionOnto.comp T).comp
    (sharpOffBand S Vᶜ).subtypeL
  have hT₀ (z : K.E) : (T₀ z : H.E) = T z := by
    change (sharpOffBand S Vᶜ).starProjection (T z) = T z
    exact (sharpOffBand S Vᶜ).starProjection_eq_self_iff.mpr (hK _ z.property)
  have hPair (f : ValidAmp) (z : K.E) :
      J.pair (maskedCoherent S V f) z =
        (Complex.exp (-pairAmp (Vᶜ.indicator (f : Amp)) (Vᶜ.indicator (f : Amp)) / 2))⁻¹ •
          S.displacement (Vᶜ.indicator (f : Amp)) z := by
    let e := Vᶜ.indicator (f : Amp)
    let α := Complex.exp (-pairAmp e e / 2)
    let P : Between K H := pairWith (swapLegs J) (maskedCoherent S V f)
    let D : Between K H := α⁻¹ • (unitaryOp (S.displacement e)).comp (sharpOffBand S Vᶜ).subtypeL
    have hD : P = D := by
      apply onTotal (maskedCoherent_total S Vᶜ)
      intro g
      let p := V.indicator (g : Amp)
      have he := indicator_amp hV.compl f.property
      have hp := indicator_amp hV g.property
      have hpair : pairAmp e p = 0 :=
        local_pair_zero (V := Vᶜ)
          (ae_of_all _ fun k hk => indicator_of_notMem hk _)
          (ae_of_all _ fun k hk => indicator_of_notMem hk _)
      change J.pair (maskedCoherent S V f) (maskedCoherent S Vᶜ g) =
        α⁻¹ • S.displacement e (maskedCoherent S Vᶜ g)
      rw [(frequencySplit_exists S hV).choose_spec f g, maskedCoherent_val S hV.compl g, compl_compl,
        S.ordinary he hp, shiftCoeff, hpair, sub_zero, smul_smul, inv_mul_cancel₀ (Complex.exp_ne_zero _),
        one_smul]
      rfl
    exact DFunLike.congr_fun hD z
  have hEq : T = J.right.pull T₀ := by
    apply onTotal (bandJoin_total S V)
    rintro ⟨f,g⟩
    change T (S.expVec (bandJoin V f g)) = J.right.pull T₀ (S.expVec (bandJoin V f g))
    rw [← (frequencySplit_exists S hV).choose_spec f g, J.second, hPair, hPair, map_smul, hT₀,
      hT _ (indicator_amp hV.compl f.property)
        (ae_of_all _ fun k hk => indicator_of_notMem (notMem_compl_iff.mpr hk) _) _]
  exact ⟨T₀,hEq,hT₀⟩

/-- The whole-space norm of an operator acting on the active factor is
bounded by its norm on columns with exterior vacuum. -/
theorem impulse_local_norm (S : Sectors H) {V : Set Space3} (hV : MeasurableSet V)
    (T : Op H)
    (hT : ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∈ V → f k = 0) → ∀ v,
      T (S.displacement f v) = S.displacement f (T v))
    (hK : ∀ v ∈ sharpOffBand S Vᶜ, T v ∈ sharpOffBand S Vᶜ)
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ v ∈ sharpOffBand S Vᶜ, ‖T v‖ ≤ C*‖v‖) :
    ‖T‖ ≤ C := by
  let J := (frequencySplit_exists S hV).choose
  obtain ⟨T₀,hEq,hT₀⟩ := impulse_local_split S hV T hT hK
  have hT₀N : ‖T₀‖ ≤ C := ContinuousLinearMap.opNorm_le_bound _ hC fun z => by
    change ‖(T₀ z : H.E)‖ ≤ C * ‖(z : H.E)‖
    rw [hT₀]
    exact hBound _ z.property
  rw [hEq]
  exact (pullNorm J.right.toOperation T₀).trans hT₀N

end QG.Scalar.Dynamics.Radiation
