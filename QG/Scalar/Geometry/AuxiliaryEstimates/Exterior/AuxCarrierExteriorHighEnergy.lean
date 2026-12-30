import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCentredWord
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorPropagation
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorWordState
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorWordForce
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorAnalyticJet

/-! Uniform local energy for the centred carrier on a fixed physical ball. -/

noncomputable section
open Filter MeasureTheory Metric Set Matrix QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Gauge Fields ADM
open private reducedMetric_carrierField from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorEquation
open private carrierExteriorField_contDiffOn from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCommuted

/-- The signed wave energy of the centred carrier at order n is uniform
over exterior balls with one near-flat chart and one bound on the
coordinate jets through order (n+2)/2 in the ball's coordinates. -/
theorem exists_carrierExterior_centred_signedBall_energy_uniform (c : Constants) :
    ∃ ε > 0, ∀ n : ℕ, ∀ B ≥ 0, ∃ C ≥ 0, ∀ {Z : Development} {O : Set Four}, IsOpen O →
      ∀ a : CarrierExteriorWord n → ℝ,
      (∀ i j, ContDiffOn ℝ ((n + 2 : ℕ) : ℕ∞ω) (fun p => Z.1 p i j) O) →
      ContDiffOn ℝ ((n + 2 : ℕ) : ℕ∞ω) Z.2 O →
      (∀ p ∈ O, (Z.1 p).IsSymm) → (∀ p ∈ O, waveGauge Z.1 p) →
      (∀ p ∈ O, ReducedEinsteinScalar c Z.1 Z.2 p) →
      (∀ p ∈ O, ‖fun j => carrierField Z j p‖ < ε) →
      ∀ {τ T r₀ r σ : ℝ}, 0 ≤ T → 0 < r → r < r₀ - 5 * T → (σ = 1 ∨ σ = -1) →
      let K : Set Four := Icc (min τ (σ*T+τ)) (max τ (σ*T+τ)) ×ˢ closedBall 0 r₀
      K ⊆ O →
      (∀ p ∈ K, ∀ j (L : List Index), L ≠ [] → L.length ≤ (n + 2) / 2 →
        ‖exteriorD4Word L (carrierField Z j) p‖ ≤ B) →
      let E (p : Four) := admWaveSystemEnergy (spatialBlock (Z.1 p))
        (carrierExteriorCentredWordState Z n a (fun q => blockLapse (Z.1 q)) (fun q => shiftOf (Z.1 q)) p)
      ∀ s ∈ Icc (0 : ℝ) T, (∫ x in ball (0 : Space3) r, E (σ*s+τ,x)) ≤
        (∫ x in ball (0 : Space3) r₀, E (τ,x)) * Real.exp (C*s) := by
  let I := (Index × Index) ⊕ (ReducedComponent × ReducedRate × ReducedRate)
  let f (i : I) (z : ReducedComponent → ℝ) : ℝ := i.elim
    (fun a => reducedInverse z a.1 a.2) (fun a => exteriorWaveCoefficient c z a.1 a.2.1 a.2.2)
  have hf (i : I) : AnalyticAt ℝ (f i) 0 := by
    cases i with
    | inl a => exact analyticAt_reducedInverse a.1 a.2
    | inr a => exact analyticAt_exteriorWaveCoefficient c a.1 a.2.1 a.2.2
  obtain ⟨εF,hεF,hCoeff⟩ := exists_carrierExterior_analytic_word_bounds_uniform f hf
  obtain ⟨εE,hεE,hEnergy⟩ := exists_carrierExterior_system_signedBall_energy
  obtain ⟨εA,hεA,A,hA,hADM⟩ := exists_carrierExteriorADM_rate_le
  obtain ⟨εN,hεN,hNear⟩ := exists_carrierNearFlat_adm
  let ε := min (min εF εE) (min εA εN)
  refine ⟨ε,lt_min (lt_min hεF hεE) (lt_min hεA hεN),?_⟩
  intro n B hB
  obtain ⟨D,hD,hComposition⟩ := hCoeff n B hB
  let J := 1 + (A + 3 * A)
  let L₁ := (((Fintype.card ReducedRate : ℝ)^2 * (4 : ℝ)^n) +
      ((Fintype.card Index : ℝ)^2 * (2 : ℝ)^n)) * (D * (1+B)^2) * J
  have hL₁ : 0 ≤ L₁ := by dsimp [L₁,J]; positivity
  obtain ⟨C,hC,hEstimate⟩ := hEnergy B hB L₁ hL₁
  refine ⟨(Fintype.card (CarrierExteriorWord n) : ℝ) * C,by positivity,?_⟩
  intro Z O hO a hg hφ hSym hGauge hEq hSmall τ T r₀ r σ hT hr hr₀ hσ K hKO hJet E
  let z (p : Four) (j : ReducedComponent) := carrierField Z j p
  let h (p : Four) := spatialBlock (Z.1 p)
  let N (p : Four) := blockLapse (Z.1 p)
  let V (p : Four) := shiftOf (Z.1 p)
  let u := carrierExteriorCentredWordField Z n a
  let U (p : Four) := carrierExteriorCentredWordState Z n a N V p
  have hField (j : ReducedComponent) := carrierExteriorField_contDiffOn hg hφ j
  have hz (p : Four) (hp : p ∈ O) : DifferentiableAt ℝ z p := differentiableAt_pi.mpr fun j =>
    ((hField j).contDiffAt (hO.mem_nhds hp)).differentiableAt (by positivity)
  have hu (i : CarrierExteriorWord n) : ContDiffOn ℝ 2 (u i) O := by
    apply ContDiffOn.sub _ contDiffOn_const
    apply exteriorD4Word_contDiffOn hO (List.ofFn i.1.2) 2
    apply (hField i.2).of_le
    have hi := i.1.1.isLt
    exact_mod_cast (show 2 + (List.ofFn i.1.2).length ≤ n+2 from by simp only [List.length_ofFn]; omega)
  have hFlat : flat4.IsSymm := by
    unfold flat4
    exact assemble_symm _ _ _ Matrix.isSymm_one
  have hNear' (p : Four) (hp : p ∈ O) :
      (h p).PosDef ∧ 1/2 < N p ∧ N p < 2 ∧ Z.1 p = assemble (h p) (N p) (V p) ∧
      (Z.1 p).det < 0 ∧
      ∀ v : Space3, (fun j => v j) ∈ admVelocities (h p) (N p) (V p) → ‖v‖ ≤ 5 := by
    have he (i j : Index) : z p (.inl (i,j)) = z p (.inl (j,i)) :=
      congrArg₂ (· - ·) ((hSym p hp).apply i j).symm (hFlat.apply i j).symm
    simpa only [z,h,N,V,reducedMetric_carrierField] using hNear (z p)
      ((hSmall p hp).trans_le ((min_le_right _ _).trans (min_le_right _ _))) he
  have hNp (p : Four) (hp : p ∈ O) : 0 < N p := (by norm_num : (0 : ℝ) < 1/2).trans (hNear' p hp).2.1
  have h00 (p : Four) (hp : p ∈ O) : (Z.1 p)⁻¹ 0 0 ≠ 0 := by
    intro hzero
    have hx : lapseOf (Z.1 p) = N p := by
      rw [(hNear' p hp).2.2.2.1]
      exact QG.Canonical.Energy.lapseOf_assemble _ _ _ (hNear' p hp).1 (hNp p hp)
    simp only [lapseOf,hzero,_root_.inv_zero,neg_zero,Real.sqrt_zero] at hx
    exact (hNp p hp).ne' hx.symm
  have hB₁ (p : Four) (hp : p ∈ K) (j : ReducedComponent) (k : Index) :
      ‖d4 (carrierField Z j) k p‖ ≤ B :=
    hJet p hp j [k] (by simp) (by simp only [List.length_singleton]; omega)
  obtain ⟨hRegular,hPrice⟩ := hComposition hO (fun j => (hField j).of_le
    (by exact_mod_cast (show n ≤ n+2 by omega))) (fun p hp =>
    (hSmall p hp).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hForcing (p : Four) (hp : p ∈ K) (i : CarrierExteriorWord n) : ‖box Z.1 (u i) p‖ ≤ L₁ * ‖U p‖ := by
    have hp' := hKO hp
    let H := admJetFactor (N p) (V p) * ‖U p‖
    have hH : 0 ≤ H := mul_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (admJetFactor_ge_one ..)) (norm_nonneg _)
    have hHigh j (L : List Index) (hL : L ≠ []) (hn : L.length ≤ n+1) :
        ‖exteriorD4Word L (carrierField Z j) p‖ ≤ H :=
      carrierExteriorCentredWordState_rate (hNp p hp').ne' a j L hn hL
    obtain ⟨hLowF,hHighF⟩ := hPrice p hp' H hH (hJet p hp)
      (fun j L hL hn => hHigh j L hL (hn.trans (Nat.le_succ n)))
    have hF (j : ReducedComponent) (a b : ReducedRate) :
        f (.inr (j,a,b)) ∘ z = fun q => exteriorWaveCoefficient c (z q) j a b := rfl
    have hInv (a b : Index) : f (.inl (a,b)) ∘ z = fun q => (Z.1 q)⁻¹ a b := by
      funext q
      change (reducedMetric (z q))⁻¹ a b = _
      rw [reducedMetric_carrierField]
    have hi := i.1.1.isLt
    have hBound := carrierExterior_box_word_le hO hg hφ (fun q hq => (hNear' q hq).2.2.2.2.1.ne)
      h00 hGauge hEq hp' (fun j a b => f (.inr (j,a,b)) ∘ z)
      (fun j a b q => congrFun (hF j a b) q) (fun j a b => hRegular (.inr (j,a,b)))
      hD hB hH (hJet p hp) hHigh
      (fun j a b L hL hN => hLowF (.inr (j,a,b)) L hL hN)
      (fun j a b L hL hN => hHighF (.inr (j,a,b)) L hL hN)
      (fun a b L hL hN => by rw [← hInv]; exact hLowF (.inl (a,b)) L hL hN)
      (fun a b L hL hN => by rw [← hInv]; exact hHighF (.inl (a,b)) L hL hN)
      i.2 (List.ofFn i.1.2) (by simp only [List.length_ofFn]; omega)
    rw [show box Z.1 (u i) p = _ from box_carrierExteriorCentredWordField Z n a i p]
    refine hBound.trans ?_
    have hADM' := hADM (hz p hp') ((hSmall p hp').trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hNV : ‖(fun i j => (h p)⁻¹ i j,N p,V p)‖ ≤ A := by
      simpa only [Function.comp_apply,carrierExteriorADM,z,reducedMetric_carrierField,h,N,V] using hADM'.2.2.1
    have hNV' : ‖(N p,V p)‖ ≤ A := (norm_snd_le _).trans hNV
    have hNV₁ : |N p| ≤ A := (norm_fst_le (N p,V p)).trans hNV'
    have hNV₂ (k : Axis) : |V p k| ≤ A :=
      (norm_le_pi_norm (V p) k).trans ((norm_snd_le (N p,V p)).trans hNV')
    have hJ : admJetFactor (N p) (V p) ≤ J := by
      have hs : ∑ j, |V p j| ≤ 3 * A :=
        (Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hNV₂ j)).trans_eq (by simp [Axis])
      exact add_le_add_right (add_le_add hNV₁ hs) _
    calc
      _ ≤ (((Fintype.card ReducedRate : ℝ)^2 * (4 : ℝ)^n) +
          ((Fintype.card Index : ℝ)^2 * (2 : ℝ)^n)) * (D * (1+B)^2 * (J * ‖U p‖)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hJ (norm_nonneg _)
      _ = _ := by dsimp only [L₁]; ring
  exact hEstimate hO (fun i j => (hg i j).of_le (by exact_mod_cast (show 1 ≤ n+2 by omega)))
    (hφ.of_le (by exact_mod_cast (show 1 ≤ n+2 by omega))) hu hSym hGauge
    (fun p hp => (hSmall p hp).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    hT hr hr₀ hσ hKO hB₁ hForcing

theorem exists_carrierExterior_centred_signedBall_energy (c : Constants) (n : ℕ) :
    ∃ ε > 0, ∀ B ≥ 0, ∃ C ≥ 0, ∀ {Z : Development} {O : Set Four}, IsOpen O →
      ∀ a : CarrierExteriorWord n → ℝ,
      (∀ i j, ContDiffOn ℝ ((n + 2 : ℕ) : ℕ∞ω) (fun p => Z.1 p i j) O) →
      ContDiffOn ℝ ((n + 2 : ℕ) : ℕ∞ω) Z.2 O →
      (∀ p ∈ O, (Z.1 p).IsSymm) → (∀ p ∈ O, waveGauge Z.1 p) →
      (∀ p ∈ O, ReducedEinsteinScalar c Z.1 Z.2 p) →
      (∀ p ∈ O, ‖fun j => carrierField Z j p‖ < ε) →
      ∀ {τ T r₀ r σ : ℝ}, 0 ≤ T → 0 < r → r < r₀ - 5 * T → (σ = 1 ∨ σ = -1) →
      let K : Set Four := Icc (min τ (σ*T+τ)) (max τ (σ*T+τ)) ×ˢ closedBall 0 r₀
      K ⊆ O →
      (∀ p ∈ K, ∀ j (L : List Index), L ≠ [] → L.length ≤ (n + 2) / 2 →
        ‖exteriorD4Word L (carrierField Z j) p‖ ≤ B) →
      let E (p : Four) := admWaveSystemEnergy (spatialBlock (Z.1 p))
        (carrierExteriorCentredWordState Z n a (fun q => blockLapse (Z.1 q)) (fun q => shiftOf (Z.1 q)) p)
      ∀ s ∈ Icc (0 : ℝ) T, (∫ x in ball (0 : Space3) r, E (σ*s+τ,x)) ≤
        (∫ x in ball (0 : Space3) r₀, E (τ,x)) * Real.exp (C*s) := by
  obtain ⟨ε,hε,h⟩ := exists_carrierExterior_centred_signedBall_energy_uniform c
  exact ⟨ε,hε,h n⟩

/-- The harmonic carrier's signed wave energy at order n is uniform
over exterior balls with one near-flat chart and one bound on the
coordinate jets through order (n+2)/2 in the ball's coordinates. -/
theorem exists_carrierExterior_high_signedBall_energy (c : Constants) (n : ℕ) :
    ∃ ε > 0, ∀ B ≥ 0, ∃ C ≥ 0, ∀ {Z : Development} {O : Set Four}, IsOpen O →
      (∀ i j, ContDiffOn ℝ ((n + 2 : ℕ) : ℕ∞ω) (fun p => Z.1 p i j) O) →
      ContDiffOn ℝ ((n + 2 : ℕ) : ℕ∞ω) Z.2 O →
      (∀ p ∈ O, (Z.1 p).IsSymm) → (∀ p ∈ O, waveGauge Z.1 p) →
      (∀ p ∈ O, ReducedEinsteinScalar c Z.1 Z.2 p) →
      (∀ p ∈ O, ‖fun j => carrierField Z j p‖ < ε) →
      ∀ {τ T r₀ r σ : ℝ}, 0 ≤ T → 0 < r → r < r₀ - 5 * T → (σ = 1 ∨ σ = -1) →
      let K : Set Four := Icc (min τ (σ*T+τ)) (max τ (σ*T+τ)) ×ˢ closedBall 0 r₀
      K ⊆ O →
      (∀ p ∈ K, ∀ j (L : List Index), L ≠ [] → L.length ≤ (n + 2) / 2 →
        ‖exteriorD4Word L (carrierField Z j) p‖ ≤ B) →
      let E (p : Four) := admWaveSystemEnergy (spatialBlock (Z.1 p))
        (carrierExteriorWordState Z n (fun q => blockLapse (Z.1 q)) (fun q => shiftOf (Z.1 q)) p)
      ∀ s ∈ Icc (0 : ℝ) T, (∫ x in ball (0 : Space3) r, E (σ*s+τ,x)) ≤
        (∫ x in ball (0 : Space3) r₀, E (τ,x)) * Real.exp (C*s) := by
  obtain ⟨ε,hε,hEnergy⟩ := exists_carrierExterior_centred_signedBall_energy c n
  refine ⟨ε,hε,fun B hB => ?_⟩
  obtain ⟨C,hC,hBound⟩ := hEnergy B hB
  refine ⟨C,hC,?_⟩
  intro Z O hO
  simpa only [carrierExteriorCentredWordState_zero] using hBound (Z := Z) hO 0

end QG.Scalar.Geometry.AuxiliaryPrice
