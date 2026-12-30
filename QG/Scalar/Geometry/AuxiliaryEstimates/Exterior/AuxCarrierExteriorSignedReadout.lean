import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorHighEnergy
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorHighReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorEntranceEnergy

/-! Pointwise signed exterior evolution from the price on the entrance ball. -/

noncomputable section
open Matrix Metric MeasureTheory Set QG.ScalarModel
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open ADM Fields Gauge
open private carrierExteriorField_contDiffOn from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCommuted
open private reducedMetric_carrierField from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorEquation
open private state_contDiffOn_one from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryFiniteEnergy

/-- Read the lower ordered jets in the same rescaled ball and over the
same signed wait as the energy. A fixed bound on the lower jets in the
ball keeps the output linear in the higher entrance jet price `D`. -/
theorem exists_carrierExterior_signed_word_of_entrance_uniform (c : Constants)
    {r₀ r T₀ : ℝ} (hr : 0 < r) (hRad : r < r₀ - 5*T₀) :
    ∃ ε > 0, ∀ n : ℕ, ∀ B ≥ 0, ∃ J ≥ 0, ∀ {Z : Development} {I : Set ℝ}, IsOpen I →
      ∀ b : CarrierExteriorWord n → ℝ,
      let O := I ×ˢ (univ : Set Space3)
      (∀ i j, ContDiffOn ℝ ((n+2 : ℕ) : ℕ∞ω) (fun p => Z.1 p i j) O) →
      ContDiffOn ℝ ((n+2 : ℕ) : ℕ∞ω) Z.2 O →
      (∀ p ∈ O, (Z.1 p).IsSymm) → (∀ p ∈ O, waveGauge Z.1 p) →
      (∀ p ∈ O, ReducedEinsteinScalar c Z.1 Z.2 p) →
      (∀ p ∈ O, ‖fun j => carrierField Z j p‖ < ε) →
      ∀ {τ T σ D : ℝ}, 0 ≤ T → T ≤ T₀ → 0 ≤ D → (σ = 1 ∨ σ = -1) →
      Icc (min τ (σ*T+τ)) (max τ (σ*T+τ)) ⊆ I →
      (∀ t ∈ Icc (min τ (σ*T+τ)) (max τ (σ*T+τ)), ∀ x ∈ closedBall (0 : Space3) r₀,
        ∀ j (L : List Index), L ≠ [] → L.length ≤ (n+2)/2 →
          ‖exteriorD4Word L (carrierField Z j) (t,x)‖ ≤ B) →
      (∀ x ∈ ball (0 : Space3) r₀, ∀ i, ‖carrierExteriorCentredWordField Z n b i (τ,x)‖ ≤ D) →
      (∀ x ∈ ball (0 : Space3) r₀, ∀ j (L : List Index), L ≠ [] → L.length ≤ n+1 →
          ‖exteriorD4Word L (carrierField Z j) (τ,x)‖ ≤ D) →
      ∀ s ∈ Icc (0 : ℝ) T, ∀ i : CarrierExteriorWord n, i.1.1.val < n →
        ‖carrierExteriorCentredWordField Z n b i (σ*s+τ,0)‖ ≤ J * D := by
  obtain ⟨εE,hεE,hEnergy⟩ := exists_carrierExterior_centred_signedBall_energy_uniform c
  obtain ⟨εR,hεR,a,ha,C,hC,hRead⟩ := exists_carrierExterior_centredWord_of_energy hr
  obtain ⟨εI,hεI,hEntranceEnergy⟩ := exists_carrierExterior_energy_le_of_words_uniform
  obtain ⟨εA,hεA,_,_,hADM⟩ := exists_carrierExteriorADM_rate_le
  obtain ⟨εN,hεN,hNear⟩ := exists_carrierNearFlat_adm
  let ε := min (min εE εR) (min εI (min εA εN))
  refine ⟨ε,lt_min (lt_min hεE hεR) (lt_min hεI (lt_min hεA hεN)),?_⟩
  intro n B hB
  obtain ⟨K,hK,hInit⟩ := hEntranceEnergy n
  obtain ⟨P,hP,hPropagate⟩ := hEnergy n B hB
  let V₀ := (volume (ball (0 : Space3) r₀)).toReal
  let M := Real.sqrt (V₀ * K * Real.exp (P*T₀) / a)
  refine ⟨C * M,by positivity,?_⟩
  intro Z I hI b O hg hφ hSym hGauge hEq hSmall τ T σ D hT hT' hD hσ hTime hJet hValue hEntrance s hs i hi
  have hO : IsOpen O := hI.prod isOpen_univ
  let z (p : Four) (j : ReducedComponent) := carrierField Z j p
  let h (p : Four) := spatialBlock (Z.1 p)
  let N (p : Four) := blockLapse (Z.1 p)
  let V (p : Four) := shiftOf (Z.1 p)
  let U (p : Four) := carrierExteriorCentredWordState Z n b N V p
  let E (p : Four) := admWaveSystemEnergy (h p) (U p)
  have hZ (p : Four) (hp : p ∈ O) : ContDiffAt ℝ 1 z p := contDiffAt_pi.mpr fun k =>
    ((carrierExteriorField_contDiffOn hg hφ k).of_le (by exact_mod_cast (show 1 ≤ n+2 by omega))).contDiffAt
      (hO.mem_nhds hp)
  have hQr (p : Four) (hp : p ∈ O) : ContDiffAt ℝ 1
      (fun q => (fun i j => (h q)⁻¹ i j,N q,V q)) p := by
    have hz := hZ p hp
    have hA := (hADM (hz.differentiableAt one_ne_zero) ((hSmall p hp).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))).1.comp p hz
    have hEq : (fun q => (fun i j => (h q)⁻¹ i j,N q,V q)) = carrierExteriorADM ∘ z :=
      funext fun q => by
        simp only [Function.comp_apply,carrierExteriorADM,z,reducedMetric_carrierField,h,N,V]
    rw [hEq]
    exact hA
  have hInv (i j : Axis) : ContDiffOn ℝ 1 (fun p => (h p)⁻¹ i j) O := fun p hp =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp (hQr p hp).fst i) j).contDiffWithinAt
  have hN : ContDiffOn ℝ 1 N O := fun p hp => (hQr p hp).snd.fst.contDiffWithinAt
  have hV (i : Axis) : ContDiffOn ℝ 1 (fun p => V p i) O := fun p hp =>
    (contDiffAt_pi.mp (hQr p hp).snd.snd i).contDiffWithinAt
  have hN₀ (p : Four) (hp : p ∈ O) : N p ≠ 0 := by
    have hFlat : flat4.IsSymm := by
      unfold flat4
      exact assemble_symm _ _ _ Matrix.isSymm_one
    have hSym' (i j : Index) : z p (.inl (i,j)) = z p (.inl (j,i)) :=
      congrArg₂ (· - ·) ((hSym p hp).apply i j).symm (hFlat.apply i j).symm
    have hNear' := hNear (z p) ((hSmall p hp).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) hSym'
    have hNp : 1/2 < N p := by simpa only [z,N,reducedMetric_carrierField] using hNear'.2.1
    linarith
  have hU (i : CarrierExteriorWord n) : ContDiffOn ℝ 1 (fun p => U p i) O := by
    apply state_contDiffOn_one hO hN hV hN₀
    apply ContDiffOn.sub _ contDiffOn_const
    apply exteriorD4Word_contDiffOn hO (List.ofFn i.1.2) 2
    apply (carrierExteriorField_contDiffOn hg hφ i.2).of_le
    have hi := i.1.1.isLt
    exact_mod_cast (show 2 + (List.ofFn i.1.2).length ≤ n+2 from by simp only [List.length_ofFn]; omega)
  have hE : ContDiffOn ℝ 1 E O := (admWaveSystem_energy_flux_smooth hInv hN hV hU).1
  have hSlice {t : ℝ} (ht : t ∈ I) : Continuous (fun x : Space3 => E (t,x)) := by
    apply continuousOn_univ.mp
    exact hE.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨ht,hx⟩)
  have hτ : τ ∈ I := hTime ⟨min_le_left ..,le_max_left ..⟩
  have hts : σ * s + τ ∈ I := by
    apply hTime
    rcases hσ with rfl | rfl
    · rw [one_mul,one_mul]
      exact ⟨(min_le_left ..).trans (by linarith [hs.1]),(by linarith [hs.2] : s+τ ≤ T+τ).trans (le_max_right ..)⟩
    · simp only [neg_mul,one_mul]
      exact ⟨(min_le_right ..).trans (by linarith [hs.2]), (by linarith [hs.1] : -s+τ ≤ τ).trans (le_max_left ..)⟩
  have hE₀ : ∫ x in ball (0 : Space3) r₀, E (τ,x) ≤ V₀ * (K * D^2) := by
    have hIntegrable : IntegrableOn (fun x : Space3 => E (τ,x)) (closedBall 0 r₀) :=
      (hSlice hτ).continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space3) r₀)
    have hConst : IntegrableOn (fun _ : Space3 => K * D^2) (ball (0 : Space3) r₀) :=
      integrableOn_const
    change _ ≤ (volume : Measure Space3).real (ball 0 r₀) • (K * D^2)
    rw [← setIntegral_const]
    exact setIntegral_mono_on (hIntegrable.mono_set ball_subset_closedBall) hConst measurableSet_ball fun x hx =>
      hInit Z b (τ,x) hD ((hZ (τ,x) ⟨hτ,mem_univ _⟩).differentiableAt one_ne_zero)
        (hSym (τ,x) ⟨hτ,mem_univ _⟩) ((hSmall (τ,x) ⟨hτ,mem_univ _⟩).trans_le
        ((min_le_right _ _).trans (min_le_left _ _))) (hValue x hx) (hEntrance x hx)
  have hBound := hPropagate hO b hg hφ hSym hGauge hEq
    (fun p hp => (hSmall p hp).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    hT hr (show r < r₀ - 5*T by linarith) hσ
    (fun p hp => ⟨hTime hp.1,mem_univ _⟩) (fun p hp => hJet p.1 hp.1 p.2 hp.2) s hs
  have hCost : ∫ x in ball (0 : Space3) r, E (σ*s+τ,x) ≤ a * (M * D)^2 := by
    change _ ≤ _ at hBound
    calc
      _ ≤ (∫ x in ball (0 : Space3) r₀, E (τ,x)) * Real.exp (P * s) := hBound
      _ ≤ (V₀ * (K * D^2)) * Real.exp (P * s) := mul_le_mul_of_nonneg_right hE₀ (Real.exp_pos _).le
      _ ≤ (V₀ * (K * D^2)) * Real.exp (P*T₀) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.2.trans hT') hP)) (by positivity)
      _ = _ := by
        rw [mul_pow]
        dsimp only [M]
        rw [Real.sq_sqrt (by positivity)]
        field_simp
  have hRead' := hRead Z n b (σ*s+τ) hO (fun x => ⟨hts,mem_univ _⟩) hg hφ
    (fun x _ => ⟨hSym _ ⟨hts,mem_univ _⟩, (hSmall _ ⟨hts,mem_univ _⟩).trans_le
      ((min_le_left _ _).trans (min_le_right _ _))⟩) (hSlice hts) (M*D) (by positivity) hCost i hi
  exact hRead'.trans_eq (by ring)

theorem exists_carrierExterior_signed_word_of_entrance (c : Constants) (n : ℕ)
    {r₀ r T₀ : ℝ} (hr : 0 < r) (hRad : r < r₀ - 5*T₀) :
    ∃ ε > 0, ∀ B ≥ 0, ∃ J ≥ 0, ∀ {Z : Development} {I : Set ℝ}, IsOpen I →
      ∀ b : CarrierExteriorWord n → ℝ,
      let O := I ×ˢ (univ : Set Space3)
      (∀ i j, ContDiffOn ℝ ((n+2 : ℕ) : ℕ∞ω) (fun p => Z.1 p i j) O) →
      ContDiffOn ℝ ((n+2 : ℕ) : ℕ∞ω) Z.2 O →
      (∀ p ∈ O, (Z.1 p).IsSymm) → (∀ p ∈ O, waveGauge Z.1 p) →
      (∀ p ∈ O, ReducedEinsteinScalar c Z.1 Z.2 p) →
      (∀ p ∈ O, ‖fun j => carrierField Z j p‖ < ε) →
      ∀ {τ T σ D : ℝ}, 0 ≤ T → T ≤ T₀ → 0 ≤ D → (σ = 1 ∨ σ = -1) →
      Icc (min τ (σ*T+τ)) (max τ (σ*T+τ)) ⊆ I →
      (∀ t ∈ Icc (min τ (σ*T+τ)) (max τ (σ*T+τ)), ∀ x ∈ closedBall (0 : Space3) r₀,
        ∀ j (L : List Index), L ≠ [] → L.length ≤ (n+2)/2 →
          ‖exteriorD4Word L (carrierField Z j) (t,x)‖ ≤ B) →
      (∀ x ∈ ball (0 : Space3) r₀, ∀ i, ‖carrierExteriorCentredWordField Z n b i (τ,x)‖ ≤ D) →
      (∀ x ∈ ball (0 : Space3) r₀, ∀ j (L : List Index), L ≠ [] → L.length ≤ n+1 →
          ‖exteriorD4Word L (carrierField Z j) (τ,x)‖ ≤ D) →
      ∀ s ∈ Icc (0 : ℝ) T, ∀ i : CarrierExteriorWord n, i.1.1.val < n →
        ‖carrierExteriorCentredWordField Z n b i (σ*s+τ,0)‖ ≤ J * D := by
  obtain ⟨ε,hε,h⟩ := exists_carrierExterior_signed_word_of_entrance_uniform c hr hRad
  exact ⟨ε,hε,h n⟩

end QG.Scalar.Geometry.AuxiliaryPrice
