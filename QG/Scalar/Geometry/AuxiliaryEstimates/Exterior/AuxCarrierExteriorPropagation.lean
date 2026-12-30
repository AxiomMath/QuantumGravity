import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorADMChart
import QG.Scalar.Geometry.Spacetime.ADMWaveBalance
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorEnergy
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorLower
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorState

/-! Signed uniform local energy for the actual exterior Einstein wave. -/

noncomputable section
open Filter Matrix Metric MeasureTheory Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open ADM Fields Gauge
open private reducedMetric_carrierField from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorEquation
open private state_contDiffOn_one equation_lower_on_compact lower_eq_of_germ from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryFiniteEnergy
open private stateDeriv_eq_fderiv from QG.Scalar.Geometry.Spacetime.ADMScalarLocalUniqueness

/-- Uniform signed energy of a finite forced wave system on the same
near-flat harmonic carrier. The forcing is measured in the ADM states
of the whole system, permitting an arbitrary finite set of commutes. -/
theorem exists_carrierExterior_system_signedBall_energy :
    ∃ ε > 0, ∀ R ≥ 0, ∀ L₁ ≥ 0, ∃ C ≥ 0, ∀ {ι : Type} [Fintype ι]
      {Z : Development} {u : ι → Function4} {O : Set Four}, IsOpen O →
      (∀ i j, ContDiffOn ℝ 1 (fun p => Z.1 p i j) O) → ContDiffOn ℝ 1 Z.2 O →
      (∀ i, ContDiffOn ℝ 2 (u i) O) →
      (∀ p ∈ O, (Z.1 p).IsSymm) → (∀ p ∈ O, waveGauge Z.1 p) →
      (∀ p ∈ O, ‖fun j => carrierField Z j p‖ < ε) →
      ∀ {τ T r₀ r σ : ℝ}, 0 ≤ T → 0 < r → r < r₀ - 5 * T → (σ = 1 ∨ σ = -1) →
      let K : Set Four := Icc (min τ (σ*T+τ)) (max τ (σ*T+τ)) ×ˢ closedBall 0 r₀
      K ⊆ O → (∀ p ∈ K, ∀ j k, ‖d4 (carrierField Z j) k p‖ ≤ R) →
      let U (p : Four) := fun i => admScalarWaveState
        (fun q => blockLapse (Z.1 q)) (fun q => shiftOf (Z.1 q)) (u i) p
      (∀ p ∈ K, ∀ i, ‖box Z.1 (u i) p‖ ≤ L₁ * ‖U p‖) →
      let E (p : Four) := admWaveSystemEnergy (spatialBlock (Z.1 p)) (U p)
      ∀ s ∈ Icc (0 : ℝ) T, (∫ x in ball (0 : Space3) r, E (σ*s+τ,x)) ≤
        (∫ x in ball (0 : Space3) r₀, E (τ,x)) * Real.exp ((Fintype.card ι : ℝ) * C * s) := by
  obtain ⟨εA,hεA,A,hA,hADM⟩ := exists_carrierExteriorADM_rate_le
  obtain ⟨εC,hεC,a,ha,hCoercive⟩ := exists_carrierExteriorADM_coercive
  obtain ⟨εN,hεN,hNear⟩ := exists_carrierNearFlat_adm
  let ε := min εA (min εC εN)
  let B := A + 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨M,hM,hCoeff⟩ := exists_admWaveCoefficientRate_le A
  refine ⟨ε,lt_min hεA (lt_min hεC hεN),?_⟩
  intro R hR L₁ hL₁
  let D := A * R
  let L₀ := 4 * (1 + 3 * B) * D * B + 4 * D + B
  let L := L₀ + B * L₁
  let m := M * (D + L)
  have hD : 0 ≤ D := mul_nonneg hA hR
  have hL₀ : 0 ≤ L₀ := by dsimp [L₀]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hm : 0 ≤ m := mul_nonneg hM (add_nonneg hD hL)
  refine ⟨m / a,by positivity,?_⟩
  intro ι _ Z u O hO hg hφ hu hSym hGauge hSmall τ T r₀ r σ hT hr hr₀ hσ K hKO hJet U hForce E
  let z (p : Four) (j : ReducedComponent) := carrierField Z j p
  let h (p : Four) := spatialBlock (Z.1 p)
  let N (p : Four) := blockLapse (Z.1 p)
  let V (p : Four) := shiftOf (Z.1 p)
  let w (p : Four) := (fun i j => (h p)⁻¹ i j,N p,V p)
  have hwEq : w = carrierExteriorADM ∘ z := funext fun p => by
    simp only [w,Function.comp_apply,carrierExteriorADM,z,reducedMetric_carrierField,h,N,V]
  have hSymZ (p : Four) (hp : p ∈ O) (i j : Index) : z p (.inl (i,j)) = z p (.inl (j,i)) := by
    change Z.1 p i j - flat4 i j = Z.1 p j i - flat4 j i
    have hFlat : flat4.IsSymm := by
      unfold flat4
      exact assemble_symm _ _ _ Matrix.isSymm_one
    exact congrArg₂ (· - ·) ((hSym p hp).apply i j).symm (hFlat.apply i j).symm
  have hzA (p : Four) (hp : p ∈ O) : ‖z p‖ < εA :=
    (hSmall p hp).trans_le (min_le_left _ _)
  have hzC (p : Four) (hp : p ∈ O) : ‖z p‖ < εC :=
    (hSmall p hp).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hzN (p : Four) (hp : p ∈ O) : ‖z p‖ < εN :=
    (hSmall p hp).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hNear' (p : Four) (hp : p ∈ O) : (h p).PosDef ∧ 1/2 < N p ∧ N p < 2 ∧
      Z.1 p = assemble (h p) (N p) (V p) ∧ (Z.1 p).det < 0 ∧
      ∀ v : Space3, (fun j => v j) ∈ admVelocities (h p) (N p) (V p) → ‖v‖ ≤ 5 := by
    simpa only [z,h,N,V,reducedMetric_carrierField] using hNear (z p) (hzN p hp) (hSymZ p hp)
  have hh (p : Four) (hp : p ∈ O) := (hNear' p hp).1
  have hNp (p : Four) (hp : p ∈ O) : 0 < N p := by linarith [(hNear' p hp).2.1]
  have hCarrier (j : ReducedComponent) : ContDiffOn ℝ 1 (carrierField Z j) O := by
    rcases j with ⟨i,j⟩ | ⟨⟩
    · exact (hg i j).sub contDiffOn_const
    · exact hφ
  have hz (p : Four) (hp : p ∈ O) : ContDiffAt ℝ 1 z p :=
    contDiffAt_pi.mpr fun j => (hCarrier j).contDiffAt (hO.mem_nhds hp)
  have hw (p : Four) (hp : p ∈ O) : ContDiffAt ℝ 1 w p := by
    rw [hwEq]
    exact (hADM ((hz p hp).differentiableAt one_ne_zero) (hzA p hp)).1.comp p (hz p hp)
  have hBdiff (i j : Axis) : ContDiffOn ℝ 1 (fun p => (h p)⁻¹ i j) O :=
    fun p hp => (contDiffAt_pi.mp (contDiffAt_pi.mp (hw p hp).fst i) j).contDiffWithinAt
  have hNdiff : ContDiffOn ℝ 1 N O := fun p hp => (hw p hp).snd.fst.contDiffWithinAt
  have hVdiff (i : Axis) : ContDiffOn ℝ 1 (fun p => V p i) O :=
    fun p hp => (contDiffAt_pi.mp (hw p hp).snd.snd i).contDiffWithinAt
  have hU (i : ι) : ContDiffOn ℝ 1 (fun p => U p i) O :=
    state_contDiffOn_one hO hNdiff hVdiff (fun p hp => (hNp p hp).ne') (hu i)
  have hpw (p : Four) (hp : p ∈ K) : ‖w p‖ ≤ A ∧ ∀ k, ‖fderiv ℝ w p (unit4 k)‖ ≤ D := by
    obtain ⟨_,_,hVal,hDeriv⟩ := hADM ((hz p (hKO hp)).differentiableAt one_ne_zero) (hzA p (hKO hp))
    rw [hwEq]
    refine ⟨hVal,fun k => (hDeriv k).trans (mul_le_mul_of_nonneg_left ?_ hA)⟩
    rw [fderiv_pi fun j => ((contDiffAt_pi.mp (hz p (hKO hp)) j)).differentiableAt one_ne_zero]
    exact (pi_norm_le_iff_of_nonneg hR).mpr (fun j => hJet p hp j k)
  have hFirstOrder (p : Four) (hp : p ∈ K) (i : ι) :
      ‖fderiv ℝ (fun q => U q i) p (unit4 0) + ∑ k : Axis,
        admWaveSymbol (h p) (N p) (V p) (fun j => axis k j)
          (fderiv ℝ (fun q => U q i) p (unit4 k.succ))‖ ≤ L * ‖U p‖ := by
    have hi := ((hU i).contDiffAt (hO.mem_nhds (hKO hp))).differentiableAt one_ne_zero
    simp_rw [← stateDeriv_eq_fderiv hi]
    have hp' : p ∈ O := hKO hp
    have hGerm : (fun q => assemble (h q) (N q) (V q)) =ᶠ[𝓝 p] Z.1 :=
      Filter.mem_of_superset (hO.mem_nhds hp') fun q hq => ((hNear' q hq).2.2.2.1).symm
    rw [equation_lower_on_compact hO (isCompact_Icc.prod (isCompact_closedBall _ _)) hKO
      hh hNdiff hVdiff hNp (hu i) hp,lower_eq_of_germ hGerm Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl,
      box_eq_of_germ hGerm Filter.EventuallyEq.rfl]
    have hNval : |N p| ≤ B := by
      rw [abs_of_pos (hNp p hp')]
      exact (hNear' p hp').2.2.1.le.trans (by dsimp [B]; linarith)
    have hNinv : |(N p)⁻¹| ≤ B := by
      rw [abs_of_pos (inv_pos.mpr (hNp p hp')),inv_eq_one_div]
      exact ((div_le_iff₀ (hNp p hp')).mpr (by linarith [(hNear' p hp').2.1] : 1 ≤ 2 * N p)).trans
        (by dsimp [B]; linarith)
    have hVval (j : Axis) : |V p j| ≤ B := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (V p) j).trans (((norm_snd_le (w p).2).trans (norm_snd_le (w p))).trans
        ((hpw p hp).1.trans (by dsimp [B]; linarith)))
    have hWdiff := (hw p hp').differentiableAt one_ne_zero
    have hDN (k : Index) : |d4 N k p| ≤ D := by
      rw [← Real.norm_eq_abs,d4,hWdiff.hasFDerivAt.snd.fst.fderiv]
      exact (norm_fst_le _).trans ((norm_snd_le _).trans ((hpw p hp).2 k))
    have hDV (j : Axis) (k : Index) : |d4 (fun q => V q j) k p| ≤ D := by
      let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Axis => ℝ) j
      have hd : HasFDerivAt (fun q => V q j)
          (P.comp (fderiv ℝ (fun q => (w q).2.2) p)) p :=
        P.hasFDerivAt.comp p hWdiff.snd.snd.hasFDerivAt
      rw [← Real.norm_eq_abs,d4,hd.fderiv,hWdiff.hasFDerivAt.snd.snd.fderiv]
      change ‖((fderiv ℝ w p) (unit4 k)).2.2 j‖ ≤ D
      exact (norm_le_pi_norm _ j).trans ((norm_snd_le _).trans ((norm_snd_le _).trans ((hpw p hp).2 k)))
    have hForce' := hForce p hp i
    change ‖admScalarLower Z.1 N V p (U p i) + admScalarForcing (N p) (box Z.1 (u i) p)‖ ≤ _
    have hLower : ‖admScalarLower Z.1 N V p (U p i)‖ ≤ L₀ * ‖U p‖ :=
      (admScalarLower_harmonic_le (hGauge p hp') N V (u i) (hNp p hp').ne'
        hB hD hNval hNinv hVval hDN hDV).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm (U p) i) hL₀)
    have hForcing : ‖admScalarForcing (N p) (box Z.1 (u i) p)‖ ≤ B * (L₁ * ‖U p‖) := by
      simp only [admScalarForcing,Prod.norm_def,norm_zero,max_self,norm_mul,
        norm_neg,Real.norm_eq_abs]
      rw [max_eq_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact mul_le_mul hNval (by simpa only [Real.norm_eq_abs] using hForce') (abs_nonneg _) hB
    exact (norm_add_le _ _).trans ((add_le_add hLower hForcing).trans_eq (by dsimp [L]; ring))
  have hRate (p : Four) (hp : p ∈ K) : admWaveCoefficientRate h N V L p ≤ m :=
    hCoeff ((hw p (hKO hp)).differentiableAt one_ne_zero) (hpw p hp).1 hD hL (hpw p hp).2
  have hEnergy (p : Four) (hp : p ∈ K) :
      a * (∑ i, ‖U p i‖ ^ 2) ≤ admWaveSystemEnergy (h p) (U p) := by
    rw [admWaveSystemEnergy, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [z,h,reducedMetric_carrierField] using hCoercive (z p) (hzC p (hKO hp)) (hSymZ p (hKO hp)) (U p i)
  have hBulk := admWaveSystem_bulk_of_bounds hO hKO hh hBdiff hNdiff hVdiff
    (fun i => (hU i).differentiableOn one_ne_zero) hL hFirstOrder ha hm hRate hEnergy
  have hDiv : (Fintype.card ι : ℝ) * (m / a) = (Fintype.card ι : ℝ) * m / a := by ring
  rw [hDiv]
  exact admWaveEnergy_signedBall_le hO hh hBdiff hNdiff hVdiff hNp hu hT hr
    (by norm_num) hr₀ hσ hKO (fun p hp => (hNear' p (hKO hp)).2.2.2.2.2) hBulk

/-- The reduced Einstein and scalar waves and their first commutes obey
a signed energy estimate with one coefficient on every admissible ball.
The first-jet cap is in the coordinates of that ball. -/
theorem exists_carrierExterior_signedBall_energy (c : Constants) :
    ∃ ε > 0, ∀ R ≥ 0, ∃ C ≥ 0, ∀ {Z : Development} {O : Set Four}, IsOpen O →
      (∀ i j, ContDiffOn ℝ 3 (fun p => Z.1 p i j) O) → ContDiffOn ℝ 3 Z.2 O →
      (∀ p ∈ O, (Z.1 p).IsSymm) → (∀ p ∈ O, waveGauge Z.1 p) →
      (∀ p ∈ O, ReducedEinsteinScalar c Z.1 Z.2 p) →
      (∀ p ∈ O, ‖fun j => carrierField Z j p‖ < ε) →
      ∀ {τ T r₀ r σ : ℝ}, 0 ≤ T → 0 < r → r < r₀ - 5 * T → (σ = 1 ∨ σ = -1) →
      let K : Set Four := Icc (min τ (σ*T+τ)) (max τ (σ*T+τ)) ×ˢ closedBall 0 r₀
      K ⊆ O → (∀ p ∈ K, ∀ j k, ‖d4 (carrierField Z j) k p‖ ≤ R) →
      let E (p : Four) := admWaveSystemEnergy (spatialBlock (Z.1 p))
        (fun i => admScalarWaveState (fun q => blockLapse (Z.1 q)) (fun q => shiftOf (Z.1 q))
          (carrierExteriorWaveField Z i) p)
      ∀ s ∈ Icc (0 : ℝ) T, (∫ x in ball (0 : Space3) r, E (σ*s+τ,x)) ≤
        (∫ x in ball (0 : Space3) r₀, E (τ,x)) * Real.exp (C*s) := by
  obtain ⟨εE,hεE,hEnergy⟩ := exists_carrierExterior_system_signedBall_energy
  obtain ⟨εF,hεF,J₀,hJ₀,hForce⟩ := exists_carrierExterior_box_state_bound c
  obtain ⟨εA,hεA,A,hA,hADM⟩ := exists_carrierExteriorADM_rate_le
  obtain ⟨εN,hεN,hNear⟩ := exists_carrierNearFlat_adm
  let ε := min (min εE εF) (min εA εN)
  let J := 1 + (A + 3 * A)
  refine ⟨ε,lt_min (lt_min hεE hεF) (lt_min hεA hεN),?_⟩
  intro R hR
  let L₁ := J₀ * R * (R + 1) * J
  have hL₁ : 0 ≤ L₁ := by dsimp [L₁,J]; positivity
  obtain ⟨C,hC,hEstimate⟩ := hEnergy R hR L₁ hL₁
  refine ⟨(Fintype.card (ReducedComponent ⊕ ReducedRate) : ℝ) * C,by positivity,?_⟩
  intro Z O hO hg hφ hSym hGauge hEq hSmall τ T r₀ r σ hT hr hr₀ hσ K hKO hJet E
  let z (p : Four) (j : ReducedComponent) := carrierField Z j p
  let h (p : Four) := spatialBlock (Z.1 p)
  let N (p : Four) := blockLapse (Z.1 p)
  let V (p : Four) := shiftOf (Z.1 p)
  let u := carrierExteriorWaveField Z
  let U (p : Four) (i : ReducedComponent ⊕ ReducedRate) := admScalarWaveState N V (u i) p
  have hCarrier (j : ReducedComponent) : ContDiffOn ℝ 3 (carrierField Z j) O := by
    rcases j with ⟨i,j⟩ | ⟨⟩
    · exact (hg i j).sub contDiffOn_const
    · exact hφ
  have hu (i : ReducedComponent ⊕ ReducedRate) : ContDiffOn ℝ 2 (u i) O := by
    cases i with
    | inl j => exact (hCarrier j).of_le (by decide)
    | inr i => exact contDiffOn_d4_of_succ (n := 2) hO (hCarrier i.2) i.1
  have hForce' (p : Four) (hp : p ∈ K) (i : ReducedComponent ⊕ ReducedRate) :
      ‖box Z.1 (u i) p‖ ≤ L₁ * ‖U p‖ := by
    have hp' := hKO hp
    have hSmall' := hSmall p hp'
    have hz : DifferentiableAt ℝ z p := differentiableAt_pi.mpr fun j =>
      ((hCarrier j).contDiffAt (hO.mem_nhds hp')).differentiableAt (by decide)
    have hFlat : flat4.IsSymm := by
      unfold flat4
      exact assemble_symm _ _ _ Matrix.isSymm_one
    have hSymZ (i j : Index) : z p (.inl (i,j)) = z p (.inl (j,i)) :=
      congrArg₂ (· - ·) ((hSym p hp').apply i j).symm (hFlat.apply i j).symm
    have hNear' := hNear (z p) (hSmall'.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hSymZ
    rw [reducedMetric_carrierField] at hNear'
    have hNp : 0 < N p := (by norm_num : (0 : ℝ) < 1/2).trans hNear'.2.1
    have hADM' := hADM hz (hSmall'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hNV : ‖(fun i j => (h p)⁻¹ i j, N p, V p)‖ ≤ A := by
      simpa only [Function.comp_apply,carrierExteriorADM,z,reducedMetric_carrierField,h,N,V] using hADM'.2.2.1
    have hV (j : Axis) : |V p j| ≤ A := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (V p) j).trans ((norm_snd_le (_,V p)).trans ((norm_snd_le _) |>.trans hNV))
    have hN : |N p| ≤ A := by
      rw [← Real.norm_eq_abs]
      exact (norm_fst_le (N p,V p)).trans ((norm_snd_le _) |>.trans hNV)
    have hJ : admJetFactor (N p) (V p) ≤ J := by
      unfold J admJetFactor
      have hs : ∑ j, |V p j| ≤ 3 * A :=
        (Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hV j)).trans_eq (by simp [Axis])
      exact add_le_add_right (add_le_add hN hs) _
    have hNe (q : Four) (hq : q ∈ O) :
        (Z.1 q).det ≠ 0 ∧ (Z.1 q)⁻¹ 0 0 ≠ 0 := by
      have hSymQ (i j : Index) : z q (.inl (i,j)) = z q (.inl (j,i)) :=
        congrArg₂ (· - ·) ((hSym q hq).apply i j).symm (hFlat.apply i j).symm
      have hQ := hNear (z q) ((hSmall q hq).trans_le
        ((min_le_right _ _).trans (min_le_right _ _))) hSymQ
      rw [reducedMetric_carrierField] at hQ
      refine ⟨hQ.2.2.2.2.1.ne,fun hZero => ?_⟩
      have hLapse : 0 < blockLapse (Z.1 q) := (by norm_num : (0 : ℝ) < 1/2).trans hQ.2.1
      have he : lapseOf (Z.1 q) = blockLapse (Z.1 q) := by
        nth_rw 1 [hQ.2.2.2.1]
        exact QG.Canonical.Energy.lapseOf_assemble _ _ _ hQ.1 hLapse
      simp only [lapseOf,hZero,_root_.inv_zero,neg_zero,Real.sqrt_zero] at he
      exact hLapse.ne' he.symm
    exact (hForce hO hg hφ (fun q hq => (hNe q hq).1) (fun q hq => (hNe q hq).2)
      hGauge hEq p hp' (hSmall'.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      N V hNp.ne' hR (hJet p hp) i).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ (by positivity)) (norm_nonneg _))
  exact hEstimate hO (fun i j => (hg i j).of_le (by decide)) (hφ.of_le (by decide)) hu
    hSym hGauge (fun p hp => (hSmall p hp).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    hT hr hr₀ hσ hKO hJet hForce'

end QG.Scalar.Geometry.AuxiliaryPrice
