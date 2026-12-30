import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstWaitCharge
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorConserved
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierSmoothSlab
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceSharpCauchy

/-! The physical first wait with the four-vector transported from its initial slice. -/

noncomputable section
open Filter Matrix Set QG.ScalarModel QG.Canonical
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Gauge ADM

open private d4_translate waveGauge_physicalDates from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalDates
open private tendsto_weakScale_power from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass
open private carrierAtPhysicalDates_contDiffAt_of_patches from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierSmoothSlab
open private CarrierUncutEvolution.field_development from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierWholeSpacePrices
open private carrierField_smooth from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitial
open private carrierFour_norm_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstWaitCharge

private theorem reduced_carrierAtPhysicalDates (c : Constants) (F : Development) (p : Four) :
    ReducedEinsteinScalar c (carrierAtPhysicalDates F).1 (carrierAtPhysicalDates F).2 p ↔
      ReducedEinsteinScalar c F.1 F.2 (p+(1,0)) := by
  have hFirst (a : Index) : matrixD (fun q => F.1 (q+(1,0))) a p =
      matrixD F.1 a (p+(1,0)) := Matrix.ext fun i j => by
    rw [matrixD_apply,matrixD_apply]
    exact d4_translate (fun q => F.1 q i j) (1,0) p a
  have hSecond (f : Function4) (a b : Index) :
      d4 (d4 (fun q => f (q+(1,0))) b) a p = d4 (d4 f b) a (p+(1,0)) := by
    have he : d4 (fun q => f (q+(1,0))) b = fun q => d4 f b (q+(1,0)) :=
      funext fun q => d4_translate f (1,0) q b
    rw [he,d4_translate]
  have hMetric (i j a b : Index) : d4 (d4 (fun q => F.1 (q+(1,0)) i j) b) a p =
      d4 (d4 (fun q => F.1 q i j) b) a (p+(1,0)) := hSecond (fun q => F.1 q i j) a b
  simp only [ReducedEinsteinScalar,carrierAtPhysicalDates,metricWaveTerm,hFirst,hMetric,hSecond,d4_translate]

/-- The actual physical first wait supplies every hypothesis of the
charge transport except the weighted spatial words of its original
configuration and first time derivative on the Newton slice. -/
theorem eventually_exists_carrierFirstWait_conserved_of_sharp_entrance
    (c : Constants) {B η δ : ℝ} (hB : 0 ≤ B)
    (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1) :
    ∃ B' ≥ 0, ∃ K ≥ 0, ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q →
      Q ≤ S * Real.log S ^ (1/20 : ℝ) → ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a : ℝ → Aux) (E : CarrierEntranceSlice c Q d a) (Z : ℝ → Development),
        QG.Canonical.solvesCarrier c Q d a Z ∧ auxPrice Q 12 a (B' * weakScale S ^ 2) ∧
        CarrierEntranceGraph Q S B' a ∧ S ^ (-1 + δ) < 1 ∧
        ∀ θ, Lab.GlobalSlab c (Z θ) (Icc (-2) 5) S B' (S ^ (-1 + δ)) ∧
          (∀ i j, ContDiffOn ℝ 5 (fun p => (Z θ).1 p i j) (Ioo (-8) 6 ×ˢ (univ : Set Space3))) ∧
          ContDiffOn ℝ 5 (Z θ).2 (Ioo (-8) 6 ×ˢ (univ : Set Space3)) ∧
          (∀ x, CarrierCauchyJetEq (Z θ) (E.development θ) (-1,x) (-1,x)) ∧
          ∃ p : Four, ‖p‖ ≤ K * weakScale S ^ 2 ∧ Lab.EndCharge c (Z θ) (-1) p ∧
            ∀ C ≥ 0, (∀ x j (L : List Index), L.length ≤ 4 → L.count 0 ≤ 1 →
              ‖exteriorD4Word L (carrierField (E.development θ) j) (-1,x)‖ ≤
                C * Lab.endRateWeight x ^ (L.length+1)) →
            ∀ t ∈ Icc (-2) 5, Lab.EndCharge c (Z θ) t p := by
  obtain ⟨ε,hε,hConservation⟩ := exists_carrierEndCharge_of_sharp_cauchy c (-2) 5
  obtain ⟨P⟩ := exists_reducedTaylorData c
  obtain ⟨M⟩ := exists_reducedMassTaylor
  obtain ⟨_,_,CZ,B',hB',hWait⟩ := eventually_exists_carrierWholeSpaceGlobalSlab c P M hB
    (ρ := 7) (T := 8) (by norm_num) (by norm_num) hη hηδ hδ
  obtain ⟨K,hK,hCharge⟩ := eventually_CarrierEntranceSlice_ADM_charges_of_graph c hB hB'
  have hDecay : Tendsto (fun S : ℝ => CZ * (S ^ η * (weakScale S)^2)) atTop (𝓝 0) := by
    have hBase := tendsto_weakScale_power (b := η / 2) (by linarith)
    have hSq := (hBase.pow 2).const_mul CZ
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hSq
    apply hSq.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
    rw [mul_pow, ← Real.rpow_mul_natCast hS.le]
    norm_num
  refine ⟨B',hB',2 * K,by positivity,?_⟩
  filter_upwards [hWait,hCharge,hDecay.eventually_lt_const hε,eventually_gt_atTop (1 : ℝ)] with
    S hWait hCharge hSmall hS
  intro Q hSQ hQ d hd
  obtain ⟨a,E,F,A,hAux,hGraph,hF,hGerm,⟨D,hD,hJet⟩,hSlab⟩ := hWait Q hSQ hQ d hd
  let Z (θ : ℝ) := carrierAtPhysicalDates (F θ)
  have hFieldGerm (θ : ℝ) (p : Four) (hp : p ∈ carrierSignedSlab 7) (j : ReducedComponent) :
      carrierField (F θ) j =ᶠ[𝓝 p] carrierField ((A p.2).evolution.development θ) j := by
    obtain ⟨hg,hφ⟩ := hGerm p.2 θ p (carrierConeRegion_own_centre hp)
    filter_upwards [hg,hφ] with q hgq hφq
    cases j with
    | inl ij => exact congrArg (fun g : Tensor => g ij.1 ij.2 - flat4 ij.1 ij.2) hgq
    | inr u => exact hφq
  have hLocal (o : Space3) (θ : ℝ) (j : ReducedComponent) :
      ContDiffOn ℝ 6 ((A o).evolution.configurationField θ j) (carrierSignedSlab 7) := by
    obtain ⟨_,_,h⟩ := (A o).comparison
    exact h.configuration_contDiffOn_six (A o).conjugate (A o).gradient θ j
  let I := Ioo (-8 : ℝ) 6
  let O := I ×ˢ (univ : Set Space3)
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hClosed : Icc (-2 : ℝ) 5 ⊆ I := by intro t ht; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hShift : MapsTo (fun p : Four => p+(1,0)) O (carrierSignedSlab 7) := by
    rintro ⟨t,x⟩ hp
    refine ⟨?_,mem_univ _⟩
    change -7 < t+1 ∧ t+1 < 7
    have ht : t ∈ Ioo (-8 : ℝ) 6 := hp.1
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hZReg (θ : ℝ) (j : ReducedComponent) : ContDiffOn ℝ 5 (carrierField (Z θ) j) O := by
    intro p hp
    exact ((carrierAtPhysicalDates_contDiffAt_of_patches A hGerm hLocal θ j (hShift hp)).of_le
      (show (5 : ℕ∞ω) ≤ 6 by norm_num)).contDiffWithinAt
  have hZMetric (θ : ℝ) (i j : Index) : ContDiffOn ℝ 5 (fun p => (Z θ).1 p i j) O := by
    apply ((hZReg θ (.inl (i,j))).add contDiffOn_const).congr
    intro p _
    exact (sub_add_cancel ((Z θ).1 p i j) (flat4 i j)).symm
  have hZScalar (θ : ℝ) : ContDiffOn ℝ 5 (Z θ).2 O := hZReg θ (.inr ())
  have hZDevelops (θ : ℝ) := hF.physicalDates_developsFrom (by norm_num) θ
  refine ⟨a,E,Z,fun θ => ⟨E.amplitude θ,(E.slice θ).smooth,E.data θ,E.stationary θ,hZDevelops θ⟩,
    hAux,hGraph,Real.rpow_lt_one_of_one_lt_of_neg hS (by linarith),?_⟩
  intro θ
  have hEntrance (x : Space3) := hF.physicalDates_entrance θ x
  let mass := ∫ x, Energy.bulk c (Energy.data (E.amplitude θ)) (Energy.potentials (a θ)) x
  let momentum := fun i => -(∫ x, entranceTranslationDensity c (E.amplitude θ) (a θ) i x)
  obtain ⟨hMass,hMomentum,hSize,hMomSize⟩ := hCharge hd E hGraph θ
  let p : Four := (mass,WithLp.toLp 2 momentum)
  have hInitial : Lab.EndCharge c (Z θ) (-1) p :=
    (hF.physicalDates_endCharge (by norm_num) θ p).mpr ⟨hMass,hMomentum⟩
  refine ⟨globalSlab_carrierAtPhysicalDates (hSlab θ) (by norm_num),hZMetric θ,hZScalar θ,
    hEntrance,p,?_,hInitial,?_⟩
  · simpa only [mul_assoc] using carrierFour_norm_le
      (mul_nonneg hK (sq_nonneg (weakScale S))) hSize hMomSize
  intro C hC hSharp
  apply hConservation (F := Z θ) (I := I) isOpen_Ioo hClosed (hZMetric θ) (hZScalar θ)
    (B := D) (C := C) (τ := -1) (P := p)
  · intro q hq
    let q' := q + ((1,0) : Four)
    have hq' := hShift (show q ∈ O from ⟨hq,mem_univ _⟩)
    have hg := (hGerm q'.2 θ q' (carrierConeRegion_own_centre hq')).1.eq_of_nhds
    change ((F θ).1 q').IsSymm
    rw [hg]
    exact (A q'.2).evolution.development_symmetric (A q'.2).symmetric θ (Ioo_subset_Icc_self hq'.1)
  · intro q hq
    exact (waveGauge_physicalDates (F θ) q).mpr (hF.harmonic θ _ (hShift ⟨hq,mem_univ _⟩))
  · intro q hq
    exact (reduced_carrierAtPhysicalDates c (F θ) q).mpr (hF.reduced θ _ (hShift ⟨hq,mem_univ _⟩))
  · intro q hq
    let q' := q + ((1,0) : Four)
    have hq' := hShift (show q ∈ O from ⟨hq,mem_univ _⟩)
    have he : (fun j => carrierField (Z θ) j q) = fun j => (A q'.2).evolution.configurationField θ j q' := by
      funext j
      rw [← CarrierUncutEvolution.field_development (A q'.2).evolution θ j]
      have hVal : carrierField (Z θ) j q = carrierField (F θ) j q' := by cases j <;> rfl
      rw [hVal]
      exact (hFieldGerm θ q' hq' j).eq_of_nhds
    rw [he]
    exact ((A q'.2).prices.configuration q'.1 (Ioo_subset_Icc_self hq'.1) θ q'.2).trans_lt hSmall
  · exact hD
  · exact hC
  · norm_num
  · intro t ht x j L hL hLen
    have he : carrierField (Z θ) j = fun q => carrierField (F θ) j (((1,0) : Four) + (1 : ℝ) • q) := by
      funext q
      cases j <;> simp [Z,carrierField,carrierAtPhysicalDates,add_comm]
    rw [he,exteriorD4Word_affine _ one_ne_zero,one_pow,one_mul,add_comm,one_smul]
    exact hJet θ _ (hShift ⟨hClosed ht,mem_univ _⟩) j L hL (hLen.trans (by decide))
  · intro x j L hLen hCount
    have hFreg : ContDiffOn ℝ (L.length : ℕ∞ω) (carrierField (Z θ) j) O :=
      (hZReg θ j).of_le (by exact_mod_cast (show L.length ≤ 5 by omega))
    have hEreg : ContDiff ℝ (L.length : ℕ∞ω) (carrierField (E.development θ) j) :=
      (carrierField_smooth (E.slice θ) j).of_le (by exact_mod_cast (show L.length ≤ 44 by omega))
    rw [CarrierCauchyJetEq.endWord hO (fun y => ⟨hClosed (by norm_num),mem_univ y⟩) hEntrance
      hFreg hEreg hCount x]
    exact hSharp x j L hLen hCount
  · exact hInitial

/-- The original stationary Newton graph supplies the weighted entrance
derivatives, so the physical first wait preserves its four-vector on
every date of the laboratory interval. -/
theorem eventually_exists_carrierFirstWait_conserved
    (c : Constants) {B η δ : ℝ} (hB : 0 ≤ B) (hη : 0 < η)
    (hηδ : η < δ) (hδ : δ < 1) :
    ∃ B' ≥ 0, ∃ K ≥ 0, ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q →
      Q ≤ S * Real.log S ^ (1/20 : ℝ) → ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a : ℝ → Aux) (E : CarrierEntranceSlice c Q d a) (Z : ℝ → Development),
        QG.Canonical.solvesCarrier c Q d a Z ∧ auxPrice Q 12 a (B' * weakScale S ^ 2) ∧
        CarrierEntranceGraph Q S B' a ∧ S ^ (-1 + δ) < 1 ∧
        ∀ θ, Lab.GlobalSlab c (Z θ) (Icc (-2) 5) S B' (S ^ (-1 + δ)) ∧
          (∀ i j, ContDiffOn ℝ 5 (fun p => (Z θ).1 p i j) (Ioo (-8) 6 ×ˢ (univ : Set Space3))) ∧
          ContDiffOn ℝ 5 (Z θ).2 (Ioo (-8) 6 ×ˢ (univ : Set Space3)) ∧
          (∀ x, CarrierCauchyJetEq (Z θ) (E.development θ) (-1,x) (-1,x)) ∧
          ∃ p : Four, ‖p‖ ≤ K * weakScale S ^ 2 ∧
            ∀ t ∈ Icc (-2) 5, Lab.EndCharge c (Z θ) t p := by
  obtain ⟨B',hB',K,hK,hWait⟩ := eventually_exists_carrierFirstWait_conserved_of_sharp_entrance c hB hη hηδ hδ
  refine ⟨B',hB',K,hK,?_⟩
  filter_upwards [hWait] with S hWait
  intro Q hSQ hQ d hd
  obtain ⟨a,E,Z,hSolve,hAux,hGraph,hSmall,hWait⟩ := hWait Q hSQ hQ d hd
  refine ⟨a,E,Z,hSolve,hAux,hGraph,hSmall,?_⟩
  intro θ
  obtain ⟨hSlab,hg,hφ,hTrace,p,hSize,_,hConserve⟩ := hWait θ
  refine ⟨hSlab,hg,hφ,hTrace,p,hSize,?_⟩
  obtain ⟨z,hz,_,rfl⟩ := hGraph
  obtain ⟨C,hC,hSharp⟩ := E.sharp_orderFour_cauchy_of_graph hd hz θ
  exact hConserve C hC hSharp

end QG.Scalar.Geometry.AuxiliaryPrice
