import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpacetime
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpatialWords
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierSpatialJetEquation

/-! Five classical derivatives on the actual uncut comparison. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private CarrierJet CarrierJetWord jetConfiguration readJet from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierSpatialJetEquation
open private continuousOn_cylinder_evalMode_joint carrierSpatialCLM_apply
  carrierSpacetime_contDiffOn_of_partials from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpacetimeRegularity
open private hasFDerivAt_evalMode_of_shiftedGradient from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpatialRateJets
open private eLpNorm_weightedCylinder_mono from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGradientConvergence
open private carrier_timeDeriv_of_d4 from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpacetimeThree
open private reducedPrincipal_analyticAt_of_time_ne reducedQuadratic_analyticAt_of_time_ne from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalAccelerationRegularity

private theorem physicalAcceleration_contDiffOn_order (c : Constants) (j : ReducedComponent) (n : ℕ) :
    ContDiffOn ℝ (n : ℕ∞ω) (fun p : PhysicalAccelerationInput => reducedAcceleration c p.1 j p.2.1 p.2.2)
      physicalAccelerationDomain := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have hZ : ContDiffAt ℝ (n : ℕ∞ω) (fun p : PhysicalAccelerationInput => p.1) p := contDiffAt_fst
  have hW (k : ReducedRate) : ContDiffAt ℝ (n : ℕ∞ω) (fun p : PhysicalAccelerationInput => p.2.1 k) p :=
    (ContinuousLinearMap.proj k : (ReducedRate → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp p
      (contDiffAt_fst.comp p contDiffAt_snd)
  have hD (a : Axis) (b : Index) : ContDiffAt ℝ (n : ℕ∞ω) (fun p : PhysicalAccelerationInput => p.2.2 a b) p :=
    (ContinuousLinearMap.proj b : (Index → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp p
      ((ContinuousLinearMap.proj a : (Axis → Index → ℝ) →L[ℝ] (Index → ℝ)).contDiff.contDiffAt.comp p
        (contDiffAt_snd.comp p contDiffAt_snd))
  unfold reducedAcceleration
  apply ContDiffAt.add
  · exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
      (((reducedPrincipal_analyticAt_of_time_ne hp a b).contDiffAt).comp p hZ).mul (hD a b)
  · exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ =>
      (((reducedQuadratic_analyticAt_of_time_ne c hp j i k).contDiffAt).comp p hZ).mul ((hW i).mul (hW k))

private def valueWord (Z : Four → ℝ) (R : Axis → List Axis → Four → ℝ)
    (L : List Axis) : Four → ℝ :=
  L.reverseRecOn (motive := fun _ => Four → ℝ) Z (fun W i _ => R i W)

private theorem valueWord_nil (Z : Four → ℝ) (R : Axis → List Axis → Four → ℝ) :
    valueWord Z R [] = Z := by simp [valueWord]

private theorem valueWord_append (Z : Four → ℝ) (R : Axis → List Axis → Four → ℝ)
    (L : List Axis) (i : Axis) : valueWord Z R (L ++ [i]) = R i L := by simp [valueWord]

private def jetRateValue (z : CarrierJet 1) (k : ReducedRate) : ℝ :=
  z ⟨0,Fin.elim0⟩ (.inr k)

private def jetRateSpace (z : CarrierJet 1) (i : Axis) (k : ReducedRate) : ℝ :=
  z ⟨1,fun _ => i⟩ (.inr k)

private def physicalJetTimeRow (c : Constants) (z : CarrierJet 1) : ReducedState → ℝ :=
  Sum.elim (fun j => jetRateValue z (0,j)) (fun k =>
    Fin.cases
      (reducedAcceleration c (jetConfiguration 1 z) k.2 (jetRateValue z) (fun i b => jetRateSpace z i (b,k.2)))
      (fun i => jetRateSpace z i (0,k.2)) k.1)

private theorem physicalJetTimeRow_contDiffOn (c : Constants) (n : ℕ) :
    ContDiffOn ℝ (n : ℕ∞ω) (physicalJetTimeRow c)
      (jetConfiguration 1 ⁻¹' {z | reducedInverse z 0 0 ≠ 0}) := by
  have hVal (k : ReducedRate) : ContDiff ℝ (n : ℕ∞ω) (fun z => jetRateValue z k) := by
    exact (ContinuousLinearMap.proj (.inr k : ReducedState) : (ReducedState → ℝ) →L[ℝ] ℝ).contDiff.comp
      (ContinuousLinearMap.proj (⟨0,Fin.elim0⟩ : CarrierJetWord 1) :
        CarrierJet 1 →L[ℝ] (ReducedState → ℝ)).contDiff
  have hGrad (i : Axis) (k : ReducedRate) : ContDiff ℝ (n : ℕ∞ω) (fun z => jetRateSpace z i k) := by
    exact (ContinuousLinearMap.proj (.inr k : ReducedState) : (ReducedState → ℝ) →L[ℝ] ℝ).contDiff.comp
      (ContinuousLinearMap.proj (⟨1,fun _ => i⟩ : CarrierJetWord 1) :
        CarrierJet 1 →L[ℝ] (ReducedState → ℝ)).contDiff
  apply contDiffOn_pi.mpr
  intro k
  rcases k with j | ⟨k,j⟩
  · exact (hVal (0,j)).contDiffOn
  · induction k using Fin.cases with
    | succ i => exact (hGrad i (0,j)).contDiffOn
    | zero =>
      let K (z : CarrierJet 1) : PhysicalAccelerationInput :=
        (jetConfiguration 1 z, jetRateValue z, fun i b => jetRateSpace z i (b,j))
      have hZ : ContDiff ℝ (n : ℕ∞ω) (jetConfiguration 1) :=
        contDiff_pi.mpr fun j =>
          (ContinuousLinearMap.proj (.inl j : ReducedState) : (ReducedState → ℝ) →L[ℝ] ℝ).contDiff.comp
            (ContinuousLinearMap.proj (⟨0,Fin.elim0⟩ : CarrierJetWord 1) :
              CarrierJet 1 →L[ℝ] (ReducedState → ℝ)).contDiff
      have hK : ContDiff ℝ (n : ℕ∞ω) K :=
        hZ.prodMk ((contDiff_pi.mpr hVal).prodMk (contDiff_pi.mpr fun i => contDiff_pi.mpr fun b => hGrad i (b,j)))
      have hMap : MapsTo K (jetConfiguration 1 ⁻¹' {z | reducedInverse z 0 0 ≠ 0})
          physicalAccelerationDomain := fun _ hz => hz
      simp only [physicalJetTimeRow, Sum.elim_inr, Fin.cases_zero]
      have hAcc := (physicalAcceleration_contDiffOn_order c j n).comp
        (f := K) hK.contDiffOn hMap
      refine hAcc.congr ?_
      intro z _
      rfl

set_option maxRecDepth 6500 in
set_option maxHeartbeats 14000000 in
/-- A higher Fourier price on the literal cutoff limit gives the
corresponding spacetime regularity. Its undivided equation supplies
the time derivatives from the continuous spatial rate words. -/
theorem CarrierUncutComparison.configuration_contDiffOn_of_weight
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q ρ S B : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
    {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState}
    (hU : CarrierUncutComparison S B U u)
    (ha : ∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j)))
    (hEntrance : ∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity 2 (a j)) l)
    {n : ℕ} (hn : 0 < n) {K : ℝ≥0∞} (hK : K < ⊤)
    (hWeight : ∀ t ∈ Icc (-ρ) ρ, ∀ k : ReducedRate,
      eLpNorm (cylinderWeightedMode (3+n/2) (fun l ξ => U.state t (.inr k) (l,ξ)))
        2 phaseFrequencyMeasure ≤ K)
    (θ : ℝ) (j : ReducedComponent) :
    ContDiffOn ℝ ((n+1 : ℕ) : ℕ∞ω) (U.configurationField θ j)
      (Ioo (-ρ) ρ ×ˢ (univ : Set Space3)) := by
  let I := Ioo (-ρ) ρ
  let O := I ×ˢ (univ : Set Space3)
  have hI : IsOpen I := isOpen_Ioo
  have hO : IsOpen O := hI.prod isOpen_univ
  let Z := U.configurationField θ
  let V (k : ReducedRate) (p : Four) :=
    (evalMode Q (fun l ξ => U.state p.1 (.inr k) (l,ξ)) θ p.2).re
  let W (k : ReducedRate) (i : Axis) (p : Four) :=
    (evalMode Q (fun l ξ => U.gradient p.1 i (.inr k) (l,ξ)) θ p.2).re
  obtain ⟨H,hH,hHigh⟩ := U.state_high
  have hState : ContinuousOn U.state I := by
    apply hU.state_limit.continuousOn
      (hU.reached.mono fun _ hn t ht => (hn.2 t ht).1.flow.continuousAt.continuousWithinAt).frequently
      |>.mono Ioo_subset_Icc_self
  have hRead (k : ReducedRate) := exists_carrierSpatialWordReadout_of_weight (I := I) n
    ((continuous_apply (Sum.inr k : ReducedState)).comp_continuousOn hState)
    hK (fun t ht => hWeight t (Ioo_subset_Icc_self ht) k) Q θ
  choose R hR₀ hRC hSpace using hRead
  have hZ (k : ReducedComponent) : ContDiffOn ℝ 2 (Z k) O :=
    (hU.configuration_contDiffOn_two hEntrance θ k).1
  have hZrate (k : ReducedRate) (p : Four) (hp : p ∈ O) : d4 (Z k.2) k.1 p = V k p :=
    (hU.configuration_contDiffOn_two hEntrance θ k.2).2.1 p hp k.1
  have hVC₁ (k : ReducedRate) : ContDiffOn ℝ 1 (V k) O := by
    refine (((hZ k.2).fderiv_of_isOpen hO (m := 1) (by norm_num)).clm_apply
      (contDiffOn_const (c := unit4 k.1))).congr ?_
    exact fun p hp => (hZrate k p hp).symm
  have hGradEq (k : ReducedRate) (i : Axis) (t : ℝ) (ht : t ∈ I) (x : Space3) :
      R k [i] (t,x) = W k i (t,x) := by
    have hW3 := ((eLpNorm_weightedCylinder_mono 3 5 (by decide) (U.state t (.inr k))).trans
      (hHigh t (Ioo_subset_Icc_self ht) (.inr k))).trans_lt hH
    have hGrad := hasFDerivAt_evalMode_of_shiftedGradient Q θ x (U.state t (.inr k)) hW3
      (fun i => U.gradient t i (.inr k)) (fun i => U.gradient_density t (Ioo_subset_Icc_self ht) i (.inr k))
    have hG : HasLineDerivAt ℝ (fun x => V k (t,x)) (W k i (t,x)) x (axis i) := by
      simpa [V,W,axis,sum_apply] using hGrad.hasLineDerivAt (axis i)
    have hR : HasLineDerivAt ℝ (fun x => V k (t,x)) (R k [i] (t,x)) x (axis i) := by
      simpa [hR₀ k,V,axis,sum_apply] using (hSpace k [] (by simpa using hn) t ht x).hasLineDerivAt (axis i)
    exact hR.unique hG
  let Y (L : List Axis) (p : Four) : ReducedState → ℝ :=
    Sum.elim (fun k => valueWord (Z k) (fun i => R (i.succ,k)) L p) (fun k => R k L p)
  have hY₀ (k : ReducedComponent) (p : Four) : Y [] p (.inl k) = Z k p := by
    change valueWord (Z k) (fun i => R (i.succ,k)) [] p = _
    rw [valueWord_nil]
  have hY₁ (k : ReducedRate) (p : Four) : Y [] p (.inr k) = V k p := congrFun (hR₀ k) p
  have hGerm (k : ReducedComponent) (t : ℝ) (ht : t ∈ I) (x : Space3) :
      HasFDerivAt (fun y => Z k (t,y))
        (∑ i : Axis, R (i.succ,k) [] (t,x) • (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)) x := by
    have hZd : DifferentiableAt ℝ (Z k) (t,x) :=
      ((hZ k).contDiffAt (hO.mem_nhds (show (t,x) ∈ O from ⟨ht,mem_univ x⟩))).differentiableAt
        (by norm_num)
    let w := fderiv ℝ (fun y => Z k (t,y)) x
    have hw : HasFDerivAt (fun y => Z k (t,y)) w x :=
      (hZd.comp x ((differentiableAt_const t).prodMk differentiableAt_id)).hasFDerivAt
    have hAxis (i : Axis) : w (axis i) = R (i.succ,k) [] (t,x) := by
      rw [hR₀]
      exact (hw.hasLineDerivAt (axis i)).unique
        (U.hasLineDerivAt_configuration_readout (Ioo_subset_Icc_self ht) k i θ x (hEntrance i k))
    have he := carrierSpatialCLM_apply w
    simp_rw [hAxis] at he
    rwa [he]
  have hYC (L : List Axis) (hL : L.length ≤ n) : ContinuousOn (Y L) O := by
    apply continuousOn_pi.mpr
    intro b
    rcases b with k | k
    · induction L using List.reverseRecOn with
      | nil => simpa only [Y,Sum.elim_inl,valueWord_nil] using (hZ k).continuousOn
      | append_singleton L i ih =>
        simpa only [Y,Sum.elim_inl,valueWord_append] using hRC (i.succ,k) L
          (by simp only [List.length_append,List.length_singleton] at hL; omega)
    · exact hRC k L (by omega)
  have hYS (L : List Axis) (hL : L.length < n) (t : ℝ) (ht : t ∈ I) (x : Space3) (b : ReducedState) :
      HasFDerivAt (fun y => Y L (t,y) b)
        (∑ i : Axis, Y (i::L) (t,x) b • (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)) x := by
    rcases b with k | k
    · induction L using List.reverseRecOn with
      | nil =>
        have hs (i : Axis) : Y [i] (t,x) (.inl k) = R (i.succ,k) [] (t,x) :=
          congrFun (valueWord_append (Z k) (fun i => R (i.succ,k)) [] i) (t,x)
        simp only [hY₀, hs]
        exact hGerm k t ht x
      | append_singleton L i ih =>
        have hs (a : Axis) : Y (a :: (L ++ [i])) (t,x) (.inl k) = R (i.succ,k) (a::L) (t,x) := by
          change valueWord (Z k) (fun i => R (i.succ,k)) (a :: (L ++ [i])) (t,x) = _
          exact congrFun (valueWord_append (Z k) (fun a => R (a.succ,k)) (a::L) i) (t,x)
        have hv (y : Space3) : Y (L ++ [i]) (t,y) (.inl k) = R (i.succ,k) L (t,y) :=
          congrFun (valueWord_append (Z k) (fun a => R (a.succ,k)) L i) (t,y)
        simpa only [hv] using
          (show HasFDerivAt (fun y => R (i.succ,k) L (t,y))
            (∑ a : Axis, Y (a :: (L ++ [i])) (t,x) (.inl k) •
              (EuclideanSpace.proj a : Space3 →L[ℝ] ℝ)) x from by
            simp only [hs]
            exact hSpace (i.succ,k) L
              (by simp only [List.length_append,List.length_singleton] at hL; omega) t ht x)
    · exact hSpace k L (by omega) t ht x
  have hYTime (t : ℝ) (ht : t ∈ I) (x : Space3) :
      HasDerivAt (fun s => Y [] (s,x)) (physicalJetTimeRow c (readJet Y 1 (t,x))) t := by
    have hPoint : (t,x) ∈ O := ⟨ht,mem_univ x⟩
    have hConf : jetConfiguration 1 (readJet Y 1 (t,x)) = fun j => Z j (t,x) := by
      funext j
      exact hY₀ j (t,x)
    have hValue (k : ReducedRate) : jetRateValue (readJet Y 1 (t,x)) k = V k (t,x) := hY₁ k _
    have hSpaceEq (i : Axis) (k : ReducedRate) : jetRateSpace (readJet Y 1 (t,x)) i k = W k i (t,x) := by
      change R k (List.ofFn (fun _ : Fin 1 => i)) (t,x) = _
      simpa [List.ofFn_succ] using hGradEq k i t ht x
    have hValues : jetRateValue (readJet Y 1 (t,x)) = fun k => V k (t,x) := funext hValue
    apply hasDerivAt_pi.mpr
    intro b
    rcases b with k | ⟨k,b⟩
    · simp only [hY₀,physicalJetTimeRow,Sum.elim_inl,hValue]
      exact U.hasDerivAt_configuration_readout ht k θ x
    · induction k using Fin.cases with
      | zero =>
        simp only [physicalJetTimeRow,Sum.elim_inr,Fin.cases_zero,hConf,hValues,hSpaceEq,hY₁]
        exact U.hasDerivAt_velocity_readout ha ht θ x b
      | succ i =>
        simp only [physicalJetTimeRow,Sum.elim_inr,Fin.cases_succ,hSpaceEq,hY₁]
        have h₁ : d4 (V (i.succ,b)) 0 (t,x) = d4 (d4 (Z b) i.succ) 0 (t,x) := by
          have he : V (i.succ,b) =ᶠ[𝓝 (t,x)] d4 (Z b) i.succ :=
            (show ∀ᶠ p in 𝓝 (t,x), p ∈ O from hO.mem_nhds hPoint).mono
              fun p hp => (hZrate (i.succ,b) p hp).symm
          simp only [d4,he.fderiv_eq (𝕜 := ℝ)]
        have h₂ : d4 (d4 (Z b) 0) i.succ (t,x) = W (0,b) i (t,x) :=
          (hU.configuration_contDiffOn_two hEntrance θ b).2.2 _ hPoint i.succ 0
        have he := h₁.trans ((ADM.d4_comm_at ((hZ b).contDiffAt (hO.mem_nhds hPoint)) i.succ 0).trans h₂)
        have hVdiff : DifferentiableAt ℝ (V (i.succ,b)) (t,x) :=
          ((hVC₁ (i.succ,b)).contDiffAt (hO.mem_nhds hPoint)).differentiableAt one_ne_zero
        exact (carrier_timeDeriv_of_d4 hVdiff).congr_deriv he
  have hChart (t : ℝ) (ht : t ∈ I) (x : Space3) :
      (fun j => Y [] (t,x) (.inl j)) ∈ {z | reducedInverse z 0 0 ≠ 0} := by
    simpa only [mem_ofPred_eq,hY₀,Z,CarrierUncutEvolution.configurationField] using
      (lt_of_le_of_lt (U.inverse_time_neg ha (Ioo_subset_Icc_self ht) θ x) (by norm_num)).ne
  have hOpen : IsOpen {z : ReducedComponent → ℝ | reducedInverse z 0 0 ≠ 0} :=
    isOpen_physicalAccelerationDomain.preimage (continuous_id.prodMk
      (continuous_const (y := (0 : (ReducedRate → ℝ) × (Axis → Index → ℝ)))))
  have hYN := carrier_contDiffOn_of_spatialWords hI ordConnected_Ioo Y n hOpen hChart
    (physicalJetTimeRow c) (physicalJetTimeRow_contDiffOn c) hYC hYS hYTime
  have hVN (k : Index) : ContDiffOn ℝ (n : ℕ∞ω) (V (k,j)) O := by
    simpa only [hY₁] using (contDiffOn_pi.mp hYN) (Sum.inr (k,j) : ReducedState)
  have hFull := carrierSpacetime_contDiffOn_of_partials hI (F := Z j) (R := fun k => V (k,j))
    (n := (n : ℕ∞ω)) (by simp) hVN (fun t ht x => U.hasDerivAt_configuration_readout ht j θ x)
    (fun t ht x => (hGerm j t ht x).differentiableAt)
    (fun t ht x i => U.hasLineDerivAt_configuration_readout (Ioo_subset_Icc_self ht) j i θ x (hEntrance i j))
  exact_mod_cast hFull.1

/-- All ordinary Fourier rate prices on one cutoff limit imply smoothness
on its open slab. The constants may depend on the derivative order. -/
theorem CarrierUncutComparison.configuration_contDiffOn_infty
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q ρ S B : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
    {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState}
    (hU : CarrierUncutComparison S B U u)
    (ha : ∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j)))
    (hEntrance : ∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity 2 (a j)) l)
    (hWeight : ∀ s : ℕ, ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ t ∈ Icc (-ρ) ρ, ∀ k : ReducedRate,
      eLpNorm (cylinderWeightedMode s (fun l ξ => U.state t (.inr k) (l,ξ)))
        2 phaseFrequencyMeasure ≤ K)
    (θ : ℝ) (j : ReducedComponent) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (U.configurationField θ j) (Ioo (-ρ) ρ ×ˢ (univ : Set Space3)) := by
  refine contDiffOn_infty.mpr fun n => ?_
  obtain ⟨K,hK,hPrice⟩ := hWeight (3+(n+1)/2)
  exact (hU.configuration_contDiffOn_of_weight ha hEntrance (n := n+1)
    (by omega) hK hPrice θ j).of_le (by exact_mod_cast (show n ≤ n+1+1 by omega))

/-- The existing ordinary order-ten bound supplies six derivatives on
the original uncut comparison. -/
theorem CarrierUncutComparison.configuration_contDiffOn_six
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q ρ S B : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
    {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState}
    (hU : CarrierUncutComparison S B U u)
    (ha : ∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j)))
    (hEntrance : ∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity 2 (a j)) l)
    (θ : ℝ) (j : ReducedComponent) :
    ContDiffOn ℝ 6 (U.configurationField θ j) (Ioo (-ρ) ρ ×ˢ (univ : Set Space3)) := by
  obtain ⟨K,hK,hWeight⟩ := U.state_high
  simpa using hU.configuration_contDiffOn_of_weight ha hEntrance (n := 5) (by decide)
    hK (fun t ht k => hWeight t ht (.inr k)) θ j

theorem CarrierUncutComparison.configuration_contDiffOn_five
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q ρ S B : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
    {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState}
    (hU : CarrierUncutComparison S B U u)
    (ha : ∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j)))
    (hEntrance : ∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity 2 (a j)) l)
    (θ : ℝ) (j : ReducedComponent) :
    ContDiffOn ℝ 5 (U.configurationField θ j) (Ioo (-ρ) ρ ×ˢ (univ : Set Space3)) :=
  (hU.configuration_contDiffOn_six ha hEntrance θ j).of_le (by norm_num)

end QG.Scalar.Geometry.AuxiliaryPrice
