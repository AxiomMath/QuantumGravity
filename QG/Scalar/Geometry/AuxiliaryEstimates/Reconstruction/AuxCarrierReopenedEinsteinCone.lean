import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedConeConstraints

/-! The reopened cutoff limit satisfies the physical Einstein–scalar equation
on the interior signed cones of the entrance buffer. -/

noncomputable section
open Filter MeasureTheory Matrix Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.Scalar.Geometry.ADM QG.Scalar.Geometry.Gauge QG.Scalar.Fields

open private d4_eventuallyEq_of_germ reduced_of_metric_germ harmonicSource_eventuallyEq_of_metric
  from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutConstraintTrace

set_option maxHeartbeats 5000000 in
/-- The subsidiary equation propagates the reopened entrance gauge on both
time signs. The spatially local reduced solution is used on the comparison
cylinder, and the field equation follows on the open cone region. -/
theorem CarrierReopenedFourierEntrance.einstein_on_cone_of_matchingJet
    {c : Constants} {Q t τ θ : ℝ} {v : CarrierData}
    {Z : ℝ → Development} {a : ℝ → Aux} {B W : ℝ≥0∞}
    (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W)
    (hReg : RegularOfferDensity c (reopenedOfferValues c v (Z θ) t (a θ))
      (reopenedOfferRates c v (Z θ) t (a θ)) (reopenedOfferScalar v (Z θ) t))
    (hConstraints : (fieldsOfOfferDensity c (reopenedOfferValues c v (Z θ) t (a θ))
      (reopenedOfferRates c v (Z θ) t (a θ)) (reopenedOfferScalar v (Z θ) t)).AdmEquations c
      ProperChange.slicePotentials)
    {ρ R : ℝ} {o : Space3} {F : Development} (hρ : 0 < ρ)
    (hMatch : ∀ x ∈ ball o R, CarrierCauchyJetEq F (E.extension θ) (0,x) (τ,x)) :
    let J := Ioo (-ρ) ρ ×ˢ ball o R
    (∀ i j, ContDiffOn ℝ 3 (fun p => F.1 p i j) J) →
    ContDiffOn ℝ 3 F.2 J →
    (∀ p ∈ J, ReducedEinsteinScalar c F.1 F.2 p) →
    (∀ p ∈ J, CarrierADMPrice (F.1 p)) →
    ∀ p ∈ carrierConeRegion ρ R o, waveGauge F.1 p ∧ fieldEq c F.1 F.2 p = 0 := by
  intro J hMetric hScalar hReduced hADM
  let g := F.1
  let φ := F.2
  let h (p : Four) := spatialBlock (g p)
  let N (p : Four) := blockLapse (g p)
  let V (p : Four) := shiftOf (g p)
  let G (p : Four) := assemble (h p) (N p) (V p)
  have hJ : IsOpen J := isOpen_Ioo.prod isOpen_ball
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.mpr hρ, hρ⟩
  have hh (p : Four) (hp : p ∈ J) : (h p).PosDef := (hADM p hp).1
  have hN (p : Four) (hp : p ∈ J) : 0 < N p := (hADM p hp).2.1
  have hG (p : Four) (hp : p ∈ J) : g p = G p := (hADM p hp).2.2.1
  have hGerm (p : Four) (hp : p ∈ J) : g =ᶠ[𝓝 p] G :=
    Filter.mem_of_superset (hJ.mem_nhds hp) fun q hq => hG q hq
  have hGaugeIff (p : Four) (hp : p ∈ J) : waveGauge g p ↔ waveGauge G p :=
    (CarrierCauchyJetEq.of_germs (F := F) (G := (G,φ)) (hGerm p hp) EventuallyEq.rfl).waveGauge_iff
  have hSg (p : Four) (hp : p ∈ J) : (G p).IsSymm :=
    assemble_symm _ _ _ (isHermitian_iff_isSymm.mp (hh p hp).1)
  have hUg (p : Four) (hp : p ∈ J) : IsUnit (G p).det :=
    isUnit_iff_ne_zero.mpr ((hG p hp) ▸ (hADM p hp).2.2.2.1.ne)
  have hMetricG (i j : Index) : ContDiffOn ℝ 3 (fun q => G q i j) J :=
    (hMetric i j).congr fun q hq => congrArg (fun M : Tensor => M i j) (hG q hq).symm
  have hReducedG (p : Four) (hp : p ∈ J) : ReducedEinsteinScalar c G φ p :=
    reduced_of_metric_germ (hGerm p hp) (hReduced p hp)
  obtain ⟨hB, hN₁, hV⟩ := contDiffOn_admBlocks (n := 1)
    (fun i j => (hMetric i j).of_le (by norm_num)) hh hN
  have hGauge₀ (x : Space3) (hx : x ∈ ball o R) : waveGauge G (0,x) :=
    (hGaugeIff (0,x) ⟨h0,hx⟩).mp ((hMatch x hx).waveGauge_iff.mpr (E.wave θ x))
  have hTime₀ (x : Space3) (hx : x ∈ ball o R) (i : Index) :
      d4 (harmonicSource G i) 0 (0,x) = 0 := by
    have hTrace := E.subsidiaryTraces_of_matchingJet_on hReg hConstraints hJ isOpen_ball
      (fun y hy => ⟨h0,hy⟩) (fun j k => (hMetric j k).of_le (by norm_num))
      hReduced hADM hMatch hx i
    exact (d4_eventuallyEq_of_germ (harmonicSource_eventuallyEq_of_metric
      (hGerm (0,x) ⟨h0,hx⟩) i) 0).eq_of_nhds.symm.trans hTrace.2
  have hCone {T σ : ℝ} {x : Space3} (hT : 0 ≤ T) (hσ : σ = 1 ∨ σ = -1)
      (ht : σ * T ∈ Ioo (-ρ) ρ) (hx : dist x o + 5 * (1 + T) < R) :
      waveGauge g (σ * T,x) := by
    let K : Set Four := Icc (min 0 (σ * T + 0)) (max 0 (σ * T + 0)) ×ˢ
      closedBall x (5 * (1 + T))
    have hRadius : 0 ≤ 5 * (1 + T) := by linarith
    have hBall : closedBall x (5 * (1 + T)) ⊆ ball o R := by
      intro y hy
      exact mem_ball.mpr (by linarith [dist_triangle y x o, mem_closedBall.mp hy])
    have hSubset : K ⊆ J := by
      intro q hq
      refine ⟨⟨?_,?_⟩, hBall hq.2⟩
      · exact (lt_min h0.1 (by simpa using ht.1)).trans_le hq.1.1
      · exact hq.1.2.trans_lt (max_lt h0.2 (by simpa using ht.2))
    have hWG := ReducedEinsteinScalar.waveGauge_at_signedCone_of_contDiffOn_three
      (h := h) (N := N) (V := V) (φ := φ) (S := J) (τ := 0) (L := 5) (y := x)
      hJ hh hB hN₁ hV hN (hScalar.of_le (by norm_num)) hT (by norm_num) hσ hSubset
      (fun q hq => (hADM q (hSubset hq)).2.2.2.2) hMetricG hSg hUg hReducedG
      (fun y hy => hGauge₀ y (hBall hy)) (fun y hy => hTime₀ y (hBall hy))
    exact (hGaugeIff (σ * T,x) ⟨ht,hBall (mem_closedBall_self hRadius)⟩).mpr
      (by simpa only [add_zero] using hWG)
  have hGauge (p : Four) (hp : p ∈ carrierConeRegion ρ R o) : waveGauge g p := by
    have ht : p.1 ∈ Ioo (-ρ) ρ := hp.1.1
    have hDist : dist p.2 o + 5 * (1 + |p.1|) < R := hp.2
    rcases le_total 0 p.1 with h | h
    · rw [abs_of_nonneg h] at hDist
      simpa only [one_mul] using hCone (x := p.2) h (Or.inl rfl)
        (by simpa only [one_mul] using ht) hDist
    · rw [abs_of_nonpos h] at hDist
      have he : -1 * (-p.1) = p.1 := by ring
      simpa only [he] using hCone (x := p.2) (neg_nonneg.mpr h)
        (Or.inr rfl) (he.symm ▸ ht) hDist
  intro p hp
  have hpJ : p ∈ J := by
    have hDist : dist p.2 o + 5 * (1 + |p.1|) < R := hp.2
    exact ⟨hp.1.1, mem_ball.mpr (by linarith [abs_nonneg p.1])⟩
  have hNear : ∀ᶠ q in 𝓝 p, q ∈ J := hJ.mem_nhds hpJ
  have hGaugeGerm : ∀ᶠ q in 𝓝 p, waveGauge g q :=
    Filter.mem_of_superset ((isOpen_carrierConeRegion ρ R o).mem_nhds hp) fun q hq => hGauge q hq
  have hg₂ : ContDiffAt ℝ 2 g p := contDiffAt_metric_iff.mpr
    fun i j => ((hMetric i j).contDiffAt (hJ.mem_nhds hpJ)).of_le (by norm_num)
  have hUnit : ∀ᶠ q in 𝓝 p, IsUnit (g q).det :=
    hNear.mono fun q hq => by rw [hG q hq]; exact hUg q hq
  have hSymm : ∀ᶠ q in 𝓝 p, (g q).IsSymm :=
    hNear.mono fun q hq => by rw [hG q hq]; exact hSg q hq
  exact ⟨hGauge p hp, (hReduced p hpJ).fieldEq hg₂ hUnit hSymm hGaugeGerm⟩

set_option maxHeartbeats 5000000 in
/-- Apply the cone patch directly to the localized uncut limit with the
exact Fourier configuration and all rate readouts on its entrance ball. -/
theorem CarrierUncutComparison.reopened_einstein_on_cone
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q t τ θ ρ S B₀ : ℝ} {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux}
    {B W : ℝ≥0∞} (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W)
    {A : ReducedComponent → HarmonicLp 1} {D : ReducedRate → CylinderL2}
    {U : CarrierUncutEvolution c P M Q ρ A D} {u : ℕ → ℝ → CylinderReducedState}
    (hU : CarrierUncutComparison S B₀ U u) (hρ : 0 < ρ)
    (hReal : ∀ j, ModeConjugateSymmetric (sourceDensity 2 (A j)))
    (hSpatial : ∀ (i : Axis) j l, (fun ξ => D (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity 2 (A j)) l)
    {o : Space3} {R : ℝ}
    (hA : ∀ x ∈ ball o R, ∀ j, evalMode Q (sourceDensity 2 (A j)) θ x =
      (carrierField (E.extension θ) j (τ,x) : ℂ))
    (hD : ∀ x ∈ ball o R, ∀ k : ReducedRate, evalMode Q (fun l ξ => D k (l,ξ)) θ x =
      (d4 (carrierField (E.extension θ) k.2) k.1 (τ,x) : ℂ))
    (hReg : RegularOfferDensity c (reopenedOfferValues c v (Z θ) t (a θ))
      (reopenedOfferRates c v (Z θ) t (a θ)) (reopenedOfferScalar v (Z θ) t))
    (hConstraints : (fieldsOfOfferDensity c (reopenedOfferValues c v (Z θ) t (a θ))
      (reopenedOfferRates c v (Z θ) t (a θ)) (reopenedOfferScalar v (Z θ) t)).AdmEquations c
      ProperChange.slicePotentials)
    (hADM : ∀ p ∈ Ioo (-ρ) ρ ×ˢ ball o R, CarrierADMPrice ((U.development θ).1 p)) :
    let F := U.development θ
    (∀ x ∈ ball o R, CarrierCauchyJetEq F (E.extension θ) (0,x) (τ,x)) ∧
    (∀ x ∈ ball o R, ∀ i, harmonicSource F.1 i (0,x) = 0 ∧
      d4 (harmonicSource F.1 i) 0 (0,x) = 0) ∧
    ∀ p ∈ carrierConeRegion ρ R o, waveGauge F.1 p ∧ fieldEq c F.1 F.2 p = 0 := by
  intro F
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.mpr hρ, hρ⟩
  have hField (j : ReducedComponent) : carrierField F j = U.configurationField θ j := by
    funext p
    rcases j with ⟨i,j⟩ | ⟨⟩
    · change flat4 i j + U.configurationField θ (.inl (i,j)) p - flat4 i j = _
      ring
    · rfl
  have hMatch (x : Space3) (hx : x ∈ ball o R) :
      CarrierCauchyJetEq F (E.extension θ) (0,x) (τ,x) := by
    have hRead := U.entrance_readout hρ.le θ x
    refine E.matchingJet_of_readouts (fun j => (congrFun (hField j) _).trans (hRead.1 j))
      (fun k => ?_) (hA x hx) (hD x hx)
    rw [hField]
    have hDerivative := (hU.configuration_contDiffOn_two hSpatial θ k.2).2.1 (0,x) ⟨h0,mem_univ x⟩ k.1
    exact hDerivative.trans (congrArg Complex.re (hRead.2 k))
  obtain ⟨hMetric, hScalar, hReduced⟩ := hU.development_three_reduced hReal hSpatial θ
  have hSubset : Ioo (-ρ) ρ ×ˢ ball o R ⊆ carrierSignedSlab ρ :=
    fun p hp => ⟨hp.1,mem_univ p.2⟩
  have hMetric' (i j : Index) : ContDiffOn ℝ 3 (fun p => F.1 p i j) (Ioo (-ρ) ρ ×ˢ ball o R) :=
    (hMetric i j).mono hSubset
  have hReduced' (p : Four) (hp : p ∈ Ioo (-ρ) ρ ×ˢ ball o R) : ReducedEinsteinScalar c F.1 F.2 p :=
    hReduced p (hSubset hp)
  refine ⟨hMatch, fun x hx i => ?_, E.einstein_on_cone_of_matchingJet hReg hConstraints hρ hMatch
    hMetric' (hScalar.mono hSubset) hReduced' hADM⟩
  exact E.subsidiaryTraces_of_matchingJet_on hReg hConstraints (isOpen_Ioo.prod isOpen_ball)
    isOpen_ball (fun y hy => ⟨h0,hy⟩) (fun j k => (hMetric' j k).of_le (by norm_num))
    hReduced' hADM hMatch hx i

end QG.Scalar.Geometry.AuxiliaryPrice
