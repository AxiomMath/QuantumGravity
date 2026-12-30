import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedConeEntrance

/-! The literal changed ADM constraints supply the missing subsidiary Cauchy trace. -/

noncomputable section
open Filter Matrix Set QG.ScalarModel QG.Canonical
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.Scalar.Geometry.ADM QG.Scalar.Geometry.Gauge

open private d4_eventuallyEq_of_germ reduced_of_metric_germ harmonicSource_eventuallyEq_of_metric
  from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutConstraintTrace

set_option maxHeartbeats 5000000 in
/-- Both lowered harmonic-source traces vanish on the entrance buffer of a
reduced solution with the reopened first jet. The constraints are those of
the literal changed slice, with the canonical slice potentials. -/
theorem CarrierReopenedFourierEntrance.subsidiaryTraces_of_matchingJet_on
    {c : Constants} {Q t τ θ : ℝ} {v : CarrierData}
    {Z : ℝ → Development} {a : ℝ → Aux} {B W : ℝ≥0∞}
    (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W)
    (hReg : RegularOfferDensity c (reopenedOfferValues c v (Z θ) t (a θ))
      (reopenedOfferRates c v (Z θ) t (a θ)) (reopenedOfferScalar v (Z θ) t))
    (hConstraints : (fieldsOfOfferDensity c (reopenedOfferValues c v (Z θ) t (a θ))
      (reopenedOfferRates c v (Z θ) t (a θ)) (reopenedOfferScalar v (Z θ) t)).AdmEquations c
      ProperChange.slicePotentials)
    {F : Development} {J : Set Four} {O : Set Space3} (hJ : IsOpen J) (hO : IsOpen O)
    (hSlice : ∀ x ∈ O, (0,x) ∈ J)
    (hMetric : ∀ i j, ContDiffOn ℝ 2 (fun p => F.1 p i j) J)
    (hReduced : ∀ p ∈ J, ReducedEinsteinScalar c F.1 F.2 p)
    (hADM : ∀ p ∈ J, CarrierADMPrice (F.1 p))
    (hMatch : ∀ x ∈ O, CarrierCauchyJetEq F (E.extension θ) (0,x) (τ,x))
    {x : Space3} (hx : x ∈ O) (i : Index) :
    harmonicSource F.1 i (0,x) = 0 ∧ d4 (harmonicSource F.1 i) 0 (0,x) = 0 := by
  let g := F.1
  let φ := F.2
  let h (p : Four) := spatialBlock (g p)
  let N (p : Four) := blockLapse (g p)
  let V (j : Axis) (p : Four) := shiftOf (g p) j
  let G := admMetric h N V
  let H₁ := reopenedOfferValues c v (Z θ) t (a θ)
  let D₁ := reopenedOfferRates c v (Z θ) t (a θ)
  let φ₁ := reopenedOfferScalar v (Z θ) t
  let z := fieldsOfOfferDensity c H₁ D₁ φ₁
  let P := ProperChange.slicePotentials
  have hh (p : Four) (hp : p ∈ J) : (h p).PosDef := (hADM p hp).1
  have hN (p : Four) (hp : p ∈ J) : 0 < N p := (hADM p hp).2.1
  have hG (p : Four) (hp : p ∈ J) : g p = G p := (hADM p hp).2.2.1
  have hUnit (p : Four) (hp : p ∈ J) : IsUnit (g p).det :=
    isUnit_iff_ne_zero.mpr (hADM p hp).2.2.2.1.ne
  have hSymm (p : Four) (hp : p ∈ J) : (G p).IsSymm :=
    assemble_symm _ _ _ (isHermitian_iff_isSymm.mp (hh p hp).1)
  have hGerm (p : Four) (hp : p ∈ J) : g =ᶠ[𝓝 p] G :=
    Filter.mem_of_superset (hJ.mem_nhds hp) fun q hq => hG q hq
  have hGauge (y : Space3) (hy : y ∈ O) : waveGauge g (0,y) :=
    ((hMatch y hy).waveGauge_iff).mpr (E.wave θ y)
  have hxJ := hSlice x hx
  have hNear : ∀ᶠ y in 𝓝 x, y ∈ O := hO.mem_nhds hx
  constructor
  · have hSymmGerm : ∀ᶠ p in 𝓝 (0,x), (g p).IsSymm :=
      Filter.mem_of_superset (hJ.mem_nhds hxJ) fun p hp => by
        change (g p).IsSymm
        rw [hG p hp]
        exact hSymm p hp
    have hZero : ∀ k, contractedConnection g k (0,x) = 0 := hGauge x hx
    change harmonicSource g i (0,x) = 0
    rw [harmonicSource_eq_lowered (hUnit _ hxJ) hSymmGerm]
    simp only [hZero, mul_zero, Finset.sum_const_zero]
  obtain ⟨_, hNC, hVC⟩ := contDiffOn_admBlocks hMetric hh hN
  have hRegular : RegularADM h N V (0,x) :=
    ⟨fun j k => (hMetric j.succ k.succ).contDiffAt (hJ.mem_nhds hxJ),
      hNC.contDiffAt (hJ.mem_nhds hxJ),
      fun j => (hVC j).contDiffAt (hJ.mem_nhds hxJ),
      Filter.mem_of_superset (hJ.mem_nhds hxJ) fun p hp => ⟨hh p hp, hN p hp⟩⟩
  have hRead (y : Space3) (hy : y ∈ O) :=
    E.constraintSlots_of_matchingJet_on hO hMatch
      (fun r hr j => ((hVC j).contDiffAt (hJ.mem_nhds (hSlice r hr))).differentiableAt two_ne_zero) hy
  have hMetricSlot : z.metric c P = fun y => (H₁ y).metric :=
    fieldsOfOfferDensity_metric c H₁ D₁ φ₁
  have hMomentumSlot : z.momentum c P = fun y => (D₁ y).momentum :=
    fieldsOfOfferDensity_momentum c H₁ D₁ φ₁
  have hH : (fun y => h (0,y)) =ᶠ[𝓝 x] z.metric c P := by
    rw [hMetricSlot]
    exact hNear.mono fun y hy => (hRead y hy).1
  have hPos (y : Space3) : (z.metric c P y).PosDef := by
    rw [hMetricSlot]
    have hHalf : ((1/2 : ℝ) • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul (by norm_num)
    simpa only [sub_add_cancel] using (E.metric_margin θ y).add hHalf
  have hLapse (y : Space3) (hy : y ∈ O) : lapseOf (g (0,y)) = N (0,y) := by
    have hyJ := hSlice y hy
    rw [hG _ hyJ]
    exact Energy.lapseOf_assemble _ _ _ (hh _ hyJ) (hN _ hyJ)
  have hK : ∀ᶠ y in 𝓝 x, ∀ j k : Axis, secondForm h N V (0,y) j k =
      canonicalSecondForm c.gamma (h (0,y)) (z.momentum c P y) j k := by
    filter_upwards [hNear] with y hy
    intro j k
    have hMom : z.momentum c P y = densitized c g (0,y) :=
      (congrFun hMomentumSlot y).trans (hRead y hy).2.1.symm
    rw [hMom]
    exact offerSecondForm_eq_canonical c g (0,y) (hh _ (hSlice y hy)) (hLapse y hy) j k
  have hφ (j : Axis) : d4 φ j.succ (0,x) = partialD z.phi j x := by
    have hReadE := congrArg (fun d : DensityRates => d.scalarGrad j) (E.adm_read θ x).2
    change d4 (E.extension θ).2 j.succ (τ,x) = (D₁ x).scalarGrad j at hReadE
    exact ((hMatch x hx).2.2.2 j.succ).trans (hReadE.trans (hReg.jets.scalar x j).symm)
  have hφn : normalD V φ (0,x) = N (0,x) * (z.pi x / Real.sqrt (h (0,x)).det) := by
    change normalD V φ (0,x) = N (0,x) * ((D₁ x).scalarMomentum / Real.sqrt (h (0,x)).det)
    rw [← (hRead x hx).2.2.2]
    unfold scalarPi
    rw [hLapse x hx]
    change _ = N (0,x) * (Real.sqrt (h (0,x)).det / N (0,x) * _ / Real.sqrt (h (0,x)).det)
    have hVol := (Real.sqrt_pos.mpr (hh _ hxJ).det_pos).ne'
    field_simp [(hN _ hxJ).ne', hVol]
    rfl
  have hSmooth (j k : Index) : ContDiffOn ℝ 2 (fun p => G p j k) J :=
    (hMetric j k).congr fun p hp => congrArg (fun M : Tensor => M j k) (hG p hp).symm
  have hUnitG (p : Four) (hp : p ∈ J) : IsUnit (G p).det := (hG p hp) ▸ hUnit p hp
  have hGaugeG : ∀ᶠ y in 𝓝 x, waveGauge G (0,y) :=
    hNear.mono fun y hy =>
      (CarrierCauchyJetEq.of_germs (F := F) (G := (G,φ))
        (hGerm _ (hSlice y hy)) EventuallyEq.rfl).waveGauge_iff.mp (hGauge y hy)
  have ht := hRegular.harmonicSource_time_zero_of_admEquations_near z P hConstraints hH
    (by rw [hMetricSlot]; exact hReg.metric.of_le (by decide))
    (by rw [hMomentumSlot]; exact hReg.momentum.of_le (by decide))
    (by rw [hMomentumSlot]; exact hReg.momentumSymm) hPos hK hφ hφn hJ hSmooth hSymm hUnitG
    (hNear.mono hSlice) hGaugeG (reduced_of_metric_germ (hGerm _ hxJ) (hReduced _ hxJ)) i
  exact (d4_eventuallyEq_of_germ (harmonicSource_eventuallyEq_of_metric (hGerm _ hxJ) i) 0).eq_of_nhds.trans ht

end QG.Scalar.Geometry.AuxiliaryPrice
