import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferPhysicalRates
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferGaugeDerivative
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFourierReceiver

/-! Read gauge derivatives on a regular solution realizing the given
offer slice. -/

noncomputable section
open Filter Set Matrix QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry
open scoped Topology ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open ADM
open private offerDensityRegularOn from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferSlice
open private fieldEq_of_metric_germ from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferConstraintProjection
open private traceAdjust_smul from QG.Scalar.Geometry.Spacetime.HarmonicEinstein
open private fieldEq_physicalDates from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalDates

set_option maxRecDepth 4500
set_option maxHeartbeats 2500000

theorem offerDevelopment_gaugeDeriv {c : Constants} {Z : Development} {J : Set ScalarModel.Four}
    {t : ℝ} (hJ : IsOpen J)
    (hg : ∀ i j, ContDiffOn ℝ 3 (fun p => Z.1 p i j) J)
    (hφ : ContDiffOn ℝ 3 Z.2 J)
    (hADM : ∀ p ∈ J, CarrierADMPrice (Z.1 p))
    (hx : ∀ x : Space3, (t,x) ∈ J) (hField : ∀ x : Space3, fieldEq c Z.1 Z.2 (t,x) = 0) :
    let X := offerGenerator c (fun x => offerDensityValues Z (t,x))
      (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x))
    ∀ x, HasDerivAt (fun s => gaugeData c Z.1 (s,x))
      ((X x).momentum.trace, WithLp.toLp 2 fun i =>
        ∑ j, partialD (fun y => traceFree (X y).metric i j) j x) t := by
  let h (p : ScalarModel.Four) := spatialBlock (Z.1 p)
  let N (p : ScalarModel.Four) := blockLapse (Z.1 p)
  let V (j : Axis) (p : ScalarModel.Four) := shiftOf (Z.1 p) j
  let P := densitized c Z.1
  let K := admMetric h N V
  let z := fieldsOfOfferDensity c (fun x => offerDensityValues Z (t,x))
    (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x))
  have hPos (p : ScalarModel.Four) (hp : p ∈ J) : (h p).PosDef := (hADM p hp).1
  have hN (p : ScalarModel.Four) (hp : p ∈ J) : 0 < N p := (hADM p hp).2.1
  have hEq (p : ScalarModel.Four) (hp : p ∈ J) : Z.1 p = K p := (hADM p hp).2.2.1
  have hLapse (p : ScalarModel.Four) (hp : p ∈ J) : lapseOf (Z.1 p) = N p := by
    rw [hEq p hp]
    exact QG.Canonical.Energy.lapseOf_assemble _ _ _ (hPos p hp) (hN p hp)
  obtain ⟨_,hNC,hVC⟩ := contDiffOn_admBlocks hg hPos hN
  obtain ⟨hLC,_,hPC,_,hPS⟩ := offerDensityRegularOn (c := c) hJ hg hφ hADM
  have hn (x : Space3) := hJ.mem_nhds (hx x)
  have hG (x : Space3) (i j : Axis) : ContDiffAt ℝ 2 (fun q => Z.1 q i.succ j.succ) (t,x) :=
    ((hg i.succ j.succ).contDiffAt (hn x)).of_le (by decide)
  have H (x : Space3) : RegularADM h N V (t,x) :=
    ⟨hG x, (hNC.contDiffAt (hn x)).of_le (by decide),
      fun j => ((hVC j).contDiffAt (hn x)).of_le (by decide),
      Filter.mem_of_superset (hn x) fun p hp => ⟨hPos p hp,hN p hp⟩⟩
  have hh : (fun y => h (t,y)) = z.metric c ⟨0,0⟩ :=
    (fieldsOfOfferDensity_metric c (fun x => offerDensityValues Z (t,x))
      (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x))).symm
  have hP : (fun y => P (t,y)) = z.momentum c ⟨0,0⟩ :=
    (fieldsOfOfferDensity_momentum c (fun x => offerDensityValues Z (t,x))
      (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x))).symm
  have hj := offerDensitySpatialJets (c := c) (Z := Z) (t := t)
    (fun x i j => ((hg i j).contDiffAt (hn x)).differentiableAt (by decide))
    (fun x => (hφ.contDiffAt (hn x)).differentiableAt (by decide))
    (fun x => (hLC.contDiffAt (hn x)).differentiableAt (by decide))
    (fun x i => ((hVC i).contDiffAt (hn x)).differentiableAt (by decide))
  have hScalar (x : Space3) (i : Axis) : d4 Z.2 i.succ (t,x) = partialD z.phi i x :=
    (hj.scalar x i).symm
  have hScalarNormal (x : Space3) :
      normalD V Z.2 (t,x) = N (t,x) * (z.pi x / Real.sqrt (h (t,x)).det) := by
    change normalD V Z.2 (t,x) = N (t,x) * (scalarPi Z (t,x) / Real.sqrt (h (t,x)).det)
    unfold scalarPi
    rw [hLapse _ (hx x)]
    change _ = N (t,x) * (Real.sqrt (h (t,x)).det / N (t,x) * _ / Real.sqrt (h (t,x)).det)
    field_simp [(hN _ (hx x)).ne', (Real.sqrt_pos.mpr (hPos _ (hx x)).det_pos).ne']
    rfl
  have hK (x : Space3) (i j : Axis) : (fun q => secondForm h N V q i j) =ᶠ[𝓝 (t,x)]
      (fun q => canonicalSecondForm c.gamma (h q) (P q) i j) :=
    Filter.mem_of_superset (hn x) fun q hq => offerSecondForm_eq_canonical c Z.1 q
      (hPos q hq) (hLapse q hq) i j
  have hEin (x : Space3) : ein K (t,x) = (c.gamma / 2) • ScalarModel.stress K Z.2 (t,x) := by
    have hGerm : Z.1 =ᶠ[𝓝 (t,x)] K := Filter.mem_of_superset (hn x) hEq
    have hFieldK : fieldEq c K Z.2 (t,x) = 0 :=
      (fieldEq_of_metric_germ c hGerm).symm.trans (hField x)
    have hRic := (Gauge.ricci_eq_scalarDyad_of_fieldEq (H x).metric_unit
      (H x).symmetry.self_of_nhds hFieldK).1
    change traceAdjust (K (t,x)) (ScalarModel.ricci K (t,x)) =
      (c.gamma / 2) • traceAdjust (K (t,x)) (scalarDyad Z.2 (t,x))
    rw [hRic, traceAdjust_smul]
  let X := generator c z ⟨0,0⟩ (fun y => N (t,y)) (fun k y => V k (t,y))
  have hX : offerGenerator c (fun x => offerDensityValues Z (t,x))
      (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x)) = X := by
    have hOfferN : (1 + (multipliersOfOfferDensity (fun x => offerDensityValues Z (t,x))).u) =
        fun y => N (t,y) := by
      funext y
      change 1 + (lapseOf (Z.1 (t,y)) - 1) = _
      rw [hLapse _ (hx y)]
      ring
    unfold offerGenerator
    dsimp only
    rw [hOfferN]
    rfl
  dsimp only
  rw [hX]
  have hMetric (x : Space3) (i j : Axis) :
      d4 (fun q => Z.1 q i.succ j.succ) 0 (t,x) = (X x).metric i j :=
    (H x).metric_time_eq_generator c z ⟨0,0⟩ hh (fun i j => by
      rw [← congrFun hP x]
      exact (hK x i j).eq_of_nhds) i j
  have hMom (x : Space3) (i j : Axis) :
      HasDerivAt (fun s => densitized c Z.1 (s,x) i j) ((X x).momentum i j) t :=
    (H x).momentum_time_eq_generator c z ⟨0,0⟩ hh hP
      (fun i j => ((hPC i j).contDiffAt (hn x)).differentiableAt two_ne_zero)
      (hPS _ (hx x)) (hK x) (hScalar x) (hScalarNormal x) (hEin x) i j
  have hSymm (x : Space3) : (X x).metric.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    have he : (fun q => Z.1 q j.succ i.succ) =ᶠ[𝓝 (t,x)] fun q => Z.1 q i.succ j.succ :=
      Filter.mem_of_superset (hn x) fun q hq =>
        (Matrix.isHermitian_iff_isSymm.mp (hPos q hq).1).apply i j
    rw [← hMetric x j i, ← hMetric x i j]
    exact congrArg (fun L => L (unit4 0)) (he.fderiv_eq (𝕜 := ℝ))
  exact gaugeData_hasDerivAt_of_rates hG hMetric hMom hSymm

/-- Compare the physical gauge derivatives on the actual first wait and a
regular second wait realizing the prescribed reopening at the same date. -/
theorem reopenedOffer_gaugeDeriv_eq {c : Constants} {v : CarrierData} {ρ t : ℝ}
    {E G : ℝ → Development} {F : Development} {J : Set ScalarModel.Four} {a : Aux}
    (hG : CarrierWholeSpaceSlab c ρ E G) (ht : t + 1 ∈ Ioo (-ρ) ρ) (θ : ℝ)
    (hJ : IsOpen J) (hg : ∀ i j, ContDiffOn ℝ 3 (fun p => F.1 p i j) J)
    (hφ : ContDiffOn ℝ 3 F.2 J) (hADM : ∀ p ∈ J, CarrierADMPrice (F.1 p))
    (hx : ∀ x : Space3, (t,x) ∈ J) (hField : ∀ x : Space3, fieldEq c F.1 F.2 (t,x) = 0) :
    let Z := carrierCanonicalDevelopment (G θ)
    (∀ x, offerDensityValues F (t,x) = reopenedOfferValues c v Z t a x) →
    (∀ x, offerDensityRates c F (t,x) = reopenedOfferRates c v Z t a x) →
    (∀ x, F.2 (t,x) = Z.2 (t,x) + v.q sc 0 x) →
    OfferGeneratorGaugeRatesEqual
      (offerGenerator c (fun x => offerDensityValues Z (t,x))
        (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x)))
      (offerGenerator c (reopenedOfferValues c v Z t a) (reopenedOfferRates c v Z t a)
        (fun x => Z.2 (t,x) + v.q sc 0 x)) →
    ∀ x, deriv (fun s => gaugeData c F.1 (s,x)) t = deriv (fun s => gaugeData c Z.1 (s,x)) t := by
  let r : ScalarModel.Four → ScalarModel.Four := fun p => (p.1 + 1,p.2)
  let I := r ⁻¹' carrierSignedSlab ρ
  let Z := carrierCanonicalDevelopment (G θ)
  dsimp only
  intro hValues hRates hScalar hGauge
  have hShift : ContDiff ℝ 3 r := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hI : IsOpen I := (isOpen_carrierSignedSlab ρ).preimage hShift.continuous
  have hOldMetric (i j : Index) : ContDiffOn ℝ 3 (fun p => Z.1 p i j) I :=
    (hG.metric_three θ i j).comp hShift.contDiffOn (mapsTo_preimage ..)
  have hOldScalar : ContDiffOn ℝ 3 Z.2 I :=
    (hG.scalar_three θ).comp hShift.contDiffOn (mapsTo_preimage ..)
  have hOldADM (p : ScalarModel.Four) (hp : p ∈ I) : CarrierADMPrice (Z.1 p) := hG.adm θ (r p) hp
  have hOldSlice (x : Space3) : (t,x) ∈ I := ⟨ht,mem_univ x⟩
  have hOldField (x : Space3) : fieldEq c Z.1 Z.2 (t,x) = 0 := by
    have hDate : Z = carrierAtPhysicalDates (G θ) := by
      apply Prod.ext <;> funext p <;> simp [Z, carrierCanonicalDevelopment, carrierAtPhysicalDates, Prod.add_def]
    rw [hDate, fieldEq_physicalDates]
    have he : ((t,x) : ScalarModel.Four) + (1,0) = (t+1,x) := by ext <;> simp
    rw [he]
    exact hG.equation θ (t+1,x) ⟨ht,mem_univ x⟩
  have hOld := offerDevelopment_gaugeDeriv hI hOldMetric hOldScalar hOldADM hOldSlice hOldField
  have hNew := offerDevelopment_gaugeDeriv hJ hg hφ hADM hx hField
  dsimp only at hNew
  rw [funext hValues, funext hRates, funext hScalar] at hNew
  exact gaugeData_deriv_eq_of_generatorGaugeRates hGauge hOld hNew

theorem reopenedOffer_gaugeData_eq {c : Constants} {S ξ t : ℝ} {v : CarrierData}
    {Z F : Development} {a : Aux} (hv : RestartInput S ξ v)
    (hZ : ∀ (x : Space3) (i j : Axis), DifferentiableAt ℝ (fun p => Z.1 p i.succ j.succ) (t,x))
    (hF : ∀ (x : Space3) (i j : Axis), DifferentiableAt ℝ (fun p => F.1 p i.succ j.succ) (t,x))
    (hOld : MatSmooth 1 (fun x => (offerDensityValues Z (t,x)).metric))
    (hNew : MatSmooth 1 (fun x => (reopenedOfferValues c v Z t a x).metric))
    (hValues : ∀ x, offerDensityValues F (t,x) = reopenedOfferValues c v Z t a x)
    (hRates : ∀ x, offerDensityRates c F (t,x) = reopenedOfferRates c v Z t a x) :
    ∀ x, gaugeData c F.1 (t,x) = gaugeData c Z.1 (t,x) := by
  let m₀ (x : Space3) := spatialBlock (Z.1 (t,x))
  let m₁ (x : Space3) := spatialBlock (F.1 (t,x))
  let p₀ (x : Space3) := densitized c Z.1 (t,x)
  let p₁ (x : Space3) := densitized c F.1 (t,x)
  have hm : m₁ = fun x => (reopenedOfferValues c v Z t a x).metric :=
    funext fun x => congrArg DensityValues.metric (hValues x)
  have hmDiff (x : Space3) (i j : Axis) :
      m₁ x i j - m₀ x i j = a.1.1 x * kr i j + c.kappa * v.q (tt i j) 0 x := by
    rw [hm]
    simp only [m₀, offerDensityValues, reopenedOfferValues, DensityValues.shiftBy, restartFreeValueIncrement,
      valuesOfJet, auxiliaryJetAt, auxiliaryJet, auxiliarySlot, Matrix.add_apply,
      Matrix.of_apply, one_smul]
    ring
  have hpDiff (x : Space3) (i j : Axis) :
      p₁ x i j - p₀ x i j = c.kappa⁻¹ * v.p (tt i j) 0 x + longitudinalAt a.1.2 x i j := by
    have he := congrArg (fun D : DensityRates => D.momentum i j) (hRates x)
    change p₁ x i j = _ at he
    rw [he]
    simp only [reopenedOfferRates, DensityRates.shiftBy, restartFreeRateIncrement,
      ratesOfJet, auxiliaryJetAt, auxiliaryJet, auxiliarySlot, Matrix.add_apply,
      Matrix.of_apply, one_smul, p₀, offerDensityRates, longitudinalAt, longitudinal, divergence]
    ring
  obtain ⟨hTrace,hDivergence⟩ := reopenedGaugeValues_of_sliceChanges c hv m₁ m₀ p₁ p₀
    a.1.1 a.1.2 (hm.symm ▸ hNew) hOld hmDiff hpDiff
  intro x
  rw [gaugeData_eq_sliceReadout c hF x, gaugeData_eq_sliceReadout c hZ x]
  exact Prod.ext (hTrace x) (congrArg (WithLp.toLp 2) (funext fun i => hDivergence i x))

/-- The physical second solution realizes the canonical change once its
first jet agrees with the prescribed harmonic entrance. -/
theorem CarrierReopenedFourierEntrance.reopened_of_matchingJet
    {c : Constants} {S Q ξ ρ t τ θ : ℝ} {v : CarrierData}
    {L G : ℝ → Development} {a : ℝ → Aux} {B W : ℝ≥0∞}
    {F : Development} {J : Set ScalarModel.Four}
    (E : CarrierReopenedFourierEntrance c Q t τ v
      (fun φ => carrierCanonicalDevelopment (G φ)) a B W)
    (hG : CarrierWholeSpaceSlab c ρ L G) (ht : t+1 ∈ Ioo (-ρ) ρ)
    (hv : RestartInput S ξ v)
    (hJ : IsOpen J) (hg : ∀ i j, ContDiffOn ℝ 3 (fun p => F.1 p i j) J)
    (hφ : ContDiffOn ℝ 3 F.2 J) (hADM : ∀ p ∈ J, CarrierADMPrice (F.1 p))
    (hx : ∀ x : Space3, (t,x) ∈ J) (hField : ∀ x : Space3, fieldEq c F.1 F.2 (t,x) = 0)
    (hMatch : ∀ x, CarrierCauchyJetEq F (E.extension θ) (t,x) (τ,x))
    (hReg : RegularOfferDensity c
      (reopenedOfferValues c v (carrierCanonicalDevelopment (G θ)) t (a θ))
      (reopenedOfferRates c v (carrierCanonicalDevelopment (G θ)) t (a θ))
      (reopenedOfferScalar v (carrierCanonicalDevelopment (G θ)) t))
    (hGauge : let Z := carrierCanonicalDevelopment (G θ)
      OfferGeneratorGaugeRatesEqual
        (offerGenerator c (fun x => offerDensityValues Z (t,x))
          (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x)))
        (offerGenerator c (reopenedOfferValues c v Z t (a θ))
          (reopenedOfferRates c v Z t (a θ)) (reopenedOfferScalar v Z t))) :
    Reopened c v (carrierCanonicalDevelopment (G θ)) F t (a θ) := by
  have hDiff (x : Space3) (i j : Index) : ContDiffAt ℝ 1 (fun p => F.1 p i j) (t,x) :=
    ((hg i j).contDiffAt (hJ.mem_nhds (hx x))).of_le (by decide)
  have hNew (x : Space3) := E.adm_read_of_matchingJet hReg hDiff hMatch x
  have hValues (x : Space3) := (hNew x).1
  have hRates (x : Space3) := (hNew x).2
  have hScalar := ((E.jet θ).of_matchingJet hMatch).scalar
  have hOld := carrierWholeSpace_oldOfferDensity_regular hG ht θ
  let Z := carrierCanonicalDevelopment (G θ)
  have hOldDiff (x : Space3) (i j : Axis) :
      DifferentiableAt ℝ (fun p => Z.1 p i.succ j.succ) (t,x) := by
    let f : ScalarModel.Four → ScalarModel.Four := fun p => (p.1+1,p.2)
    have hf : ContDiff ℝ 3 f := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
    have hp : f (t,x) ∈ carrierSignedSlab ρ := ⟨ht,mem_univ _⟩
    have hd := ((hG.metric_three θ i.succ j.succ).contDiffAt
      ((isOpen_carrierSignedSlab ρ).mem_nhds hp)).differentiableAt (by decide)
    exact hd.comp (t,x) (hf.contDiffAt.differentiableAt (by decide))
  have hGaugeValue := reopenedOffer_gaugeData_eq hv hOldDiff
    (fun x i j => (hDiff x i.succ j.succ).differentiableAt (by decide))
    (hOld.metric.of_le (by decide)) (hReg.metric.of_le (by decide)) hValues hRates
  have hGaugeTime := reopenedOffer_gaugeDeriv_eq hG ht θ hJ hg hφ hADM hx hField
    hValues hRates hScalar hGauge
  exact reopened_of_offerDensity c v Z F t (a θ) hScalar hValues hRates hGaugeValue hGaugeTime

end QG.Scalar.Geometry.AuxiliaryPrice
