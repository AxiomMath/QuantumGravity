import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilEventCovariance

/-! Passage from conditional sections to the joint Haar–recoil momentum
identity consumed by the literal stationary coefficient synthesis. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Opening Live RecoilSpace RecoilTransform)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalRecoilEventCovariance

open PhysicalStationaryInsertionMomentum
  (residualEvent residualEvent_measurable CoefficientMomentum coefficientMomentum_of_continuation)
open PhysicalPackedCoefficientSynthesis (JointContinuation)
open PhysicalPolygonJointWave (jointClass jointClass_sections)
open QG.Boson (WaveIndex waveMeasure)
open QG.Scalar.Binding
open QG.Scalar.Integration (registeredStationaryCoefficient registeredStationaryPolygon_key_memLp)
open QG.Scalar.Scattering (wave_extensionality)

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c}

/-- Promote the fibrewise statement using joint Cartesian wave
representatives. The argument does not assume measurability of
a representative formed by evaluating the varying operator on a row. -/
theorem joint_selection_of_nested {μ : Measure Mat3} [SFinite μ] {U : Set Space3}
    (hU : MeasurableSet U) {W W' : Mat3 × Four → x.H.E}
    (hW : MemLp W 2 (μ.prod (volume : Measure Four)))
    (hW' : MemLp W' 2 (μ.prod (volume : Measure Four)))
    (h : ∀ᵐ g ∂μ, ∀ᵐ q ∂(volume : Measure Four),
      W' (g,q) = RowMomentum.cut x (residualEvent c U q.2) (W (g,q))) :
    ∀ᵐ q ∂μ.prod (volume : Measure Four),
      W' q = RowMomentum.cut x (residualEvent c U q.2.2) (W q) := by
  let ν := (volume : Measure Four)
  have hSpin (i : WaveIndex) : ∀ᵐ q ∂μ.prod ν, ∀ᵐ k : Shell i.1 ∂volume,
      x.F.wave i.1 (W' q) k i.2 = if Body.momentum c k ∈ residualEvent c U q.2.2 then
        x.F.wave i.1 (W q) k i.2 else 0 := by
    let S := jointClass x.F hW i
    let S' := jointClass x.F hW' i
    let good (q : (Mat3 × Four) × Shell i.1) :=
      S' q = if Body.momentum c q.2 ∈ residualEvent c U q.1.2.2 then S q else 0
    have hEvent : MeasurableSet {q : (Mat3 × Four) × Shell i.1 |
        Body.momentum c q.2 ∈ residualEvent c U q.1.2.2} := by
      change MeasurableSet ((fun q : (Mat3 × Four) × Shell i.1 =>
        (c.hbar / c.length) • (q.1.2.2 + Body.momentum c q.2)) ⁻¹' U)
      exact (show Measurable (fun q : (Mat3 × Four) × Shell i.1 =>
        (c.hbar / c.length) • (q.1.2.2 + Body.momentum c q.2)) by unfold Body.momentum; fun_prop) hU
    have hGood : MeasurableSet {q | good q} := measurableSet_eq_fun
      (Lp.stronglyMeasurable S').measurable
      (Measurable.ite hEvent (Lp.stronglyMeasurable S).measurable measurable_const)
    let E : ((Mat3 × Four) × Shell i.1) ≃ᵐ Mat3 × Four × Shell i.1 :=
      MeasurableEquiv.prodAssoc
    have hJoint := Measure.ae_ae_of_ae_prod
      ((measurePreserving_prodAssoc μ ν (waveMeasure i)).quasiMeasurePreserving.ae
        (p := fun q : Mat3 × Four × Shell i.1 => good (E.symm q))
        (by
          apply (Measure.ae_prod_iff_ae_ae (E.symm.measurable hGood)).mpr
          filter_upwards [h, Measure.ae_ae_of_ae_prod (jointClass_sections x.F hW i),
            Measure.ae_ae_of_ae_prod (jointClass_sections x.F hW' i)] with g hg hws hws'
          have hOuter : MeasurableSet {q : Four × Shell i.1 | good ((g,q.1),q.2)} :=
            (Measurable.prodMk (measurable_const.prodMk measurable_fst) measurable_snd) hGood
          apply (Measure.ae_prod_iff_ae_ae hOuter).mpr
          filter_upwards [hg, hws, hws'] with q hq hw hw'
          have hCut := RowMomentum.cut_wave x (residualEvent_measurable (c := c) hU q.2) i.1
            (W (g,q))
          filter_upwards [hw, hw', hCut] with k hk hk' hc
          change S' ((g,q),k) = if Body.momentum c k ∈ residualEvent c U q.2
            then S ((g,q),k) else 0
          change S ((g,q),k) = _ at hk
          change S' ((g,q),k) = _ at hk'
          rw [hk, hk', hq, hc]
          split_ifs <;> rfl))
    filter_upwards [hJoint, jointClass_sections x.F hW i, jointClass_sections x.F hW' i]
      with q hq hw hw'
    filter_upwards [hq, hw, hw'] with k hk hkw hkw'
    change S' (q,k) = (if Body.momentum c k ∈ residualEvent c U q.2.2 then S (q,k) else 0) at hk
    rwa [hkw, hkw'] at hk
  filter_upwards [ae_all_iff.mpr hSpin] with q hq
  apply wave_extensionality x.F
  intro n
  have hall : ∀ᵐ k : Shell n ∂volume, ∀ σ : Spins n,
      x.F.wave n (W' q) k σ = if Body.momentum c k ∈ residualEvent c U q.2.2 then
        x.F.wave n (W q) k σ else 0 := ae_all_iff.mpr fun σ => hq ⟨n,σ⟩
  filter_upwards [hall, RowMomentum.cut_wave x (residualEvent_measurable (c := c) hU q.2.2) n
    (W q)] with k hk hcut
  funext σ
  rw [hcut, hk]
  split_ifs <;> rfl

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {P : Opening B s} {b : Radius} {p : Body.Calibration b}

/-- The exact same two incidents are compared throughout the original
feed, the coherent body continuation, and the common restoration. -/
theorem transform_selection (G : Feed p P)
    (hJoin : ∀ u : P.join.total.E, StronglyMeasurable (fun t => P.join.mix t u))
    {U : Set Space3} (hU : MeasurableSet U) {v v' : x.H.E} {z : QG.ScalarModel.BH.IdleLaw.Slot}
    (R : JointContinuation G v z) (R' : JointContinuation G v' z)
    (hOld : ∀ i, FourierSelection G.recoil ((fun q : Space3 => (c.hbar / c.length) • q) ⁻¹' U)
      (G.precut.apply (G.old i v)) (G.precut.apply (G.old i v'))) (a : PartnerFrame.Signs) :
    ∀ᵐ q ∂P.frame.μ.prod (volume : Measure Four),
      R'.transform a q = RowMomentum.cut x (residualEvent c U q.2.2) (R.transform a q) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  exact joint_selection_of_nested hU (R.square a) (R'.square a)
    (nested_transform_selection G hJoin hU R R' hOld a)

/-- The original old incidence comparison gives the packed stationary
coefficient identity needed for total ordinary momentum covariance. -/
theorem stationaryCoefficient_selection (A : PhysicalStationaryOpening.Family B)
    (key : Live B) (G : Feed p (A.table.atKey key))
    (hJoin : ∀ u : (A.table.atKey key).join.total.E,
      StronglyMeasurable (fun t => (A.table.atKey key).join.mix t u))
    {U : Set Space3} (hU : MeasurableSet U) {v v' : x.H.E} {z : QG.ScalarModel.BH.IdleLaw.Slot}
    (R : JointContinuation G v z) (R' : JointContinuation G v' z)
    (hOld : ∀ i, FourierSelection G.recoil ((fun q : Space3 => (c.hbar / c.length) • q) ⁻¹' U)
      (G.precut.apply (G.old i v)) (G.precut.apply (G.old i v'))) :
    CoefficientMomentum U (registeredStationaryCoefficient A key G z v)
      (registeredStationaryCoefficient A key G z v') :=
  coefficientMomentum_of_continuation A key G R R' (registeredStationaryPolygon_key_memLp A key)
    (transform_selection G hJoin hU R R' hOld)

end QG.Scalar.Microscopic.PhysicalRecoilEventCovariance
