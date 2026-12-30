import QG.Scalar.BlackHoles.Evaporation.Observations.BalanceEmptyPrice
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedFocusedRange
import QG.Scalar.BlackHoles.Binding.MovingFibres.HardLargeCarrier
import QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents

/-! Pull back the total-energy and clock event through the ordered polygon insertion. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson
open QG.ScalarModel.BH.IdleLaw (clockParticles carrierE carrierP)
open QG.Canonical.BH.IdleLaw (Opening Live detector polygonMeasure)
open QG.Canonical.PolygonView
open scoped Classical

namespace QG.Scalar.Evaporation

open QG.Scalar.Microscopic.PhysicalPolygonRead
  (Coefficients Embedding Insertion IsOccupied OrderedCoordinates OrderedEq
    baseCharge baseCharge_measurable carrierCharge chart_charge_of_indices chart_factor_pos
    chart_pull_ae coordinatesOnly ordered_sampling orderedWave orderedMomentumEq_of_rows rowCharge)
open QG.Scalar.Microscopic.PhysicalOrderedFocusedRange (Fibre)
open QG.Scalar.Microscopic.PhysicalPolygonResidualSupport (ClockFree)
open private baseProjection_qmp from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRead
open private total_div_mass from QG.Scalar.BlackHoles.Evaporation.Observations.BalanceEmptyPrice
open private jointEvent_compl from QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents

set_option autoImplicit false

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot
local notation "Base" => QG.Scalar.Microscopic.PhysicalPolygonRead.Base

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {s : QG.ScalarModel.BH.IdleLaw.Setting} {P : Opening B s}

/-- In ordinary energy units the carrier contributes the row energy times
the original mass unit, and the residual Fock energy is unchanged. -/
def residualTotalClockEvent (c : Constants) (S : Set (ℝ × Four)) (q : Base) : Set ℝ :=
  {e | (c.mass * q.2.2.1 + e, baseCharge q) ∈ S}

theorem residualTotalClockEvent_measurable {S : Set (ℝ × Four)} (hS : MeasurableSet S) (q : Base) :
    MeasurableSet (residualTotalClockEvent c S q) :=
  hS.preimage (((measurable_const (a := c.mass * q.2.2.1)).add measurable_id).prodMk measurable_const)

/-- The residual part of the event is the actual Fock energy projection
taken in the section of the joint event over the original row. -/
def residualTotalClockRow (x : Realized c) (S : Set (ℝ × Four)) (U : Base → x.H.E)
    (q : Base) : x.H.E :=
  x.F.energy.P (residualTotalClockEvent c S q) (U q)

private theorem residualSpectralSection_aestronglyMeasurable {μ : Measure Base}
    {U : Base → x.H.E} (hU : AEStronglyMeasurable U μ) {D : Set (Base × ℝ)}
    (hD : MeasurableSet D) :
    AEStronglyMeasurable (fun q => x.F.energy.P (Prod.mk q ⁻¹' D) (U q)) μ := by
  let A := x.F.energy
  have hEmpty : ∀ v : x.H.E, A.P ∅ v = 0 := fun v =>
    (QG.Recognition.lawZero A MeasurableSet.empty v).mp measure_empty
  change AEStronglyMeasurable (fun q => A.P (Prod.mk q ⁻¹' D) (U q)) μ
  induction D, hD using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty =>
    simpa only [preimage_empty, hEmpty] using
      (aestronglyMeasurable_const (b := (0 : x.H.E)) (μ := μ))
  | basic D hD =>
    obtain ⟨U₁, h₁, U₂, _, rfl⟩ := hD
    have he (q : Base) : A.P (Prod.mk q ⁻¹' (U₁ ×ˢ U₂)) (U q) =
        U₁.indicator (fun p => A.P U₂ (U p)) q := by
      rw [Set.mk_preimage_prod_right_eq_if]
      by_cases hq : q ∈ U₁
      · rw [ite_eq_left hq, indicator_of_mem hq]
      · rw [ite_eq_right hq, hEmpty, indicator_of_notMem hq]
    simpa only [he] using
      (((A.P U₂).continuous.comp_aestronglyMeasurable hU).indicator h₁)
  | compl D hD ih =>
    have he (q : Base) : A.P (Prod.mk q ⁻¹' Dᶜ) (U q) =
        U q - A.P (Prod.mk q ⁻¹' D) (U q) := by
      rw [preimage_compl, jointEvent_compl A (measurable_prodMk_left hD),
        sub_apply, one_apply_eq_self]
    simp_rw [he]
    exact hU.sub ih
  | iUnion D hdisj hD ih =>
    apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ℕ))
      (f := fun I q => ∑ n ∈ I, A.P (Prod.mk q ⁻¹' D n) (U q))
    · intro I
      have he : (∑ n ∈ I, fun q => A.P (Prod.mk q ⁻¹' D n) (U q)) =
          (fun q => ∑ n ∈ I, A.P (Prod.mk q ⁻¹' D n) (U q)) := by
        funext q
        rw [Finset.sum_apply]
      rw [← he]
      exact Finset.aestronglyMeasurable_sum I fun n _ => ih n
    · apply ae_of_all
      intro q
      rw [preimage_iUnion]
      exact A.add (fun n => Prod.mk q ⁻¹' D n) (fun n => measurable_prodMk_left (hD n))
        (hdisj.mono fun _ _ => Disjoint.preimage _) (U q)

private theorem residualTotalClockRow_memLp {S : Set (ℝ × Four)} (hS : MeasurableSet S)
    (U : Coefficients P) :
    MemLp (residualTotalClockRow x S U) 2 (polygonMeasure P.frame.μ) := by
  have hm : Measurable (fun y : Base × ℝ =>
      (c.mass * y.1.2.2.1 + y.2, baseCharge y.1)) :=
    (((measurable_const (a := c.mass)).mul measurable_fst.snd.snd.fst).add measurable_snd).prodMk
      (baseCharge_measurable.comp measurable_fst)
  have hae := residualSpectralSection_aestronglyMeasurable (Lp.aestronglyMeasurable U) (hS.preimage hm)
  refine (Lp.memLp U).of_le hae ?_
  apply ae_of_all
  intro q
  let A := x.F.energy
  let : IsFiniteMeasure (A.law (U q)) := A.finite (U q)
  have hBound : (A.law (U q)).real (residualTotalClockEvent c S q) ≤ (A.law (U q)).real univ :=
    measureReal_mono (subset_univ _)
  rw [A.mass _ _ (residualTotalClockEvent_measurable (c := c) hS q),
    A.mass _ _ MeasurableSet.univ, A.unit, one_apply_eq_self] at hBound
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hBound

/-- The masked coefficient belongs to the original polygon L² space. -/
def residualTotalClockCoefficient {S : Set (ℝ × Four)} (hS : MeasurableSet S)
    (U : Coefficients P) : Coefficients P :=
  (residualTotalClockRow_memLp hS U).toLp _

theorem residualTotalClockCoefficient_ae {S : Set (ℝ × Four)} (hS : MeasurableSet S)
    (U : Coefficients P) :
    ⇑(residualTotalClockCoefficient hS U) =ᵐ[polygonMeasure P.frame.μ] residualTotalClockRow x S U :=
  (residualTotalClockRow_memLp hS U).coeFn_toLp

private theorem residualEnergy_wave {V : Set ℝ} (hV : MeasurableSet V) (v : x.H.E) (n : ℕ) :
    ∀ᵐ k : Shell n ∂volume, ∀ j,
      x.F.wave n (x.F.energy.P V v) k j =
        if (freeTotal c.hbar k).1 ∈ V then x.F.wave n v k j else 0 := by
  rw [x.F.totalEnergy V hV]
  filter_upwards [x.F.particles _ (measurable_fst hV) n v] with k hk j
  by_cases hm : (freeTotal c.hbar k).1 ∈ V
  · simpa only [mem_preimage, hm, ite_true] using congrFun hk j
  · simpa only [mem_preimage, hm, ite_false, Pi.zero_apply] using congrFun hk j

private theorem insert_totalEnergy {odd : Bool} {a : Row} (ha : a ∈ P.polygonChart.domain odd)
    {n : ℕ} (k : Shell n) :
    (freeTotal c.hbar (insertMomenta c odd (P.polygonChart.momenta a) k)).1 =
      c.mass * a.energy + (freeTotal c.hbar k).1 := by
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have h := total_div_mass c (insertMomenta c odd (P.polygonChart.momenta a) k)
  rw [QG.Scalar.Binding.HardLarge.insert_energy ha] at h
  have hk := total_div_mass c k
  field_simp [hm.ne'] at h hk
  nlinarith only [h, hk]

/-- Cutting the residual spectrum preserves the same scalar fibre, arm and
clock-free support on the original coefficient law. -/
theorem residualTotalClockRow_support {S : Set (ℝ × Four)} (hS : MeasurableSet S)
    {z : Slot} {U V : Coefficients P}
    (hV : ⇑V =ᵐ[polygonMeasure P.frame.μ] residualTotalClockRow x S U)
    (hF : Fibre z U)
    (hC : ∀ᵐ q ∂polygonMeasure P.frame.μ, ClockFree x s (U q)) :
    Fibre z V ∧ ∀ᵐ q ∂polygonMeasure P.frame.μ, ClockFree x s (V q) := by
  constructor
  · filter_upwards [hV, hF] with q hq hf hn
    apply hf
    intro hz
    apply hn
    rw [hq, residualTotalClockRow, hz, map_zero]
  · filter_upwards [hV, hC] with q hq hc
    rw [hq]
    intro n
    filter_upwards [hc n, residualEnergy_wave (residualTotalClockEvent_measurable (c := c) hS q)
      (U q) n] with k hk he j hj
    apply hk j
    intro hz
    apply hj
    change x.F.wave n (x.F.energy.P (residualTotalClockEvent c S q) (U q)) k j = 0
    simp [he, hz]

private theorem totalClock_event_local_of_detector
    {key : Live B} {R : ℝ} {S : Set (ℝ × Four)}
    (hS : MeasurableSet S) {v : x.H.E} (hv : detector R key v) (n : ℕ) :
    ∀ᵐ k : Shell n ∂volume, ∀ j,
      x.F.wave n ((balanceTotalClockSpectrum x R).P S v) k j =
        if ((freeTotal c.hbar k).1, carrierCharge (c := c) (s := key.val) k j) ∈ S
        then x.F.wave n v k j else 0 := by
  filter_upwards [balanceTotalClockSpectrum_event x R S hS v n, hv n] with k he hd j
  rw [he]
  by_cases hz : x.F.wave n v k j = 0
  · simp [hz]
  · have hagree := (hd j hz).2.2.2.1
    simp only [carrierCharge, carrierE, carrierP, hagree]
    rfl

section Embedding

variable {key : Live B} {P : Opening B key.val} {D : Insertion P}
    (E : Embedding D) (C : OrderedCoordinates (c := c) (x := x) P.polygonChart)
    {R : ℝ} {S : Set (ℝ × Four)}

include C in
private theorem orderedTotalClock_cut (hS : MeasurableSet S) (z : Slot) (u : (E.space z).E)
    (hv : detector R key (E.put z u)) (odd : Bool) :
    ∀ᵐ a ∂rows P.frame.μ odd, a ∈ P.polygonChart.domain odd →
      ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ j τ,
        orderedWave odd n ((balanceTotalClockSpectrum x R).P S (E.put z u))
            (P.polygonChart.momenta a) k j τ =
          if (c.mass * a.energy + (freeTotal c.hbar k).1, rowCharge a) ∈ S
          then orderedWave odd n (E.put z u) (P.polygonChart.momenta a) k j τ else 0 := by
  have h (n : ℕ) := Measure.ae_ae_of_ae_prod
    ((ordered_sampling c odd n (P.polygonChart.momenta '' P.polygonChart.domain odd)).ae
      (totalClock_event_local_of_detector hS hv (16 + scalarCount odd + n)))
  have hall := ae_all_iff.mpr h
  filter_upwards [chart_pull_ae P.polygonChart (C.jacobianMeasurable odd) hall,
    E.selected z u odd] with a ha hsel hd n
  filter_upwards [ha hd n, hsel hd n] with k hk hs j τ
  change _ = if (c.mass * a.energy + (freeTotal c.hbar k).1, rowCharge a) ∈ S
      then x.F.wave (16 + scalarCount odd + n) (E.put z u)
        (insertMomenta c odd (P.polygonChart.momenta a) k) (insertSpins odd τ j) else 0
  rw [orderedWave, hk (insertSpins odd τ j), insert_totalEnergy hd]
  by_cases hz : orderedWave odd n (E.put z u) (P.polygonChart.momenta a) k j τ = 0
  · change x.F.wave (16 + scalarCount odd + n) (E.put z u)
      (insertMomenta c odd (P.polygonChart.momenta a) k) (insertSpins odd τ j) = 0 at hz
    simp [hz]
  · obtain ⟨i,l,hl,hleg,hscalar,hindices⟩ := hs j τ hz
    have hd' : a ∈ P.polygonChart.domain l.isSome := by simpa only [hl] using hd
    rw [chart_charge_of_indices P.polygonChart i l hd' hleg (by cases l <;> exact hscalar) hindices]

include C in
/-- The cut of an installed slot has the ordered wave of the rowwise residual
energy projection. A slot that contains this row therefore contains the
actual cut in the original field Hilbert space. -/
theorem polygonPut_totalClockCut (hS : MeasurableSet S) (z : Slot) (u u' : (E.space z).E)
    (hv : detector R key (E.put z u))
    (hrow : ⇑(E.read z u') =ᵐ[polygonMeasure P.frame.μ]
      residualTotalClockRow x S (E.read z u)) :
    (balanceTotalClockSpectrum x R).P S (E.put z u) = E.put z u' := by
  apply C.determines
  · intro n
    filter_upwards [E.occupied z u n, balanceTotalClockSpectrum_event x R S hS (E.put z u) n]
      with k hk he j hj
    apply hk j
    intro hz
    simp [he, hz] at hj
  · exact E.occupied z u'
  · apply orderedMomentumEq_of_rows
    intro odd
    filter_upwards [orderedTotalClock_cut E C hS z u hv odd,
      E.coefficient odd z u, E.coefficient odd z u', E.offArm odd z u, E.offArm odd z u',
      (baseProjection_qmp (P := P) odd).ae hrow] with a hc hco hco' hoff hoff' hr ha n
    by_cases harm : P.polygonChart.armAt a.shape = arm z
    · have hfactor := (chart_factor_pos (c := c) P.polygonChart ha n).ne'
      rw [hr] at hco'
      filter_upwards [hc ha n, hco ha harm n, hco' ha harm n,
        residualEnergy_wave (residualTotalClockEvent_measurable (c := c) hS (coordinatesOnly a))
          (E.read z u (coordinatesOnly a)) n] with k hcut h₁ h₂ hres j τ
      apply (smul_right_injective (M := ℂ) hfactor)
      dsimp only
      rw [hcut j τ, h₂ j τ, residualTotalClockRow, hres j]
      have hmem : (freeTotal c.hbar k).1 ∈ residualTotalClockEvent c S (coordinatesOnly a) ↔
          (c.mass * a.energy + (freeTotal c.hbar k).1, rowCharge a) ∈ S := Iff.rfl
      rw [hmem]
      split
      · exact h₁ j τ
      · simp only [smul_zero]
    · filter_upwards [hc ha n, hoff ha harm n, hoff' ha harm n] with k hcut hz hz' j τ
      simp [hcut j τ, hz j τ, hz' j τ]

include E C in
/-- A packed slot is invariant under the physical joint event if its
coefficient range contains the residual energy section of that event. -/
theorem polygonPackedPart_totalClockCut (hS : MeasurableSet S) (z : Slot) (v : x.H.E)
    (hv : detector R key v) (hpart : D.part z v = v)
    (hRange : ∀ u : (D.space z).E, detector R key (D.slotInsertion z u) →
      residualTotalClockCoefficient hS (D.read z u) ∈ Set.range (D.read z)) :
    D.part z ((balanceTotalClockSpectrum x R).P S v) = (balanceTotalClockSpectrum x R).P S v := by
  let put := D.slotInsertion z
  let u := put.toContinuousLinearMap.adjoint v
  have hput : put u = v := hpart
  have hdetU : detector R key (D.slotInsertion z u) :=
    (congrArg (detector R key) hput).mpr hv
  obtain ⟨u', hu'⟩ := hRange u hdetU
  have hrow : ⇑(E.read z (E.includePacked z u')) =ᵐ[polygonMeasure P.frame.μ]
      residualTotalClockRow x S (E.read z (E.includePacked z u)) := by
    rw [E.packedRead, E.packedRead, hu']
    exact residualTotalClockCoefficient_ae hS (D.read z u)
  have hdet : detector R key (E.put z (E.includePacked z u)) := by
    rw [E.packedPut, hput]
    exact hv
  have hcut := polygonPut_totalClockCut E C hS z _ _ hdet hrow
  rw [E.packedPut, E.packedPut, hput] at hcut
  rw [hcut]
  change put (put.toContinuousLinearMap.adjoint (put u')) = put u'
  exact congrArg put (DFunLike.congr_fun put.adjoint_comp_self u')

end Embedding
end QG.Scalar.Evaporation
