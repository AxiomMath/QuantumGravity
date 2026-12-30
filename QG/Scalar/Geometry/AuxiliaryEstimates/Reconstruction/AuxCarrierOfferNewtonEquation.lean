import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferSlice
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierGlobalOfferReopen
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedEquation

/-! The physical elliptic equations for the actual restart correction. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private auxSlotTest auxiliarySlot_auxSlotTest
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCriticalEquation
open private rateEntry_contDiffAt_coords rateEntryVariation_contDiffAt_coords
  from QG.Scalar.Geometry.MassVariation.MassRayValueCoefficientCutoff
open private vacuumFlux_contDiff_one
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedEquation
open private flatRateForm_shiftBy from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxADMWeak
open private flatRate_test_integrable from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialADM
open private restartFreeRates_eq_base from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferWeakReopen

set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

theorem RegularOfferDensity.newtonSources_regular {c : Constants}
    {H : Space3 → DensityValues} {D : Space3 → DensityRates} {φ : Function3}
    (h : RegularOfferDensity c H D φ) (j : AuxiliarySlot) :
    Continuous (fun x => valueSource c (H x) (D x) (D x) j) ∧
      ∀ i, ContDiff ℝ 1 (fun x => fluxSource c (H x) (D x) (j,i)) := by
  have hH : ContDiff ℝ 1 (fun x => (H x).coords) := by
    refine ContDiff.prodMk (contDiff_pi.mpr fun i => contDiff_pi.mpr fun k => (h.metric i k).of_le (by decide)) ?_
    exact (h.lapse.of_le (by decide)).prodMk (contDiff_pi.mpr fun i => (h.shift i).of_le (by decide))
  have hD (k : RateIndex) : ContDiff ℝ 1 (fun x => (D x).entry k) := by
    rcases k with ⟨i,k,l⟩ | ⟨i,k⟩ | ⟨⟩ | i | i | ⟨i,k⟩
    · simpa only [Nat.cast_one, DensityRates.entry, ← h.jets.metric] using
        partialD_smooth (m := 1) ((h.metric k l).of_le (by decide)) i
    · exact (h.momentum i k).of_le (by decide)
    · exact h.scalarMomentum.of_le (by decide)
    · simpa only [Nat.cast_one, DensityRates.entry, ← h.jets.scalar] using
        partialD_smooth (m := 1) (h.scalar.of_le (by decide)) i
    · simpa only [Nat.cast_one, DensityRates.entry, ← h.jets.lapse] using
        partialD_smooth (m := 1) (h.lapse.of_le (by decide)) i
    · simpa only [Nat.cast_one, DensityRates.entry, ← h.jets.shift] using
        partialD_smooth (m := 1) ((h.shift k).of_le (by decide)) i
  have hOf (A : DensityValues) : DensityValues.ofCoords A.coords = A := by cases A; rfl
  have hdet (x : Space3) : 0 < (DensityValues.ofCoords (H x).coords).metric.det := by
    rw [hOf]
    exact h.detPos x
  have hCoeff (k l : RateIndex) : ContDiff ℝ 1 (fun x => rateEntry c (H x) k l) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    simpa only [Function.comp_def,hOf] using
      (rateEntry_contDiffAt_coords c k l (hdet x) 1).comp x hH.contDiffAt
  have hValueCoeff (k l : RateIndex) : ContDiff ℝ 1 (fun x => rateEntryVariation c (H x) j k l) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    simpa only [Function.comp_def,hOf] using
      (rateEntryVariation_contDiffAt_coords c j k l (hdet x) 1).comp x hH.contDiffAt
  exact ⟨(ContDiff.sum fun k _ => ContDiff.sum fun l _ => ((hValueCoeff k l).mul (hD k)).mul (hD l)).continuous,
    fun i => ContDiff.sum fun k _ => ContDiff.sum fun l _ => ((hCoeff k l).sub contDiff_const).mul
      ((contDiff_const.mul (hD l)).add ((hD k).mul contDiff_const))⟩

/-- Recover the pointwise correction equation from the compact residual
of the actual reopened slice. The constant-coefficient term is the same
vacuum operator as at the first entrance. The sources are differences
of the full developed value and flux sources. -/
theorem reopenedOffer_newtonEquation {c : Constants} {S ξ t : ℝ} {v : CarrierData}
    {Z : ℝ → Development} {A : ℝ → Aux}
    (hv : RestartInput S ξ v) (hAux : ∀ θ j, ContDiff ℝ 20 (auxiliarySlot (A θ) j))
    (hWeak : CarrierOfferWeakResidual c v Z t A) (θ : ℝ)
    (hOld : RegularOfferDensity c (fun x => offerDensityValues (Z θ) (t,x))
      (fun x => offerDensityRates c (Z θ) (t,x)) (fun x => (Z θ).2 (t,x))) (j : AuxiliarySlot) :
    let a := A θ
    let H₀ := fun x => offerDensityValues (Z θ) (t,x)
    let D₀ := fun x => offerDensityRates c (Z θ) (t,x)
    let H₁ := reopenedOfferValues c v (Z θ) t a
    let D₁ := reopenedOfferRates c v (Z θ) t a
    let V : Function3 := fun x => valueSource c (H₁ x) (D₁ x) (D₁ x) j -
      valueSource c (H₀ x) (D₀ x) (D₀ x) j
    let F : Vector3 := fun i x => physicalVacuumFlux c a x i j +
      (fluxSource c (H₁ x) (D₁ x) (j,i) - fluxSource c (H₀ x) (D₀ x) (j,i))
    ∀ x, divergence F x = V x := by
  classical
  intro a H₀ D₀ H₁ D₁ V F
  have hNew := reopenedOfferDensity_regular hOld hv (hAux θ) (hWeak θ).1
  have hV : Continuous V :=
    (hNew.newtonSources_regular j).1.sub (hOld.newtonSources_regular j).1
  have hF (i : Axis) : ContDiff ℝ 1 (F i) :=
    (vacuumFlux_contDiff_one (fun k => (hAux θ k).of_le (by decide)) c j i).add
      (((hNew.newtonSources_regular j).2 i).sub ((hOld.newtonSources_regular j).2 i))
  obtain ⟨label,hy,hyRead⟩ := QG.Canonical.CarrierLabels.lowEnergy c hv
  let y := energyData c label
  have hqTT := physicalTT (fun i => (v.regular i).1) hv.1.1 0
  have hpTT := physicalTT (fun i => (v.regular i).2) hv.1.2.1 0
  have hqEq (i) : alongCarrier 0 0 (v.q i) = position y i := by
    funext x
    simpa only [alongCarrier, zero_mul, add_zero] using congrFun (hyRead i 0).1.symm x
  have hpEq (i) : alongCarrier 0 0 (v.p i) = velocity y i := by
    funext x
    simpa only [alongCarrier, zero_mul, add_zero] using congrFun (hyRead i 0).2.symm x
  have hqTrace : (∑ i, position y (tt i i)) = 0 := by
    simpa only [hqEq] using hqTT.2.1
  have hqDiv (k x) : ∑ i, partialD (position y (tt i k)) i x = 0 := by
    simpa only [hqEq, Finset.sum_apply, Pi.zero_apply] using congrFun (hqTT.2.2 k) x
  have hpTrace (x) : ∑ i, velocity y (tt i i) x = 0 := by
    simpa only [hpEq, Finset.sum_apply, Pi.zero_apply] using congrFun hpTT.2.1 x
  have hpDiv (k x) : ∑ i, partialD (velocity y (tt i k)) i x = 0 := by
    simpa only [hpEq, Finset.sum_apply, Pi.zero_apply] using congrFun (hpTT.2.2 k) x
  have hqTraceD (k x) : ∑ i, partialD (position y (tt i i)) k x = 0 := by
    have hd (i : Axis) : DifferentiableAt ℝ (position y (tt i i)) x :=
      (Energy.position_smooth hy (tt i i)).differentiable (by decide) x
    simp only [partialD]
    rw [← sum_apply, ← fderiv_sum (fun i _ => hd i), hqTrace, fderiv_zero]
    rfl
  let W : Function3 := fun x => V x - divergence F x
  have hW : Continuous W := hV.sub (continuous_finsetSum _ fun i _ => partialD_continuous (hF i) i)
  suffices he : W = 0 by
    intro x
    exact (sub_eq_zero.mp (congrFun he x)).symm
  refine Measure.eq_of_ae_eq (ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (μ := volume) hW.locallyIntegrable ?_) hW continuous_zero
  intro g hg hgK
  let test := auxSlotTest j g
  have hTest : QG.ScalarModel.variation test := by
    intro f hf
    obtain ⟨k,rfl⟩ := mem_auxFields_iff.mp hf
    rw [show auxiliarySlot test k = if k = j then g else 0 from auxiliarySlot_auxSlotTest j k g]
    split
    · exact ⟨hgK, fun n => hg.of_le (by simp)⟩
    · exact ⟨HasCompactSupport.zero, fun _ => contDiff_const⟩
  let free : Function3 := fun x => flatRateForm c (baseDensityRates c y 0 x) (ratesOfJet (auxiliaryJetAt test x))
  have hFree : Integrable free := flatRate_test_integrable c hy hTest
  have hFreeZero : (∫ x, free x) = 0 := flatRateForm_integral_transverse c hy hqTraceD hqDiv hpTrace hpDiv hTest
  let R : Function3 := fun x =>
    fderiv ℝ (densityAtJet c (H₁ x) (D₁ x)) 0 (auxiliaryJetAt test x) -
      fderiv ℝ (densityAtJet c (H₀ x) (D₀ x)) 0 (auxiliaryJetAt test x)
  have hR (x : Space3) : R x = free x + (g x * V x + ∑ i : Axis, partialD g i x * F i x) := by
    let J := auxiliaryJetAt test x
    have h₀ := residual_sources c (H₀ x) (D₀ x) J (hOld.detPos x)
    have h₁ := residual_sources c (H₁ x) (D₁ x) J (hNew.detPos x)
    have hFlat : flatRateForm c (D₁ x) (ratesOfJet J) =
        flatRateForm c (D₀ x) (ratesOfJet J) + free x +
          ∑ k : AuxiliarySlot, ∑ i : Axis, physicalVacuumFlux c a x i k * partialD (auxiliarySlot test k) i x := by
      change flatRateForm c (((D₀ x).shiftBy (restartFreeRateIncrement c v x) 1).shiftBy
        (ratesOfJet (auxiliaryJetAt a x)) 1) _ = _
      rw [restartFreeRates_eq_base hy (fun i => hyRead i 0), flatRateForm_shiftBy, flatRateForm_shiftBy,
        flatRateForm_physicalVacuumFlux]
    rw [hFlat] at h₁
    rw [Fintype.sum_prod_type (fun l : AuxiliarySlot × Axis =>
      fluxSource c (H₀ x) (D₀ x) l * J (.inr l))] at h₀
    rw [Fintype.sum_prod_type (fun l : AuxiliarySlot × Axis =>
      fluxSource c (H₁ x) (D₁ x) l * J (.inr l))] at h₁
    have hk₀ : auxiliarySlot test j = g := by simp [test, auxiliarySlot_auxSlotTest]
    have hk (k : AuxiliarySlot) (hkj : k ≠ j) : auxiliarySlot test k = 0 := by
      simp [test, auxiliarySlot_auxSlotTest, hkj]
    have sum_one (f : AuxiliarySlot → ℝ) (hf : ∀ k, k ≠ j → f k = 0) :
        (∑ k, f k) = f j := Finset.sum_eq_single j (fun k _ hkj => hf k hkj) (by simp)
    have hVeq (H : DensityValues) (D : DensityRates) :
        (∑ k, valueSource c H D D k * J (.inl k)) = valueSource c H D D j * g x := by
      rw [sum_one _ (fun k hkj => by simp [J,auxiliaryJetAt,auxiliaryJet,hk k hkj])]
      simp [J,auxiliaryJetAt,auxiliaryJet,hk₀]
    have hFeq (H : DensityValues) (D : DensityRates) :
        (∑ k, ∑ i, fluxSource c H D (k,i) * J (.inr (k,i))) =
          ∑ i, fluxSource c H D (j,i) * partialD g i x := by
      rw [sum_one _ (fun k hkj => by simp [J,auxiliaryJetAt,auxiliaryJet,hk k hkj,partialD_zero])]
      simp [J,auxiliaryJetAt,auxiliaryJet,hk₀]
    have hVac :
        (∑ k : AuxiliarySlot, ∑ i : Axis, physicalVacuumFlux c a x i k * partialD (auxiliarySlot test k) i x) =
          ∑ i : Axis, physicalVacuumFlux c a x i j * partialD g i x := by
      rw [sum_one _ (fun k hkj => by simp [hk k hkj,partialD_zero]), hk₀]
    rw [hVeq,hFeq] at h₀
    rw [hVeq,hFeq,hVac] at h₁
    change fderiv ℝ (densityAtJet c (H₁ x) (D₁ x)) 0 J -
      fderiv ℝ (densityAtJet c (H₀ x) (D₀ x)) 0 J = _
    simp only [V,F,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    simp only [mul_comm (g x),mul_comm (partialD g _ x)]
    linarith only [h₁,h₀]
  have hCrit : (∫ x, R x) = 0 := ((hWeak θ).2 test hTest).2
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hTestV : Integrable (fun x => g x * V x) :=
    (hg₁.continuous.mul hV).integrable_of_hasCompactSupport hgK.mul_right
  obtain ⟨hi,hIBP⟩ := divergence_ibp hF hg₁ hgK
  have hTestDiv : Integrable (fun x => g x * divergence F x) :=
    (hg₁.continuous.mul (continuous_finsetSum _ fun i _ => partialD_continuous (hF i) i)).integrable_of_hasCompactSupport
      hgK.mul_right
  have hIntegral : (∫ x, R x) =
      (∫ x, g x * V x) + ∫ x, ∑ i, partialD g i x * F i x := by
    calc
      _ = (∫ x, free x) + ∫ x, g x * V x + ∑ i, partialD g i x * F i x := by
        rw [show R = fun x => free x + (g x * V x + ∑ i, partialD g i x * F i x)
          from funext hR]
        simpa only [Pi.add_apply] using integral_add hFree (hTestV.add hi)
      _ = _ := by rw [hFreeZero, zero_add, integral_add hTestV hi]
  rw [hIntegral] at hCrit
  change (∫ x, g x * (V x - divergence F x)) = 0
  simp_rw [mul_sub]
  rw [integral_sub hTestV hTestDiv, hIBP, sub_neg_eq_add]
  exact hCrit

open private vacuumFlux_dilatedAux divergence_dilated partialD_add_at
  valueSource_scaleRates fluxSource_scaleRates
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedEquation

/-- The changed-slice equation under the physical dilation used on each
end annulus. The old and new developed rates carry the same radius
factor, and the correction uses the original vacuum operator. -/
theorem reopenedOffer_dilatedNewtonEquation {c : Constants} {S ξ t : ℝ} {v : CarrierData}
    {Z : ℝ → Development} {A : ℝ → Aux}
    (hv : RestartInput S ξ v) (hAux : ∀ θ j, ContDiff ℝ 20 (auxiliarySlot (A θ) j))
    (hWeak : CarrierOfferWeakResidual c v Z t A) (θ : ℝ)
    (hOld : RegularOfferDensity c (fun x => offerDensityValues (Z θ) (t,x))
      (fun x => offerDensityRates c (Z θ) (t,x)) (fun x => (Z θ).2 (t,x)))
    (r : ℝ) (j : AuxiliarySlot) (x : Space3) :
    let a := A θ
    let H₀ := fun y => offerDensityValues (Z θ) (t,r • y)
    let D₀ := fun y => scaleRates r (offerDensityRates c (Z θ) (t,r • y))
    let H₁ := fun y => reopenedOfferValues c v (Z θ) t a (r • y)
    let D₁ := fun y => scaleRates r (reopenedOfferRates c v (Z θ) t a (r • y))
    divergence (fun i y => physicalVacuumFlux c (dilatedAux a r) y i j) x =
      (valueSource c (H₁ x) (D₁ x) (D₁ x) j -
        divergence (fun i y => fluxSource c (H₁ y) (D₁ y) (j,i)) x) -
      (valueSource c (H₀ x) (D₀ x) (D₀ x) j -
        divergence (fun i y => fluxSource c (H₀ y) (D₀ y) (j,i)) x) := by
  let a := A θ
  let H₀ := fun y => offerDensityValues (Z θ) (t,y)
  let D₀ := fun y => offerDensityRates c (Z θ) (t,y)
  let H₁ := reopenedOfferValues c v (Z θ) t a
  let D₁ := reopenedOfferRates c v (Z θ) t a
  let F : Vector3 := fun i y => physicalVacuumFlux c a y i j
  let G₀ : Vector3 := fun i y => fluxSource c (H₀ y) (D₀ y) (j,i)
  let G₁ : Vector3 := fun i y => fluxSource c (H₁ y) (D₁ y) (j,i)
  have hNew := reopenedOfferDensity_regular hOld hv (hAux θ) (hWeak θ).1
  have hF (i : Axis) : ContDiff ℝ 1 (F i) :=
    vacuumFlux_contDiff_one (fun l => (hAux θ l).of_le (by decide)) c j i
  have hG₀ (i : Axis) : ContDiff ℝ 1 (G₀ i) := (hOld.newtonSources_regular j).2 i
  have hG₁ (i : Axis) : ContDiff ℝ 1 (G₁ i) := (hNew.newtonSources_regular j).2 i
  have hNear := reopenedOffer_newtonEquation hv hAux hWeak θ hOld j (r • x)
  change divergence (fun i y => F i y + (G₁ i y - G₀ i y)) (r • x) =
    valueSource c (H₁ (r • x)) (D₁ (r • x)) (D₁ (r • x)) j -
    valueSource c (H₀ (r • x)) (D₀ (r • x)) (D₀ (r • x)) j at hNear
  have hadd : divergence (fun i y => F i y + (G₁ i y - G₀ i y)) (r • x) =
      divergence F (r • x) + (divergence G₁ (r • x) - divergence G₀ (r • x)) := by
    have hDiff (i : Axis) :
        partialD (fun y => G₁ i y - G₀ i y) i (r • x) =
          partialD (G₁ i) i (r • x) - partialD (G₀ i) i (r • x) := by
      simp only [partialD, fderiv_fun_sub ((hG₁ i).differentiable one_ne_zero _)
        ((hG₀ i).differentiable one_ne_zero _), sub_apply]
    unfold divergence
    simp_rw [partialD_add_at ((hF _).differentiable one_ne_zero _)
      (((hG₁ _).sub (hG₀ _)).differentiable one_ne_zero _), hDiff,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hadd] at hNear
  change divergence (fun i y => physicalVacuumFlux c (dilatedAux a r) y i j) x =
    (valueSource c (H₁ (r • x)) (scaleRates r (D₁ (r • x))) (scaleRates r (D₁ (r • x))) j -
        divergence (fun i y => fluxSource c (H₁ (r • y)) (scaleRates r (D₁ (r • y))) (j,i)) x) -
    (valueSource c (H₀ (r • x)) (scaleRates r (D₀ (r • x))) (scaleRates r (D₀ (r • x))) j -
        divergence (fun i y => fluxSource c (H₀ (r • y)) (scaleRates r (D₀ (r • y))) (j,i)) x)
  simp only [vacuumFlux_dilatedAux (a := a) (fun l => (hAux θ l).of_le (by decide)),
    valueSource_scaleRates, fluxSource_scaleRates]
  change divergence (fun i y => r * F i (r • y)) x =
    (r ^ 2 * valueSource c (H₁ (r • x)) (D₁ (r • x)) (D₁ (r • x)) j -
        divergence (fun i y => r * G₁ i (r • y)) x) -
    (r ^ 2 * valueSource c (H₀ (r • x)) (D₀ (r • x)) (D₀ (r • x)) j -
        divergence (fun i y => r * G₀ i (r • y)) x)
  rw [divergence_dilated hF, divergence_dilated hG₁, divergence_dilated hG₀]
  linarith only [congrArg (fun w : ℝ => r ^ 2 * w) hNear]

end QG.Scalar.Geometry.AuxiliaryPrice
