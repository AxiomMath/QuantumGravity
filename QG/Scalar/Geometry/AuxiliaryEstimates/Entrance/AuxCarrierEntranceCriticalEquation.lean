import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialCarrierExtension
import QG.Scalar.Geometry.MassVariation.MassRayValueCoefficientCutoff

/-! Recovering the physical Newton equation from the entrance criticality. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry.Dirichlet
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private flatRateForm_shiftBy from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxADMWeak
open private flatRate_test_integrable carrierTT_rates from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialADM
open private rateEntry_contDiffAt_coords rateEntryVariation_contDiffAt_coords from
  QG.Scalar.Geometry.MassVariation.MassRayValueCoefficientCutoff

private def auxSlotTest (j : AuxiliarySlot) (f : Function3) : Aux :=
  ((if (false,none) = j then f else 0, fun i => if (false,some i) = j then f else 0),
   (if (true,none) = j then f else 0, fun i => if (true,some i) = j then f else 0))

private theorem auxiliarySlot_auxSlotTest (j k : AuxiliarySlot) (f : Function3) :
    auxiliarySlot (auxSlotTest j f) k = if k = j then f else 0 := by
  rcases k with ⟨(_ | _), (_ | _)⟩ <;> rfl

/-- On the critical entrance the physical Newton equation follows from
single-slot compact tests and the free transverse-traceless cancellation. -/
private theorem CylinderInitialSlice.newton_of_flux_regular
    {c : Constants} {a : Aux} {y : Amp} {Z : Development} (h : CylinderInitialSlice c a y Z)
    (hqtrace : ∀ k x, ∑ i, partialD (position y (tt i i)) k x = 0)
    (hqdiv : ∀ j x, ∑ i, partialD (position y (tt i j)) i x = 0)
    (hptrace : ∀ x, ∑ i, velocity y (tt i i) x = 0)
    (hpdiv : ∀ j x, ∑ i, partialD (velocity y (tt i j)) i x = 0)
    (j : AuxiliarySlot) :
    let H := baseDensityValues c y a
    let D := baseDensityRates c y a
    let V : Function3 := fun x => valueSource c (H x) (D x) (D x) j
    let F : Vector3 := fun i x => physicalVacuumFlux c a x i j + fluxSource c (H x) (D x) (j,i)
    Continuous V → (∀ i, ContDiff ℝ 1 (F i)) → ∀ x, divergence F x = V x := by
  classical
  dsimp only
  let H := baseDensityValues c y a
  let D := baseDensityRates c y a
  let V : Function3 := fun x => valueSource c (H x) (D x) (D x) j
  let F : Vector3 := fun i x => physicalVacuumFlux c a x i j + fluxSource c (H x) (D x) (j,i)
  change Continuous V → (∀ i, ContDiff ℝ 1 (F i)) → ∀ x, divergence F x = V x
  intro hV hF
  have hAux : ∀ f ∈ auxFields a, ContDiff ℝ 2 f := fun f hf => (h.regular f hf).1.of_le (by decide)
  have hReg := regularPoint_of_contDiff_two_fields h.smooth hAux
    (fun x => ⟨(h.margin x).2.1, (h.margin x).2.2.1⟩)
  let W : Function3 := fun x => V x - divergence F x
  have hW : Continuous W := hV.sub (continuous_finsetSum _ fun i _ => partialD_continuous (hF i) i)
  suffices hzero : W = 0 by
    intro x
    exact (sub_eq_zero.mp (congrFun hzero x)).symm
  refine Measure.eq_of_ae_eq (ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) hW.locallyIntegrable ?_)
    hW continuous_zero
  intro g hg hgK
  let v := auxSlotTest j g
  have hv : QG.ScalarModel.variation v := by
    intro f hf
    obtain ⟨k, rfl⟩ := mem_auxFields_iff.mp hf
    rw [auxiliarySlot_auxSlotTest]
    split
    · exact ⟨hgK, fun n => hg.of_le (by simp)⟩
    · exact ⟨HasCompactSupport.zero, fun _ => contDiff_const⟩
  let free : Function3 := fun x => flatRateForm c (baseDensityRates c y 0 x) (ratesOfJet (auxiliaryJetAt v x))
  have hFree : Integrable free := flatRate_test_integrable c h.smooth hv
  have hFreeZero : (∫ x, free x) = 0 := flatRateForm_integral_transverse c h.smooth hqtrace hqdiv hptrace hpdiv hv
  have hP (x : Space3) :
      fderiv ℝ (densityAtJet c (H x) (D x)) 0 (auxiliaryJetAt v x) =
        free x + (g x * V x + ∑ i : Axis, partialD g i x * F i x) := by
    have hsrc := residual_sources c (H x) (D x) (auxiliaryJetAt v x)
      ((by norm_num : (0 : ℝ) < 1 / 2).trans (h.margin x).1)
    have hflat : flatRateForm c (D x) (ratesOfJet (auxiliaryJetAt v x)) =
        free x + ∑ k : AuxiliarySlot, ∑ i : Axis,
          physicalVacuumFlux c a x i k * partialD (auxiliarySlot v k) i x := by
      dsimp only [D, free]
      rw [baseDensityRates_add_aux h.smooth (fun f hf => (hAux f hf).of_le (by decide)),
        flatRateForm_shiftBy, flatRateForm_physicalVacuumFlux]
    rw [hflat] at hsrc
    change _ - _ = (∑ k, _ * auxiliarySlot v k x) +
      ∑ p : AuxiliarySlot × Axis, _ * partialD (auxiliarySlot v p.1) p.2 x at hsrc
    rw [Fintype.sum_prod_type (fun p : AuxiliarySlot × Axis =>
      fluxSource c (H x) (D x) p * partialD (auxiliarySlot v p.1) p.2 x)] at hsrc
    have hvj : auxiliarySlot v j = g := by simp [v, auxiliarySlot_auxSlotTest]
    have hvne (k : AuxiliarySlot) (hk : k ≠ j) : auxiliarySlot v k = 0 := by
      simp [v, auxiliarySlot_auxSlotTest, hk]
    have collapse (f : AuxiliarySlot → ℝ) (hf : ∀ k, k ≠ j → f k = 0) :
        (∑ k, f k) = f j := Finset.sum_eq_single j (fun k _ hk => hf k hk) (by simp)
    rw [collapse (fun k => ∑ i : Axis, physicalVacuumFlux c a x i k * partialD (auxiliarySlot v k) i x)
      (fun k hk => by simp [hvne k hk, partialD_zero]),
      collapse (fun k => valueSource c (H x) (D x) (D x) k * auxiliarySlot v k x)
        (fun k hk => by simp [hvne k hk]),
      collapse (fun k => ∑ i : Axis, fluxSource c (H x) (D x) (k,i) * partialD (auxiliarySlot v k) i x)
        (fun k hk => by simp [hvne k hk, partialD_zero]), hvj] at hsrc
    have hSum : (∑ i, partialD g i x * F i x) =
        (∑ i, physicalVacuumFlux c a x i j * partialD g i x) +
          (∑ i, fluxSource c (H x) (D x) (j,i) * partialD g i x) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [F]
      ring
    rw [hSum]
    dsimp only [V]
    linear_combination hsrc
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hCrit := (zeroSource_action_firstVariation_of_contDiff_two hReg h.smooth hAux h.finite hv).unique
    (h.critical v hv)
  have hTestV : Integrable (fun x => g x * V x) :=
    (hg₁.continuous.mul hV).integrable_of_hasCompactSupport hgK.mul_right
  obtain ⟨hi,hIBP⟩ := divergence_ibp hF hg₁ hgK
  have hTestDiv : Integrable (fun x => g x * divergence F x) :=
    (hg₁.continuous.mul (continuous_finsetSum _ fun i _ => partialD_continuous (hF i) i)).integrable_of_hasCompactSupport
      hgK.mul_right
  change (∫ x, fderiv ℝ (densityAtJet c (H x) (D x)) 0 (auxiliaryJetAt v x)) = 0 at hCrit
  simp_rw [hP] at hCrit
  change (∫ x, free x + ((fun x => g x * V x) + (fun x => ∑ i, partialD g i x * F i x)) x) = 0 at hCrit
  rw [integral_add hFree (hTestV.add hi), hFreeZero, zero_add] at hCrit
  change (∫ x, g x * V x + ∑ i, partialD g i x * F i x) = 0 at hCrit
  rw [integral_add hTestV hi] at hCrit
  change (∫ x, g x * (V x - divergence F x)) = 0
  simp_rw [mul_sub]
  rw [integral_sub hTestV hTestDiv, hIBP, sub_neg_eq_add]
  exact hCrit

/-- The original slice supplies the regularity of the physical value load
and total flux from its first jets and the positive determinant. -/
private theorem CylinderInitialSlice.newton_flux_regular
    {c : Constants} {a : Aux} {y : Amp} {Z : Development} (h : CylinderInitialSlice c a y Z)
    (j : AuxiliarySlot) :
    let H := baseDensityValues c y a
    let D := baseDensityRates c y a
    Continuous (fun x => valueSource c (H x) (D x) (D x) j) ∧
      ∀ i, ContDiff ℝ 1 (fun x => physicalVacuumFlux c a x i j + fluxSource c (H x) (D x) (j,i)) := by
  dsimp only
  let H := baseDensityValues c y a
  let D := baseDensityRates c y a
  have hAux (l : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot a l) :=
    (h.regular _ (auxiliarySlot_mem a l)).1.of_le (by decide)
  have hpos (i : Component) : ContDiff ℝ 2 (position y i) :=
    (Energy.position_smooth h.smooth i).of_le (by simp)
  have hvel (i : Component) : ContDiff ℝ 1 (velocity y i) :=
    (Energy.velocity_smooth h.smooth i).of_le (by simp)
  have hm (i k : Axis) : ContDiff ℝ 2 (fun x => (H x).metric i k) := by
    change ContDiff ℝ 2 (fun x => (1 + a.1.1 x) * kr i k + c.kappa * position y (tt i k) x)
    exact ((contDiff_const.add (hAux (false,none))).mul contDiff_const).add
      (contDiff_const.mul (hpos (tt i k)))
  have ha (l : AuxiliarySlot) : ContDiff ℝ 1 (auxiliarySlot a l) := (hAux l).of_le (by decide)
  have hd (l : AuxiliarySlot) (k : Axis) : ContDiff ℝ 1 (partialD (auxiliarySlot a l) k) :=
    partialD_smooth (m := 1) (hAux l) k
  have hc : ContDiff ℝ 1 (fun x => (H x).coords) := by
    refine ContDiff.prodMk (contDiff_pi.mpr fun i => contDiff_pi.mpr fun k => (hm i k).of_le (by decide)) ?_
    exact (ha (true,none)).prodMk (contDiff_pi.mpr fun i => ha (true,some i))
  have hLong (b : Bool) (i k : Axis) : ContDiff ℝ 1
      (longitudinal (fun l => auxiliarySlot a (b,some l)) i k) := by
    unfold longitudinal
    exact ((hd (b,some k) i).add (hd (b,some i) k)).sub
      (contDiff_const.mul (divergence_smooth fun l => hAux (b,some l)))
  have hD (l : RateIndex) : ContDiff ℝ 1 (fun x => (D x).entry l) := by
    rcases l with ⟨k,i,l⟩ | ⟨i,k⟩ | ⟨⟩ | i | i | ⟨i,k⟩
    · exact partialD_smooth (m := 1) (hm i l) k
    · have he : (fun x => (D x).entry (.inr (.inl (i,k)))) =
          fun x => velocity y (tt i k) x / c.kappa + longitudinal a.1.2 i k x := by
        funext x
        simp only [D, DensityRates.entry, baseDensityRates, densityRates, Energy.momentum_data,
          spatialMomentum, Matrix.of_apply, longitudinal, divergence]
        ring
      rw [he]
      exact ((hvel (tt i k)).div_const _).add (hLong false i k)
    · exact hvel sc
    · exact partialD_smooth (m := 1) (hpos sc) i
    · exact hd (true,none) i
    · exact hd (true,some k) i
  have hFlat (i : Axis) : ContDiff ℝ 1 (fun x => physicalVacuumFlux c a x i j) := by
    rcases j with ⟨(_ | _), (_ | k)⟩
    · exact (contDiff_const.mul (hd (false,none) i)).add (contDiff_const.mul (hd (true,none) i))
    · exact contDiff_const.mul ((contDiff_const.mul (hLong false i k)).add (hLong true i k))
    · exact contDiff_const.mul (hd (false,none) i)
    · exact contDiff_const.mul (hLong false i k)
  have hOf (A : DensityValues) : DensityValues.ofCoords A.coords = A := by cases A; rfl
  have hdet (x : Space3) : 0 < (DensityValues.ofCoords (H x).coords).metric.det := by
    rw [hOf]
    exact (by norm_num : (0 : ℝ) < 1 / 2).trans (h.margin x).1
  have hCoeff (k l : RateIndex) : ContDiff ℝ 1 (fun x => rateEntry c (H x) k l) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    simpa only [Function.comp_def, hOf] using
      (rateEntry_contDiffAt_coords c k l (hdet x) 1).comp x hc.contDiffAt
  have hValueCoeff (k l : RateIndex) : ContDiff ℝ 1 (fun x => rateEntryVariation c (H x) j k l) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    simpa only [Function.comp_def, hOf] using
      (rateEntryVariation_contDiffAt_coords c j k l (hdet x) 1).comp x hc.contDiffAt
  refine ⟨?_, fun i => (hFlat i).add ?_⟩
  · exact (ContDiff.sum fun k _ => ContDiff.sum fun l _ => ((hValueCoeff k l).mul (hD k)).mul (hD l)).continuous
  · exact ContDiff.sum fun k _ => ContDiff.sum fun l _ => ((hCoeff k l).sub contDiff_const).mul
      ((contDiff_const.mul (hD l)).add ((hD k).mul contDiff_const))

/-- The original entrance, with the supplied transverse-traceless free
data, solves the exact physical Newton equation in every auxiliary slot. -/
theorem CarrierEntranceSlice.newtonEquation
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ) (j : AuxiliarySlot) :
    let H := baseDensityValues c (E.amplitude t) (a t)
    let D := baseDensityRates c (E.amplitude t) (a t)
    ∀ x, divergence (fun i p => physicalVacuumFlux c (a t) p i j + fluxSource c (H p) (D p) (j,i)) x =
        valueSource c (H x) (D x) (D x) j := by
  obtain ⟨hqt,hqd,hpt,hpd⟩ := carrierTT_rates (E.slice t).smooth hu t (E.data t)
  obtain ⟨hV,hF⟩ := (E.slice t).newton_flux_regular j
  exact (E.slice t).newton_of_flux_regular hqt hqd hpt hpd j hV hF

end QG.Scalar.Geometry.AuxiliaryPrice
