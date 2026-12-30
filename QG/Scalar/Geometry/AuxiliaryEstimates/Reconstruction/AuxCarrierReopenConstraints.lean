import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenHamiltonian
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferSlice
import QG.Scalar.Geometry.Dirichlet.ResidualRegularity
import QG.Scalar.Geometry.Dirichlet.LapseBracket

/-! The multiplier components of the compact weak difference are the
difference of the two ADM constraint pairings. -/

noncomputable section
open Set Filter MeasureTheory Matrix QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian
  QG.Scalar.Geometry QG.Geometry.SpatialSimilarity
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 4500
set_option maxHeartbeats 2300000

def multiplierVariation (v : Potentials) : Aux := Energy.aux ⟨0,0⟩ v

theorem multiplierVariation_valid {v : Potentials} (hv : CompactPotential v) :
    QG.ScalarModel.variation (multiplierVariation v) := by
  intro f hf
  simp only [multiplierVariation, Energy.aux, auxFields, List.mem_append, List.mem_cons,
    List.not_mem_nil, List.mem_ofFn', Set.mem_range, Pi.zero_apply, or_false] at hf
  rcases hf with ((rfl | rfl) | ⟨i,rfl⟩) | ⟨i,rfl⟩
  · exact ⟨HasCompactSupport.zero,fun _ => contDiff_const⟩
  · exact hv.1
  · exact ⟨HasCompactSupport.zero,fun _ => contDiff_const⟩
  · exact hv.2 i

private theorem scalarResidual_continuous_of_regular {c : Constants} {z : Fields}
    (h : RegularState c z ⟨0,0⟩) (hm : MatSmooth 3 (z.metric c ⟨0,0⟩)) :
    Continuous (scalarResidual c z ⟨0,0⟩) := by
  have hF : HamiltonianFamily c (fun _ => z) (fun _ => ⟨0,0⟩) :=
    ⟨fun i j => ((hm i j).of_le (by decide)).comp contDiff_snd,
      fun i j => (h.momentum i j).comp contDiff_snd,h.scalar.comp contDiff_snd,h.pi.comp contDiff_snd⟩
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hC : ContDiffAt ℝ 1 (fun a : ScalarModel.Four => scalarResidual c z ⟨0,0⟩ a.2) (0,x) :=
    scalarResidual_family_smooth (z := fun _ => z) (p := fun _ => ⟨0,0⟩) (u := (0,x)) hF
      (fun i j => ((hm i j).comp contDiff_snd).contDiffAt) (h.metric.pos x)
  have hEmb : ContinuousAt (fun y : Space3 => ((0 : ℝ),y)) x := continuous_const.prodMk continuous_id |>.continuousAt
  exact hC.continuousAt.comp hEmb

/-- At fixed canonical fields, the finite-jet multiplier derivative is
the compact pairing with the pointwise ADM constraints. -/
theorem compactDensityMultiplier_eq_constraints {c : Constants} {z : Fields} {m v : Potentials}
    (hv : CompactPotential v) (hm : ContDiff ℝ 1 m.u) (hY : Current m.Y)
    (hMetric : MatSmooth 3 (z.metric c ⟨0,0⟩)) (hReg : RegularState c z ⟨0,0⟩) :
    let test := multiplierVariation v
    let weak (x : Space3) :=
      fderiv ℝ (densityAtJet c (densityValues c z ⟨0,0⟩ m x) (densityRates c z ⟨0,0⟩ m x))
        0 (auxiliaryJetAt test x)
    let pair (x : Space3) := v.u x * scalarResidual c z ⟨0,0⟩ x +
      ∑ i, v.Y i x * momentumResidual c z ⟨0,0⟩ x i
    Integrable weak ∧ Integrable pair ∧ (∫ x, weak x) = ∫ x, pair x := by
  intro test weak pair
  let a := Energy.aux ⟨0,0⟩ m
  let mτ (τ : ℝ) : Potentials := ⟨m.u + τ • v.u, m.Y + τ • v.Y⟩
  let h := z.metric c ⟨0,0⟩
  let P := z.momentum c ⟨0,0⟩
  let J := c.gamma⁻¹ • transport (connectionFlux h) v.u + (2 : ℝ) • shiftFlux h P v.Y
  have hu : ContDiff ℝ 1 v.u := hv.1.2 1
  have hV : Current v.Y := fun i => (hv.2 i).2 1
  have hA (x : Space3) (f : Function3) (hf : f ∈ auxFields a) : DifferentiableAt ℝ f x := by
    simp only [a, Energy.aux, auxFields, List.mem_append, List.mem_cons, List.not_mem_nil,
      List.mem_ofFn', Set.mem_range, Pi.zero_apply, or_false] at hf
    rcases hf with ((rfl | rfl) | ⟨i,rfl⟩) | ⟨i,rfl⟩
    · exact differentiableAt_const _
    · exact hm.differentiable one_ne_zero x
    · exact differentiableAt_const _
    · exact (hY i).differentiable one_ne_zero x
  have hTest (x : Space3) (f : Function3) (hf : f ∈ auxFields test) :
      DifferentiableAt ℝ f x :=
    ((multiplierVariation_valid hv f hf).2 1).differentiable one_ne_zero x
  have hp (τ : ℝ) : Energy.potentials (a + τ • test) = ⟨0,0⟩ := by
    simp [a, test, multiplierVariation, Energy.aux, Energy.potentials]
  have hM (τ : ℝ) : Energy.multipliers (a + τ • test) = mτ τ := rfl
  have hA₀ : Energy.potentials a = ⟨0,0⟩ := rfl
  have hM₀ : Energy.multipliers a = m := by cases m; rfl
  have hJet (τ : ℝ) (x : Space3) :
      firstDensity c z ⟨0,0⟩ (mτ τ) x =
        densityAtJet c (densityValues c z ⟨0,0⟩ m x) (densityRates c z ⟨0,0⟩ m x)
          (τ • auxiliaryJetAt test x) := by
    have he := firstAuxDensity_eq_densityAtJet c z a test 0 x τ 0 (hA x) (hTest x)
      (fun f hf => ((compactVariation_zero f hf).2 1).differentiable one_ne_zero x)
      (fun i j => (hMetric i j).differentiable (by decide) x)
    simpa only [zero_smul, add_zero, hp, hM, hA₀, hM₀] using he
  have hJ₀ : Current (transport (connectionFlux h) v.u) :=
    transport_smooth (connectionFlux_current hReg.metric) hu
  have hJ₁ : Current (shiftFlux h P v.Y) :=
    shiftFlux_smooth (hMetric.of_le (by decide)) hReg.momentum hV
  have hJ : Current J := (hJ₀.scale _).add (hJ₁.scale _)
  have hJComp (i : Axis) : HasCompactSupport (J i) := by
    change HasCompactSupport (c.gamma⁻¹ • transport (connectionFlux h) v.u i +
      (2 : ℝ) • shiftFlux h P v.Y i)
    have hL : HasCompactSupport (transport (connectionFlux h) v.u i) :=
      HasCompactSupport.mul_left (f := connectionFlux h i) hv.1.1
    have hS : HasCompactSupport (shiftFlux h P v.Y i) := by
      let f (j : Axis) : Function3 := fun x => v.Y j x * momentumVector h P j i x
      have he : shiftFlux h P v.Y i = ∑ j, f j := by
        funext x
        rw [Finset.sum_apply]
        rfl
      rw [he]
      exact HasCompactSupport.finset_sum fun j _ => (hv.2 j).1.mul_right
    have hL' : HasCompactSupport (c.gamma⁻¹ • transport (connectionFlux h) v.u i) :=
      HasCompactSupport.smul_left (f := fun _ : Space3 => c.gamma⁻¹) hL
    have hS' : HasCompactSupport ((2 : ℝ) • shiftFlux h P v.Y i) :=
      HasCompactSupport.smul_left (f := fun _ : Space3 => (2 : ℝ)) hS
    exact hL'.add hS'
  have hJInt := compact_current_integral hJ hJComp
  have haff (τ : ℝ) (x : Space3) :
      firstDensity c z ⟨0,0⟩ (mτ τ) x = firstDensity c z ⟨0,0⟩ m x +
        τ * (pair x + divergence J x) := by
    have hNτ : ContDiff ℝ 1 (mτ τ).u := hm.add (contDiff_const.mul hu)
    have hYτ : Current (mτ τ).Y := fun i => (hY i).add (contDiff_const.mul (hV i))
    have hb : firstBoundary c z ⟨0,0⟩ (mτ τ) = firstBoundary c z ⟨0,0⟩ m + τ • J := by
      funext i y
      simp only [firstBoundary, J, h, P, transport, shiftFlux, mτ, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [firstDensity_eq hReg hNτ hYτ, firstDensity_eq hReg hm hY, hb,
      (firstBoundary_current hReg hm hY).div_add (hJ.scale _), div_scale]
    simp only [Fields.hamiltonianDensity, mτ, pair, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hWeak (x : Space3) : weak x = pair x + divergence J x := by
    have hm₀ : (valuesOfJet 0).metric = 0 := by
      ext i j
      simp [valuesOfJet]
    have hp₀ : 0 < ((densityValues c z ⟨0,0⟩ m x).shiftBy (valuesOfJet 0) 1).metric.det := by
      simpa only [DensityValues.shiftBy, hm₀, smul_zero, add_zero, densityValues] using hReg.metric.pos x
    have hd := (densityAtJet_smooth (n := 1) c _ (densityRates c z ⟨0,0⟩ m x) 0 hp₀).differentiableAt_one
    have hF := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_id' (0 : ℝ)).smul_const (auxiliaryJetAt test x)) (zero_smul _ _).symm
    have hL := (((hasDerivAt_id' (0 : ℝ)).mul_const (pair x + divergence J x)).const_add
      (firstDensity c z ⟨0,0⟩ m x)).congr_deriv (one_mul _)
    simpa only [one_smul, weak] using (hF.congr_of_eventuallyEq
      (.of_forall fun τ => (haff τ x).symm.trans (hJet τ x))).unique hL
  have hPair : Integrable pair :=
    ((hu.continuous.mul (scalarResidual_continuous_of_regular hReg hMetric)).integrable_of_hasCompactSupport
      hv.1.1.mul_right).add
      (integrable_finsetSum _ fun i _ => ((hV i).continuous.mul
        (momentumResidual_continuous hReg i)).integrable_of_hasCompactSupport (hv.2 i).1.mul_right)
  have he : weak = pair + divergence J := funext hWeak
  refine ⟨he.symm ▸ hPair.add hJInt.1, hPair, ?_⟩
  rw [he]
  change (∫ x, pair x + divergence J x) = ∫ x, pair x
  rw [integral_add hPair hJInt.1, hJInt.2, add_zero]

/-- For literal offer data the weak multiplier differences determine the
pointwise changed constraints, given the old constraints. -/
theorem reopenedOffer_admEquations_of_weakResidual {c : Constants} {v : CarrierData}
    {Z : ℝ → Development} {t : ℝ} {A : ℝ → Aux} (hWeak : CarrierOfferWeakResidual c v Z t A)
    (θ : ℝ)
    (h₀ : RegularOfferDensity c (fun x => offerDensityValues (Z θ) (t,x))
      (fun x => offerDensityRates c (Z θ) (t,x)) (fun x => (Z θ).2 (t,x)))
    (h₁ : RegularOfferDensity c (reopenedOfferValues c v (Z θ) t (A θ))
      (reopenedOfferRates c v (Z θ) t (A θ)) (fun x => (Z θ).2 (t,x) + v.q sc 0 x)) :
    let z₀ := fieldsOfOfferDensity c (fun x => offerDensityValues (Z θ) (t,x))
      (fun x => offerDensityRates c (Z θ) (t,x)) (fun x => (Z θ).2 (t,x))
    let z₁ := fieldsOfOfferDensity c (reopenedOfferValues c v (Z θ) t (A θ))
      (reopenedOfferRates c v (Z θ) t (A θ)) (fun x => (Z θ).2 (t,x) + v.q sc 0 x)
    z₀.AdmEquations c ⟨0,0⟩ → z₁.AdmEquations c ⟨0,0⟩ := by
  intro z₀ z₁ hOld
  let hOldValues := fun x => offerDensityValues (Z θ) (t,x)
  let hNewValues := reopenedOfferValues c v (Z θ) t (A θ)
  let m₀ := multipliersOfOfferDensity hOldValues
  let m₁ := multipliersOfOfferDensity hNewValues
  have hPair (w : Potentials) (hw : CompactPotential w) :
      (∫ x, w.u x * scalarResidual c z₁ ⟨0,0⟩ x +
        ∑ i, w.Y i x * momentumResidual c z₁ ⟨0,0⟩ x i) = 0 := by
    have hp₀ := compactDensityMultiplier_eq_constraints (z := z₀) (m := m₀) hw (h₀.lapse.of_le (by decide))
      (fun i => (h₀.shift i).of_le (by decide))
      (by rw [show z₀.metric c ⟨0,0⟩ = _ from
        fieldsOfOfferDensity_metric ..]; exact h₀.metric) h₀.regularState
    have hp₁ := compactDensityMultiplier_eq_constraints (z := z₁) (m := m₁) hw (h₁.lapse.of_le (by decide))
      (fun i => (h₁.shift i).of_le (by decide))
      (by rw [show z₁.metric c ⟨0,0⟩ = _ from
        fieldsOfOfferDensity_metric ..]; exact h₁.metric) h₁.regularState
    have hW := ((hWeak θ).2 (multiplierVariation w) (multiplierVariation_valid hw)).2
    have he : (∫ x,
        fderiv ℝ (densityAtJet c (densityValues c z₁ ⟨0,0⟩ m₁ x) (densityRates c z₁ ⟨0,0⟩ m₁ x))
          0 (auxiliaryJetAt (multiplierVariation w) x) -
        fderiv ℝ (densityAtJet c (densityValues c z₀ ⟨0,0⟩ m₀ x) (densityRates c z₀ ⟨0,0⟩ m₀ x))
          0 (auxiliaryJetAt (multiplierVariation w) x)) = 0 := by
      simpa only [z₀,z₁,m₀,m₁,hOldValues,hNewValues,fieldsOfOfferDensity_values,h₀.jets.rates,h₁.jets.rates]
        using hW
    rw [integral_sub hp₁.1 hp₀.1, hp₁.2.2, hp₀.2.2] at he
    have hZero (x : Space3) : w.u x * scalarResidual c z₀ ⟨0,0⟩ x +
        ∑ i, w.Y i x * momentumResidual c z₀ ⟨0,0⟩ x i = 0 := by
      simp [(hOld x).1, (hOld x).2]
    simpa only [hZero, integral_zero, sub_zero] using he
  have hS : scalarResidual c z₁ ⟨0,0⟩ = 0 := by
    apply zero_of_compact_pairings (scalarResidual_continuous_of_regular h₁.regularState
      (by rw [show z₁.metric c ⟨0,0⟩ = _ from
        fieldsOfOfferDensity_metric ..]; exact h₁.metric))
    intro q hq hK
    simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] using
      hPair ⟨q,0⟩ ⟨⟨hK,contDiff_infty.mp hq⟩,CompactPotential.zero.2⟩
  have hM (i : Axis) : (fun x => momentumResidual c z₁ ⟨0,0⟩ x i) = 0 := by
    apply zero_of_compact_pairings (momentumResidual_continuous h₁.regularState i)
    intro q hq hK
    let Y : Vector3 := fun j => if j = i then q else 0
    have hY : CompactPotential ⟨0,Y⟩ := by
      refine ⟨CompactPotential.zero.1,fun j => ?_⟩
      by_cases hj : j = i
      · simpa only [Y, ite_eq_left hj] using And.intro hK (contDiff_infty.mp hq)
      · simpa only [Y, ite_eq_right hj, Pi.zero_apply] using CompactPotential.zero.2 j
    simpa only [Y, ite_apply, ite_mul, Pi.zero_apply, zero_mul, zero_add,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hPair ⟨0,Y⟩ hY
  exact fun x => ⟨congrFun hS x,fun i => congrFun (hM i) x⟩

end QG.Scalar.Geometry.AuxiliaryPrice
