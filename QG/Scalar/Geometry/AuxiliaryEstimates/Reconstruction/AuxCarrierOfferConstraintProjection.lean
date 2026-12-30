import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferSlice
import QG.Scalar.Fields.Peierls.WaitAuxiliaryOffshellConstraints
import QG.Scalar.Fields.Peierls.WaitLegendreMomentum
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalDates

/-! Reverse the normal and mixed projections on the developed ADM slice. -/

noncomputable section
open Filter Set Matrix QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian
  QG.Geometry.SpatialSimilarity QG.Scalar.Geometry
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice

open ADM
open private fieldEq_physicalDates from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalDates
open private traceAdjust_smul from QG.Scalar.Geometry.Spacetime.HarmonicEinstein

set_option maxRecDepth 4500
set_option maxHeartbeats 2500000

private theorem offerGamma_pos (c : Constants) : 0 < c.gamma := by
  unfold Constants.gamma
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) c.gravity

private theorem fieldEq_of_metric_germ (c : Constants) {g k : Metric4} {φ : Function4}
    {p : ScalarModel.Four} (h : g =ᶠ[𝓝 p] k) :
    fieldEq c g φ p = fieldEq c k φ p := by
  have hΓ (a i j : Index) : (fun q => connection g q a i j) =ᶠ[𝓝 p] fun q => connection k q a i j := by
    have hd (k₀ a b : Index) : d4 (fun q => g q a b) k₀ =ᶠ[𝓝 p] d4 (fun q => k q a b) k₀ :=
      (h.fun_comp fun A => A a b).fderiv.fun_comp fun L => L (unit4 k₀)
    have hD : ∀ᶠ q in 𝓝 p, ∀ k₀ a b : Index, d4 (fun r => g r a b) k₀ q =
        d4 (fun r => k r a b) k₀ q :=
      eventually_all.mpr fun k₀ => eventually_all.mpr fun a => eventually_all.mpr fun b => hd k₀ a b
    filter_upwards [h,hD] with q hq hqD
    simp only [connection, hq, hqD]
  have hΓD (a i j k₀ : Index) :
      d4 (fun q => connection g q a i j) k₀ p = d4 (fun q => connection k q a i j) k₀ p :=
    congrArg (fun L : ScalarModel.Four →L[ℝ] ℝ => L (unit4 k₀)) ((hΓ a i j).fderiv_eq (𝕜 := ℝ))
  have hΓ₀ (a i j : Index) : connection g p a i j = connection k p a i j := (hΓ a i j).eq_of_nhds
  have hR : ScalarModel.ricci g p = ScalarModel.ricci k p := by
    simp only [ScalarModel.ricci, ScalarModel.riemann, hΓD, hΓ₀]
  simp only [ScalarModel.fieldEq, ein, hR, ScalarModel.stress, raise, box, hΓ₀, h.eq_of_nhds]

/-- In an ADM chart, the physical momentum readout is the Legendre transform
of the second fundamental form. -/
theorem offerSecondForm_eq_canonical (c : Constants) (g : Metric4) (p : ScalarModel.Four)
    (hPos : (spatialBlock (g p)).PosDef) (hLapse : lapseOf (g p) = blockLapse (g p))
    (i j : Axis) :
    secondForm (fun q => spatialBlock (g q)) (fun q => blockLapse (g q))
      (fun k q => shiftOf (g q) k) p i j =
      canonicalSecondForm c.gamma (spatialBlock (g p)) (densitized c g p) i j := by
  let h (q : ScalarModel.Four) := spatialBlock (g q)
  let N (q : ScalarModel.Four) := blockLapse (g q)
  let V (k : Axis) (q : ScalarModel.Four) := shiftOf (g q) k
  have hs : (h p).IsSymm := Matrix.isHermitian_iff_isSymm.mp hPos.1
  have hForm : Kslice g p i j = secondForm h N V p i j := by
    have hsum : (∑ k, (V k p * d4 (fun q => h q i j) k.succ p +
        h p k j * d4 (V k) i.succ p + h p i k * d4 (V k) j.succ p)) =
        (∑ k, V k p * d4 (fun q => h q i j) k.succ p) +
        (∑ k, h p j k * d4 (V k) i.succ p) +
        (∑ k, h p i k * d4 (V k) j.succ p) := by
      simp only [Finset.sum_add_distrib, hs.apply j _]
    unfold Kslice secondForm lapseCurvature normalD shiftLower
    rw [hLapse]
    change (d4 (fun q => h q i j) 0 p -
      ∑ k, (V k p * d4 (fun q => h q i j) k.succ p +
        h p k j * d4 (V k) i.succ p + h p i k * d4 (V k) j.succ p)) /
      (2 * N p) = (_ - _ - _) / 2 / N p
    rw [hsum]
    ring
  change secondForm h N V p i j = canonicalSecondForm c.gamma (h p) (densitized c g p) i j
  rw [← hForm]
  have hTrace : dot3 (h p)⁻¹ (Kslice g p) = ((h p)⁻¹ * Kslice g p).trace := by
    rw [dot3_trace, hs.inv.eq]
  have hLeg : densitized c g p = legendreMomentum c.gamma (h p) (Kslice g p) := by
    change _ • (_ - dot3 (h p)⁻¹ (Kslice g p) • (h p)⁻¹) = _
    rw [hTrace]
    rfl
  rw [hLeg, canonicalSecondForm_legendreMomentum _ _ _ (offerGamma_pos c).ne' hPos]

/-- The four constraints follow on the original whole-space first wait
at the same canonical date used in the offer. -/
theorem carrierWholeSpace_oldOffer_admEquations {c : Constants} {ρ t : ℝ}
    {E G : ℝ → Development} (hG : CarrierWholeSpaceSlab c ρ E G)
    (ht : t+1 ∈ Ioo (-ρ) ρ) (θ : ℝ) :
    let Z := carrierCanonicalDevelopment (G θ)
    (fieldsOfOfferDensity c (fun x => offerDensityValues Z (t,x))
      (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x))).AdmEquations c ⟨0,0⟩ := by
  let r : ScalarModel.Four → ScalarModel.Four := fun p => (p.1+1,p.2)
  let J := r ⁻¹' carrierSignedSlab ρ
  let Z := carrierCanonicalDevelopment (G θ)
  let h (p : ScalarModel.Four) := spatialBlock (Z.1 p)
  let N (p : ScalarModel.Four) := blockLapse (Z.1 p)
  let V (j : Axis) (p : ScalarModel.Four) := shiftOf (Z.1 p) j
  let z := fieldsOfOfferDensity c (fun x => offerDensityValues Z (t,x))
    (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x))
  have hr : ContDiff ℝ 3 r := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hJ : IsOpen J := (isOpen_carrierSignedSlab ρ).preimage hr.continuous
  have hg (i j : Index) : ContDiffOn ℝ 3 (fun p => Z.1 p i j) J :=
    (hG.metric_three θ i j).comp hr.contDiffOn (mapsTo_preimage ..)
  have hP (p : ScalarModel.Four) (hp : p ∈ J) : CarrierADMPrice (Z.1 p) := hG.adm θ (r p) hp
  have hx (x : Space3) : (t,x) ∈ J := ⟨ht,mem_univ x⟩
  have hSpatial (p : ScalarModel.Four) (hp : p ∈ J) : (h p).PosDef := (hP p hp).1
  have hN (p : ScalarModel.Four) (hp : p ∈ J) : 0 < N p := (hP p hp).2.1
  have hEq (p : ScalarModel.Four) (hp : p ∈ J) : Z.1 p = admMetric h N V p := (hP p hp).2.2.1
  obtain ⟨_,hNC,hVC⟩ := contDiffOn_admBlocks hg hSpatial hN
  have H (x : Space3) : RegularADM h N V (t,x) :=
    ⟨fun i j => ((hg i.succ j.succ).contDiffAt (hJ.mem_nhds (hx x))).of_le (by decide),
      (hNC.contDiffAt (hJ.mem_nhds (hx x))).of_le (by decide),
      fun j => ((hVC j).contDiffAt (hJ.mem_nhds (hx x))).of_le (by decide),
      Filter.mem_of_superset (hJ.mem_nhds (hx x)) fun p hp => ⟨hSpatial p hp,hN p hp⟩⟩
  have hLapse (p : ScalarModel.Four) (hp : p ∈ J) : lapseOf (Z.1 p) = N p := by
    rw [hEq p hp]
    exact Energy.lapseOf_assemble _ _ _ (hSpatial p hp) (hN p hp)
  have hReg := carrierWholeSpace_oldOfferDensity_regular hG ht θ
  have hReg₀ := hReg.regularState
  have hh : (fun y => h (t,y)) = z.metric c ⟨0,0⟩ :=
    (fieldsOfOfferDensity_metric c (fun x => offerDensityValues Z (t,x))
      (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x))).symm
  have hMom (x : Space3) : z.momentum c ⟨0,0⟩ x = densitized c Z.1 (t,x) :=
    congrFun (fieldsOfOfferDensity_momentum c (fun y => offerDensityValues Z (t,y))
      (fun y => offerDensityRates c Z (t,y)) (fun y => Z.2 (t,y))) x
  have hK (x : Space3) (i j : Axis) :
      secondForm h N V (t,x) i j =
        canonicalSecondForm c.gamma (h (t,x)) (z.momentum c ⟨0,0⟩ x) i j := by
    rw [hMom x]
    exact offerSecondForm_eq_canonical c Z.1 (t,x) (hSpatial _ (hx x)) (hLapse _ (hx x)) i j
  have hφ (x : Space3) (i : Axis) : d4 Z.2 i.succ (t,x) = partialD z.phi i x :=
    (hReg.jets.scalar x i).symm
  have hφN (x : Space3) :
      normalD V Z.2 (t,x) = N (t,x) * (z.pi x / Real.sqrt (h (t,x)).det) := by
    change normalD V Z.2 (t,x) = N (t,x) * (scalarPi Z (t,x) / Real.sqrt (h (t,x)).det)
    unfold scalarPi
    rw [hLapse _ (hx x)]
    change _ = N (t,x) * (Real.sqrt (h (t,x)).det / N (t,x) * _ / Real.sqrt (h (t,x)).det)
    have hvol := (Real.sqrt_pos.mpr (hSpatial _ (hx x)).det_pos).ne'
    field_simp [(hN _ (hx x)).ne',hvol]
    rfl
  change z.AdmEquations c ⟨0,0⟩
  intro x
  let K := admMetric h N V
  have hFieldZ : fieldEq c Z.1 Z.2 (t,x) = 0 := by
    have hDate : carrierCanonicalDevelopment (G θ) = carrierAtPhysicalDates (G θ) := by
      apply Prod.ext <;> funext p <;> simp [carrierCanonicalDevelopment, carrierAtPhysicalDates, Prod.add_def]
    rw [show Z = carrierAtPhysicalDates (G θ) from hDate, fieldEq_physicalDates]
    have he : ((t,x) : ScalarModel.Four) + (1,0) = (t+1,x) := by ext <;> simp
    rw [he]
    exact hG.equation θ (t+1,x) ⟨ht,mem_univ x⟩
  have hGerm : Z.1 =ᶠ[𝓝 (t,x)] K :=
    Filter.mem_of_superset (hJ.mem_nhds (hx x)) hEq
  have hField : fieldEq c K Z.2 (t,x) = 0 :=
    (fieldEq_of_metric_germ c hGerm).symm.trans hFieldZ
  have hRic := (Gauge.ricci_eq_scalarDyad_of_fieldEq (H x).metric_unit
    (H x).symmetry.self_of_nhds hField).1
  have hEin : ein K (t,x) = (c.gamma / 2) • ScalarModel.stress K Z.2 (t,x) := by
    change traceAdjust (K (t,x)) (ScalarModel.ricci K (t,x)) =
      (c.gamma / 2) • traceAdjust (K (t,x)) (scalarDyad Z.2 (t,x))
    rw [hRic, traceAdjust_smul]
  let Q := admFrame V (t,x)
  have hNormal := (H x).normalEinstein_sub_stress_eq_constraint c z ⟨0,0⟩ hh
    (hReg₀.symmetric x) (hK x) (hφ x) (hφN x)
  dsimp only at hNormal
  rw [hEin, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, sub_self] at hNormal
  have hFramedRicci (j : Axis) : (Qᵀ * ScalarModel.ricci K (t,x) * Q) 0 j.succ =
      (c.gamma / 2) * (normalD V Z.2 (t,x) * d4 Z.2 j.succ (t,x)) := by
    rw [hRic, Matrix.mul_smul, Matrix.smul_mul, show Qᵀ * scalarDyad Z.2 (t,x) * Q = _ from frameScalarDyad]
    rfl
  have hMixed (j : Axis) := (H x).ricciMixed_sub_matter_eq_constraint c z ⟨0,0⟩ hh
    (hReg₀.metric.smooth.of_le (by decide)) hReg₀.momentum hReg₀.symmetric
    (fun y => congrFun hh y ▸ hSpatial (t,y) (hx y)) hK (hφ x) (hφN x) j
  have hVol : Real.sqrt (h (t,x)).det ≠ 0 := (Real.sqrt_pos.mpr (hSpatial _ (hx x)).det_pos).ne'
  have hDen : (2 : ℝ) * Real.sqrt (h (t,x)).det ≠ 0 := mul_ne_zero two_ne_zero hVol
  have hCoe (a : ℝ) (ha : a ≠ 0) : a * c.gamma / (2 * Real.sqrt (h (t,x)).det) ≠ 0 :=
    div_ne_zero (mul_ne_zero ha (offerGamma_pos c).ne') hDen
  have hn := (hN _ (hx x)).ne'
  refine ⟨(mul_eq_zero.mp hNormal.symm).resolve_left (hCoe _ (neg_ne_zero.mpr (pow_ne_zero _ hn))), fun j => ?_⟩
  have hM := hMixed j
  change (Qᵀ * ScalarModel.ricci K (t,x) * Q) 0 j.succ -
      (c.gamma / 2) * (normalD V Z.2 (t,x) * d4 Z.2 j.succ (t,x)) = _ at hM
  rw [hFramedRicci, sub_self] at hM
  exact (mul_eq_zero.mp hM.symm).resolve_left (hCoe _ (neg_ne_zero.mpr hn))

end QG.Scalar.Geometry.AuxiliaryPrice
