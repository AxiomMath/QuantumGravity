import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierGlobalOfferReopen
import QG.Scalar.Geometry.Spacetime.ADMScalarCurrent
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutADM
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryFiniteWave

/-! Recover the canonical fields and multipliers on the actual old and
changed offer slices, with their exact spatial first jets. -/

noncomputable section
open Filter Set Matrix QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian
  QG.Scalar.Geometry
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 4500
set_option maxHeartbeats 2100000

def fieldsOfOfferDensity (c : Constants) (H : Space3 → DensityValues)
    (D : Space3 → DensityRates) (φ : Function3) : Fields where
  q i j x := ((H x).metric i j - kr i j) / c.kappa
  p i j x := c.kappa * (D x).momentum i j
  phi := φ
  pi x := (D x).scalarMomentum

def multipliersOfOfferDensity (H : Space3 → DensityValues) : Potentials :=
  ⟨fun x => (H x).lapseCorrection, fun i x => (H x).shift i⟩

@[simp] theorem fieldsOfOfferDensity_metric (c : Constants) (H : Space3 → DensityValues)
    (D : Space3 → DensityRates) (φ : Function3) :
    (fieldsOfOfferDensity c H D φ).metric c ⟨0,0⟩ = fun x => (H x).metric := by
  ext x i j
  simp only [fieldsOfOfferDensity, Fields.metric, Matrix.of_apply, Pi.zero_apply, add_zero, one_mul]
  field_simp [(kappa_pos c).ne']
  ring

@[simp] theorem fieldsOfOfferDensity_momentum (c : Constants) (H : Space3 → DensityValues)
    (D : Space3 → DensityRates) (φ : Function3) :
    (fieldsOfOfferDensity c H D φ).momentum c ⟨0,0⟩ = fun x => (D x).momentum := by
  ext x i j
  simp only [fieldsOfOfferDensity, Fields.momentum, Matrix.of_apply, Pi.zero_apply, partialD_zero,
    add_zero, Finset.sum_const_zero, mul_zero, sub_zero]
  field_simp [(kappa_pos c).ne']

theorem fieldsOfOfferDensity_values (c : Constants) (H : Space3 → DensityValues)
    (D : Space3 → DensityRates) (φ : Function3) (x : Space3) :
    densityValues c (fieldsOfOfferDensity c H D φ) ⟨0,0⟩ (multipliersOfOfferDensity H) x = H x := by
  simp only [densityValues, fieldsOfOfferDensity_metric, multipliersOfOfferDensity]

structure OfferDensitySpatialJets (H : Space3 → DensityValues) (D : Space3 → DensityRates)
    (φ : Function3) : Prop where
  metric (x : Space3) (k i j : Axis) : partialD (fun y => (H y).metric i j) k x = (D x).metricGrad k i j
  scalar (x : Space3) (i : Axis) : partialD φ i x = (D x).scalarGrad i
  lapse (x : Space3) (i : Axis) : partialD (fun y => (H y).lapseCorrection) i x = (D x).lapseGrad i
  shift (x : Space3) (i j : Axis) : partialD (fun y => (H y).shift j) i x = (D x).shiftGrad i j

theorem OfferDensitySpatialJets.rates {c : Constants} {H : Space3 → DensityValues}
    {D : Space3 → DensityRates} {φ : Function3} (h : OfferDensitySpatialJets H D φ) (x : Space3) :
    densityRates c (fieldsOfOfferDensity c H D φ) ⟨0,0⟩ (multipliersOfOfferDensity H) x = D x := by
  simp only [densityRates, fieldsOfOfferDensity_metric, fieldsOfOfferDensity_momentum, entryD]
  simp only [fieldsOfOfferDensity, multipliersOfOfferDensity, h.metric, h.scalar, h.lapse, h.shift]

theorem offerDensitySpatialJets {c : Constants} {Z : Development} {t : ℝ}
    (hg : ∀ x i j : _, DifferentiableAt ℝ (fun p => Z.1 p i j) (t,x))
    (hφ : ∀ x, DifferentiableAt ℝ Z.2 (t,x))
    (hN : ∀ x, DifferentiableAt ℝ (fun p => lapseOf (Z.1 p)) (t,x))
    (hV : ∀ x i, DifferentiableAt ℝ (fun p => shiftOf (Z.1 p) i) (t,x)) :
    OfferDensitySpatialJets (fun x => offerDensityValues Z (t,x))
      (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x)) := by
  constructor
  · intro x k i j
    exact (ADM.d4_space (hg x i.succ j.succ) k).symm
  · intro x i
    exact (ADM.d4_space (hφ x) i).symm
  · intro x i
    change partialD (fun y => lapseOf (Z.1 (t,y)) - 1) i x = d4 (fun p => lapseOf (Z.1 p)) i.succ (t,x)
    rw [ADM.d4_space (hN x) i]
    have he : DifferentiableAt ℝ (fun y : Space3 => lapseOf (Z.1 (t,y))) x :=
      (hN x).comp x ((differentiableAt_const (c := t)).prodMk differentiableAt_id)
    simp only [partialD, (he.hasFDerivAt.sub_const 1).fderiv]
  · intro x i j
    exact (ADM.d4_space (hV x j) i).symm

theorem reopenedOfferDensitySpatialJets {c : Constants} {v : CarrierData} {Z : Development}
    {t : ℝ} {a : Aux}
    (hOld : OfferDensitySpatialJets (fun x => offerDensityValues Z (t,x))
      (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x)))
    (hg : ∀ (x : Space3) (i j : Axis), DifferentiableAt ℝ (fun y => Z.1 (t,y) i.succ j.succ) x)
    (hφ : Differentiable ℝ (fun x => Z.2 (t,x)))
    (hN : Differentiable ℝ (fun x => lapseOf (Z.1 (t,x))))
    (hV : ∀ j, Differentiable ℝ (fun x => shiftOf (Z.1 (t,x)) j))
    (hq : ∀ j, Differentiable ℝ (v.q j 0))
    (ha : ∀ j, Differentiable ℝ (auxiliarySlot a j)) :
    OfferDensitySpatialJets (reopenedOfferValues c v Z t a) (reopenedOfferRates c v Z t a)
      (fun x => Z.2 (t,x) + v.q sc 0 x) := by
  constructor
  · intro x k i j
    have ge : DifferentiableAt ℝ (fun y => (offerDensityValues Z (t,y)).metric i j) x :=
      hg x i j
    have ae : DifferentiableAt ℝ (fun y => auxiliarySlot a (false,none) y * kr i j) x :=
      (ha _ x).mul_const _
    have he : (fun y => (reopenedOfferValues c v Z t a y).metric i j) =
        (fun y => (offerDensityValues Z (t,y)).metric i j) +
          c.kappa • v.q (tt i j) 0 + (fun y => auxiliarySlot a (false,none) y * kr i j) := by
      funext y
      simp [reopenedOfferValues, DensityValues.shiftBy, restartFreeValueIncrement,
        valuesOfJet, auxiliaryJetAt, auxiliaryJet]
    rw [he]
    simp only [partialD, fderiv_add (ge.add ((hq _ x).const_smul _)) ae,
      fderiv_add ge ((hq _ x).const_smul _), fderiv_const_smul (hq _ x), fderiv_mul_const (ha _ x),
      _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      reopenedOfferRates, DensityRates.shiftBy, restartFreeRateIncrement, ratesOfJet,
      auxiliaryJetAt, auxiliaryJet, one_mul]
    rw [mul_comm (kr i j)]
    exact congrArg (fun z : ℝ => z + c.kappa * (fderiv ℝ (v.q (tt i j) 0) x) (axis k) +
      (fderiv ℝ (auxiliarySlot a (false,none)) x) (axis k) * kr i j) (hOld.metric x k i j)
  · intro x i
    change partialD ((fun y => Z.2 (t,y)) + v.q sc 0) i x = _
    simp only [partialD, fderiv_add (hφ x) (hq sc x), _root_.add_apply,
      reopenedOfferRates, DensityRates.shiftBy, restartFreeRateIncrement, ratesOfJet, one_mul, add_zero]
    exact congrArg (fun z : ℝ => z + (fderiv ℝ (v.q sc 0) x) (axis i)) (hOld.scalar x i)
  · intro x i
    have hn : DifferentiableAt ℝ (fun y => (offerDensityValues Z (t,y)).lapseCorrection) x :=
      (hN x).sub_const _
    have he : (fun y => (reopenedOfferValues c v Z t a y).lapseCorrection) =
        (fun y => (offerDensityValues Z (t,y)).lapseCorrection) + auxiliarySlot a (true,none) := by
      funext y
      simp [reopenedOfferValues, DensityValues.shiftBy, restartFreeValueIncrement,
        valuesOfJet, auxiliaryJetAt, auxiliaryJet]
    rw [he]
    simp only [partialD, fderiv_add hn (ha _ x), _root_.add_apply,
      reopenedOfferRates, DensityRates.shiftBy, restartFreeRateIncrement, ratesOfJet,
      auxiliaryJetAt, auxiliaryJet, Pi.zero_apply, one_mul, add_zero]
    exact congrArg (fun z : ℝ => z + (fderiv ℝ (auxiliarySlot a (true,none)) x) (axis i))
      (hOld.lapse x i)
  · intro x i j
    have hvj : DifferentiableAt ℝ (fun y => (offerDensityValues Z (t,y)).shift j) x := hV j x
    have he : (fun y => (reopenedOfferValues c v Z t a y).shift j) =
        (fun y => (offerDensityValues Z (t,y)).shift j) + auxiliarySlot a (true,some j) := by
      funext y
      simp [reopenedOfferValues, DensityValues.shiftBy, restartFreeValueIncrement,
        valuesOfJet, auxiliaryJetAt, auxiliaryJet]
    rw [he]
    simp only [partialD, fderiv_add hvj (ha _ x), _root_.add_apply,
      reopenedOfferRates, DensityRates.shiftBy, restartFreeRateIncrement, ratesOfJet,
      auxiliaryJetAt, auxiliaryJet, Pi.zero_apply, one_mul, add_zero]
    exact congrArg (fun z : ℝ => z + (fderiv ℝ (auxiliarySlot a (true,some j)) x) (axis i))
      (hOld.shift x i j)

/-- Regularity of the coefficients and canonical momenta of the original
ADM readout on an open spacetime slab. -/
private theorem offerDensityRegularOn {c : Constants} {Z : Development} {J : Set ScalarModel.Four}
    (hJ : IsOpen J)
    (hg : ∀ i j, ContDiffOn ℝ 3 (fun p => Z.1 p i j) J)
    (hφ : ContDiffOn ℝ 3 Z.2 J)
    (hADM : ∀ p ∈ J, CarrierADMPrice (Z.1 p)) :
    (ContDiffOn ℝ 3 (fun p => lapseOf (Z.1 p)) J) ∧
    (∀ i, ContDiffOn ℝ 3 (fun p => shiftOf (Z.1 p) i) J) ∧
    (∀ i j, ContDiffOn ℝ 2 (fun p => (densitized c Z.1 p) i j) J) ∧
    ContDiffOn ℝ 2 (scalarPi Z) J ∧
    (∀ p ∈ J, (densitized c Z.1 p).IsSymm) := by
  let h := fun p => spatialBlock (Z.1 p)
  let N := fun p => lapseOf (Z.1 p)
  let V := fun p => shiftOf (Z.1 p)
  have hN (p : ScalarModel.Four) (hp : p ∈ J) : N p = ADM.blockLapse (Z.1 p) :=
    ((congrArg lapseOf (hADM p hp).2.2.1).trans
      (Energy.lapseOf_assemble _ _ _ (hADM p hp).1 (hADM p hp).2.1))
  obtain ⟨hInv,hBlock,hV⟩ := ADM.contDiffOn_admBlocks hg
    (fun p hp => (hADM p hp).1) (fun p hp => (hADM p hp).2.1)
  have hL : ContDiffOn ℝ 3 N J := hBlock.congr hN
  have hLpos (p : ScalarModel.Four) (hp : p ∈ J) : 0 < N p := hN p hp ▸ (hADM p hp).2.1
  have hG (i j : Axis) : ContDiffOn ℝ 2 (fun p => h p i j) J :=
    (hg i.succ j.succ).of_le (by decide)
  have hD {f : Function4} : ContDiffOn ℝ 3 f J → ∀ k, ContDiffOn ℝ 2 (d4 f k) J :=
    QG.Scalar.Fields.contDiffOn_d4_of_succ (n := 2) hJ
  have hVol : ContDiffOn ℝ 2 (fun p => Real.sqrt (h p).det) J := by
    apply ContDiffOn.sqrt _ (fun p hp => (hADM p hp).1.det_pos.ne')
    simp only [Matrix.det_apply', Fin.prod_univ_three]
    exact ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul (((hG (σ 0) 0).mul (hG (σ 1) 1)).mul (hG (σ 2) 2))
  have hK (i j : Axis) : ContDiffOn ℝ 2 (fun p => Kslice Z.1 p i j) J := by
    have hDg := hD (hg i.succ j.succ)
    have hV₂ (k : Axis) := (hV k).of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)
    exact ((hDg 0).sub (ContDiffOn.sum fun k _ =>
      (((hV₂ k).mul (hDg k.succ)).add ((hG k j).mul (hD (hV k) i.succ))).add
        ((hG i k).mul (hD (hV k) j.succ)))).div
      (contDiffOn_const.mul (hL.of_le (by decide))) (fun p hp => mul_ne_zero (by norm_num) (hLpos p hp).ne')
  have hI (i j : Axis) : ContDiffOn ℝ 2 (fun p => (h p)⁻¹ i j) J := (hInv i j).of_le (by decide)
  have hGsym (p : ScalarModel.Four) (hp : p ∈ J) : (h p).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (hADM p hp).1.1
  have hKsym (p : ScalarModel.Four) (hp : p ∈ J) : (Kslice Z.1 p).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    have he : (fun q => Z.1 q j.succ i.succ) =ᶠ[𝓝 p] fun q => Z.1 q i.succ j.succ :=
      Filter.mem_of_superset (hJ.mem_nhds hp) fun q hq => (hGsym q hq).apply i j
    have hd (k : Index) : d4 (fun q => Z.1 q j.succ i.succ) k p =
        d4 (fun q => Z.1 q i.succ j.succ) k p :=
      congrArg (fun L => L (unit4 k)) (he.fderiv_eq (𝕜 := ℝ))
    simp only [Kslice, Matrix.of_apply, hd]
    congr 2
    apply Finset.sum_congr rfl
    intro k _
    change _ * _ + h p k i * _ + h p j k * _ = _ * _ + h p k j * _ + h p i k * _
    rw [(hGsym p hp).apply i k, (hGsym p hp).apply j k]
    ring
  refine ⟨hL,hV,fun i j => ?_,?_,fun p hp => ?_⟩
  · simp only [densitized, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, dot3, Matrix.mul_apply]
    exact (hVol.div_const c.gamma).mul
      ((ContDiffOn.sum fun k _ => (ContDiffOn.sum fun l _ => (hI i l).mul (hK l k)).mul (hI k j)).sub
        ((ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ => (hI k l).mul (hK k l)).mul (hI i j)))
  · exact (hVol.div (hL.of_le (by decide)) (fun p hp => (hLpos p hp).ne')).mul
      ((hD hφ 0).sub (ContDiffOn.sum fun i _ => ((hV i).of_le (by decide)).mul (hD hφ i.succ)))
  · have hSymmInv : ((h p)⁻¹).IsSymm := (hGsym p hp).inv
    have hTriple : ((h p)⁻¹ * Kslice Z.1 p * (h p)⁻¹).IsSymm := by
      unfold Matrix.IsSymm
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hSymmInv, hKsym p hp, Matrix.mul_assoc]
    exact (hTriple.sub (hSymmInv.smul _)).smul _

/-- Spatial regularity on one actual offer slice, together with the exact
density coefficient and spatial derivative identifications. -/
structure RegularOfferDensity (c : Constants) (H : Space3 → DensityValues)
    (D : Space3 → DensityRates) (φ : Function3) : Prop where
  metric : MatSmooth 3 (fun x => (H x).metric)
  momentum : MatSmooth 2 (fun x => (D x).momentum)
  scalar : ContDiff ℝ 3 φ
  scalarMomentum : ContDiff ℝ 2 (fun x => (D x).scalarMomentum)
  lapse : ContDiff ℝ 3 (fun x => (H x).lapseCorrection)
  shift : ∀ i, ContDiff ℝ 3 (fun x => (H x).shift i)
  metricSymm : ∀ x, (H x).metric.IsSymm
  momentumSymm : ∀ x, (D x).momentum.IsSymm
  detPos : ∀ x, 0 < (H x).metric.det
  jets : OfferDensitySpatialJets H D φ

theorem RegularOfferDensity.regularState {c : Constants} {H : Space3 → DensityValues}
    {D : Space3 → DensityRates} {φ : Function3} (h : RegularOfferDensity c H D φ) :
    RegularState c (fieldsOfOfferDensity c H D φ) ⟨0,0⟩ := by
  have hm := h.metric.of_le (by decide : (1 : ℕ) ≤ 3)
  have hv : ContDiff ℝ 1 (fun x => Real.sqrt (H x).metric.det) := by
    apply ContDiff.sqrt _ (fun x => (h.detPos x).ne')
    simp only [Matrix.det_apply', Fin.prod_univ_three]
    exact ContDiff.sum fun σ _ =>
      contDiff_const.mul (((hm (σ 0) 0).mul (hm (σ 1) 1)).mul (hm (σ 2) 2))
  constructor
  · rw [fieldsOfOfferDensity_metric]
    exact ⟨h.metric.of_le (by decide), h.metricSymm, h.detPos, hv⟩
  · rw [fieldsOfOfferDensity_momentum]
    exact h.momentumSymm
  · rw [fieldsOfOfferDensity_momentum]
    exact h.momentum.of_le (by decide)
  · exact h.scalar.of_le (by decide)
  · exact h.scalarMomentum.of_le (by decide)

/-- Use the canonical offer date in the original first wait. -/
theorem carrierWholeSpace_oldOfferDensity_regular {c : Constants} {ρ t : ℝ}
    {E G : ℝ → Development} (hG : CarrierWholeSpaceSlab c ρ E G)
    (ht : t + 1 ∈ Ioo (-ρ) ρ) (θ : ℝ) :
    let Z := carrierCanonicalDevelopment (G θ)
    RegularOfferDensity c (fun x => offerDensityValues Z (t,x))
      (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x)) := by
  let r : ScalarModel.Four → ScalarModel.Four := fun p => (p.1 + 1,p.2)
  let J := r ⁻¹' carrierSignedSlab ρ
  let Z := carrierCanonicalDevelopment (G θ)
  have hr : ContDiff ℝ 3 r := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hJ : IsOpen J := isOpen_carrierSignedSlab ρ |>.preimage hr.continuous
  have hg (i j : Index) : ContDiffOn ℝ 3 (fun p => Z.1 p i j) J :=
    (hG.metric_three θ i j).comp hr.contDiffOn (mapsTo_preimage ..)
  have hφ : ContDiffOn ℝ 3 Z.2 J :=
    (hG.scalar_three θ).comp hr.contDiffOn (mapsTo_preimage ..)
  have hP (p : ScalarModel.Four) (hp : p ∈ J) : CarrierADMPrice (Z.1 p) := hG.adm θ (r p) hp
  have hx (x : Space3) : (t,x) ∈ J := ⟨ht,mem_univ x⟩
  obtain ⟨hN,hV,hPiTensor,hPiScalar,hS⟩ := offerDensityRegularOn (c := c) hJ hg hφ hP
  have onSlice {n : WithTop ℕ∞} {f : Function4} (h : ContDiffOn ℝ n f J) :
      ContDiff ℝ n (fun x => f (t,x)) :=
    contDiffOn_univ.mp (h.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => hx x))
  refine ⟨fun i j => onSlice (hg i.succ j.succ),fun i j => onSlice (hPiTensor i j),onSlice hφ,
    onSlice hPiScalar,(onSlice hN).sub contDiff_const,fun i => onSlice (hV i),
    fun x => Matrix.isHermitian_iff_isSymm.mp (hP _ (hx x)).1.1,
    fun x => hS _ (hx x),fun x => (hP _ (hx x)).1.det_pos,?_⟩
  exact offerDensitySpatialJets
    (fun x i j => ((hg i j).contDiffAt (hJ.mem_nhds (hx x))).differentiableAt (by decide))
    (fun x => (hφ.contDiffAt (hJ.mem_nhds (hx x))).differentiableAt (by decide))
    (fun x => (hN.contDiffAt (hJ.mem_nhds (hx x))).differentiableAt (by decide))
    (fun x i => ((hV i).contDiffAt (hJ.mem_nhds (hx x))).differentiableAt (by decide))

/-- Add the zero-harmonic data and the actual order-20 auxiliary to the
original offer. The six spatial first-jet slots agree with the reconstructed
canonical fields and multipliers. -/
theorem reopenedOfferDensity_regular {c : Constants} {S ξ t : ℝ} {v : CarrierData}
    {Z : Development} {a : Aux}
    (hOld : RegularOfferDensity c (fun x => offerDensityValues Z (t,x))
      (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x)))
    (hv : RestartInput S ξ v) (ha : ∀ j, ContDiff ℝ 20 (auxiliarySlot a j))
    (hDet : ∀ x, 1 / 2 < (reopenedOfferValues c v Z t a x).metric.det) :
    RegularOfferDensity c (reopenedOfferValues c v Z t a) (reopenedOfferRates c v Z t a)
      (fun x => Z.2 (t,x) + v.q sc 0 x) := by
  have hq (i : Component) : ContDiff ℝ 3 (v.q i 0) := by
    obtain ⟨q,_,hq,_,_⟩ := hv.physical 0 i
    exact hq ▸ q.smooth 3
  have hp (i : Component) : ContDiff ℝ 2 (v.p i 0) := by
    obtain ⟨_,p,_,hp,_,_⟩ := hv.physical 0 i
    exact hp ▸ p.smooth 2
  have hAux (j : AuxiliarySlot) : ContDiff ℝ 3 (auxiliarySlot a j) := (ha j).of_le (by decide)
  have hLong (i j : Axis) : ContDiff ℝ 2 (longitudinal a.1.2 i j) := by
    have hg (k l : Axis) : ContDiff ℝ 2 (partialD (a.1.2 k) l) :=
      partialD_smooth (hAux (false,some k)) l
    exact ((hg j i).add (hg i j)).sub (contDiff_const.mul (ContDiff.sum fun k _ => hg k k))
  have hM (x : Space3) (i j : Axis) :
      (reopenedOfferValues c v Z t a x).metric i j = (offerDensityValues Z (t,x)).metric i j +
        c.kappa * v.q (tt i j) 0 x + auxiliarySlot a (false,none) x * kr i j := by
    simp [reopenedOfferValues, DensityValues.shiftBy, restartFreeValueIncrement, valuesOfJet_at,
      densityValuesDirection, auxiliarySlot]
  have hP (x : Space3) (i j : Axis) :
      (reopenedOfferRates c v Z t a x).momentum i j = (offerDensityRates c Z (t,x)).momentum i j +
        c.kappa⁻¹ * v.p (tt i j) 0 x + longitudinal a.1.2 i j x := by
    simp [reopenedOfferRates, DensityRates.shiftBy, restartFreeRateIncrement, ratesOfJet_at,
      densityRatesDirection]
  have hLapse (x : Space3) : (reopenedOfferValues c v Z t a x).lapseCorrection =
      (offerDensityValues Z (t,x)).lapseCorrection + auxiliarySlot a (true,none) x := by
    simp [reopenedOfferValues, DensityValues.shiftBy, restartFreeValueIncrement, valuesOfJet_at,
      densityValuesDirection, auxiliarySlot]
  have hShift (x : Space3) (i : Axis) : (reopenedOfferValues c v Z t a x).shift i =
      (offerDensityValues Z (t,x)).shift i + auxiliarySlot a (true,some i) x := by
    simp [reopenedOfferValues, DensityValues.shiftBy, restartFreeValueIncrement, valuesOfJet_at,
      densityValuesDirection, auxiliarySlot]
  have hTTq (i j : Axis) : v.q (tt i j) 0 = v.q (tt j i) 0 := congrFun (hv.1.1.1 i j) 0
  have hTTp (i j : Axis) : v.p (tt i j) 0 = v.p (tt j i) 0 := congrFun (hv.1.2.1.1 i j) 0
  refine ⟨fun i j => ?_,fun i j => ?_,hOld.scalar.add (hq sc),?_,?_,fun i => ?_,
    fun x => Matrix.IsSymm.ext fun i j => ?_,fun x => Matrix.IsSymm.ext fun i j => ?_,
    fun x => (by norm_num : (0 : ℝ) < 1 / 2).trans (hDet x),?_⟩
  · simp only [hM]
    exact ((hOld.metric i j).add (contDiff_const.mul (hq (tt i j)))).add ((hAux _).mul contDiff_const)
  · simp only [hP]
    exact ((hOld.momentum i j).add (contDiff_const.mul (hp (tt i j)))).add (hLong i j)
  · simpa only [reopenedOfferRates, DensityRates.shiftBy, restartFreeRateIncrement, ratesOfJet,
      one_mul, mul_zero, add_zero] using hOld.scalarMomentum.add (hp sc)
  · simp only [hLapse]
    exact hOld.lapse.add (hAux _)
  · simp only [hShift]
    exact (hOld.shift i).add (hAux _)
  · rw [hM,hM,(hOld.metricSymm x).apply j i,hTTq j i,show kr j i = kr i j by simp [kr, eq_comm]]
  · rw [hP,hP,(hOld.momentumSymm x).apply j i,hTTp j i]
    simp only [longitudinal, show kr j i = kr i j by simp [kr, eq_comm]]
    rw [add_comm (partialD (a.1.2 i) j x)]
  · have hN : (fun x => lapseOf (Z.1 (t,x))) =
        (fun x => (offerDensityValues Z (t,x)).lapseCorrection) + 1 := by
      funext x
      simp [offerDensityValues]
    exact reopenedOfferDensitySpatialJets hOld.jets
      (fun x i j => ((hOld.metric i j).differentiable (by decide) x))
      (hOld.scalar.differentiable (by decide))
      (hN.symm ▸ (hOld.lapse.add contDiff_const).differentiable (by decide))
      (fun i => (hOld.shift i).differentiable (by decide))
      (fun i => (hq i).differentiable (by decide))
      (fun j => (hAux j).differentiable (by decide))

end QG.Scalar.Geometry.AuxiliaryPrice
