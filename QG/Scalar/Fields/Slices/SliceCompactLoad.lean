import QG.Scalar.Fields.Slices.SliceAuxiliaryLoadBase
import QG.Scalar.Geometry.Dirichlet.PerturbIntegration
import QG.Scalar.Fields.Slices.CompactSliceSchwartz
import QG.Canonical.RegularSlices

/-! Transfer the exact compact observation load through the elliptic test operator. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff BoundedContinuousFunction InnerProductSpace Matrix.Norms.Frobenius
namespace QG.Scalar.Fields
open ScalarModel QG.Geometry Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private theorem scalarL2_inner_integral (q b : Test) :
    ⟪scalarL2 q, scalarL2 b⟫_ℝ = ∫ r, q r * b r := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [q.coeFn_toLp 2 volume, b.coeFn_toLp 2 volume] with r hq hb
  change ⟪q.toLp 2 volume r, b.toLp 2 volume r⟫_ℝ = _
  rw [hq,hb,Real.inner_apply,mul_comm]

private theorem ellipticTest_move (q b : Test) :
    (∫ r, ellipticTest q r * b r) = ∫ r, q r * ellipticTest b r := by
  rw [← scalarL2_inner_integral, ← scalarL2_inner_integral, real_inner_comm,
    ← ellipticTest_pairing, ← ellipticTest_pairing]
  exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _

/-- A finite sum of compact smooth spatial value loads extends after the
elliptic test operator. The operator is applied to the coefficient. -/
theorem sliceEllipticLoad_of_spatial_tests (L : FieldInput →L[ℝ] ℝ)
    (a : AuxiliarySlot → Test)
    (h : ∀ b : TestAux, L (0, includeAux 2 b) =
      ∑ i : AuxiliarySlot, ∫ r, a i r * testSlot i b r) :
    SliceEllipticLoad L := by
  let S (i : AuxiliarySlot) : Auxiliary 2 →L[ℝ] ℝ :=
    weightedValue (ellipticTest (a i)) (ellipticTest (a i)).integrable ∘L
      scalarDerivativeBCF [] (by simp) ∘L slot i
  refine ⟨∑ i, S i, fun b => ?_⟩
  rw [h]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (∫ r, ellipticTest (a i) r *
    scalarDerivativeBCF [] (by simp) (slot i (includeAux 2 b)) r) = _
  have hi : testSlot i (ellipticAux b) = ellipticTest (testSlot i b) := by
    rcases i with ⟨(_ | _), (_ | _)⟩ <;> rfl
  rw [slot_test, scalarDerivativeBCF_test, hi]
  exact ellipticTest_move (a i) (testSlot i b)

private abbrev AuxValues := AuxiliarySlot → ℝ

private def auxValuesAt (u : Auxiliary 2) (r : Space3) : AuxValues :=
  fun i => scalarValue r (slot i u)

private theorem auxValuesAt_continuous (u : Auxiliary 2) : Continuous (auxValuesAt u) :=
  continuous_pi fun i => (scalarDerivativeBCF [] (by simp) (slot i u)).continuous

private theorem auxValuesAt_test (u : TestAux) (r : Space3) (i : AuxiliarySlot) :
    auxValuesAt (includeAux 2 u) r i = testSlot i u r := by
  rw [auxValuesAt, slot_test, scalarValue_test]

private def spatialSourceObservation {c : Constants} (B : StationaryEnergy c)
    (y : Amp) (J : Source) (t : ℝ) (z : Space3 × AuxValues) : ℝ :=
  let a := B.lift y
  let r := z.1
  let v := z.2
  let h := Matrix.of fun i j => spatialMetric c y a r i j + v (false,none) * kr i j
  let N := (1 + a.2.1 r) + v (true,none)
  let V := fun i => a.2.2 i r + v (true,some i)
  let ρ := massElement (liftMetric c y a r)
  (contract (J.1 (t,r)) (ScalarModel.assemble h N V) + J.2 (t,r) * position y sc r) * ρ

private theorem position_smooth_slice {y : Amp} (hy : SmoothEnergy y) (i : Component) :
    ContDiff ℝ ∞ (position y i) := by
  have h := position_contDiffOn_of_coordinates (I := Set.univ) (f := fun _ => y)
    (fun _ _ => hy) (fun _ => contDiff_const.contDiffOn) i
  rw [Set.univ_prod_univ, contDiffOn_univ] at h
  exact h.comp (f := fun r : Space3 => ((0 : ℝ), r)) (contDiff_const.prodMk contDiff_id)

private theorem spatialSourceObservation_smooth {c : Constants} (B : StationaryEnergy c)
    {y : Amp} (hy : inBall B.radius y) (hys : SmoothEnergy y)
    {g : Metric4} {φ : Function4} {I : Set ℝ} {J : Source} (hJ : CompleteSource g φ I J)
    (t : ℝ) : ContDiff ℝ ∞ (spatialSourceObservation B y J t) := by
  let a := B.lift y
  have hstat := (B.constrained y hy hys).1
  have hu : ContDiff ℝ ∞ a.1.1 := contDiff_infty.mpr
    (hstat.regular _ (auxiliarySlot_mem a (false,none))).1
  have hn : ContDiff ℝ ∞ a.2.1 := contDiff_infty.mpr
    (hstat.regular _ (auxiliarySlot_mem a (true,none))).1
  have hV (i : Axis) : ContDiff ℝ ∞ (a.2.2 i) := contDiff_infty.mpr
    (hstat.regular _ (auxiliarySlot_mem a (true,some i))).1
  have hh (i j : Axis) : ContDiff ℝ ∞ (fun r => spatialMetric c y a r i j) :=
    ((contDiff_const.add hu).mul contDiff_const).add
      (contDiff_const.mul (position_smooth_slice hys (tt i j)))
  have hρ := (physicalSliceValues_smooth B hy hys).1
  let h (z : Space3 × AuxValues) := Matrix.of fun i j =>
    spatialMetric c y a z.1 i j + z.2 (false,none) * kr i j
  let n (z : Space3 × AuxValues) := (1 + a.2.1 z.1) + z.2 (true,none)
  let V (z : Space3 × AuxValues) (i : Axis) := a.2.2 i z.1 + z.2 (true,some i)
  have ha₀ (i : AuxiliarySlot) : ContDiff ℝ ∞ (fun z : Space3 × AuxValues => z.2 i) :=
    (contDiff_pi.mp contDiff_snd) i
  have hh' (i j : Axis) : ContDiff ℝ ∞ (fun z => h z i j) :=
    ((hh i j).comp contDiff_fst).add ((ha₀ _).mul contDiff_const)
  have hn' : ContDiff ℝ ∞ n := (contDiff_const.add (hn.comp contDiff_fst)).add (ha₀ _)
  have hV' (i : Axis) : ContDiff ℝ ∞ (fun z => V z i) :=
    ((hV i).comp contDiff_fst).add (ha₀ _)
  have hb (i : Axis) : ContDiff ℝ ∞ (fun z => ∑ j, h z i j * V z j) :=
    ContDiff.sum fun j _ => (hh' i j).mul (hV' j)
  have hM (i j : Index) : ContDiff ℝ ∞ (fun z => ScalarModel.assemble (h z) (n z) (V z) i j) := by
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact (hn'.pow 2).neg.add (ContDiff.sum fun k _ => (hb k).mul (hV' k))
    · exact hb _
    · exact hb _
    · exact hh' _ _
  let τ (z : Space3 × AuxValues) : ScalarModel.Four := (t,z.1)
  have hτ : ContDiff ℝ ∞ τ := contDiff_const.prodMk contDiff_fst
  have hJ₁ : ContDiff ℝ ∞ (J.1 ∘ τ) := (contDiff_infty.mpr hJ.1.2.1).comp hτ
  have hJ₂ : ContDiff ℝ ∞ (J.2 ∘ τ) := (contDiff_infty.mpr hJ.2.2.1).comp hτ
  have hentry (i j : Index) : ContDiff ℝ ∞ (fun z : Space3 × AuxValues => J.1 (t,z.1) i j) := by
    let E : Tensor →L[ℝ] ℝ :=
      ({ toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        Tensor →ₗ[ℝ] ℝ).toContinuousLinearMap
    exact E.contDiff.comp hJ₁
  exact ((ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hentry i j).mul (hM i j)).add
    (hJ₂.mul ((position_smooth_slice hys sc).comp contDiff_fst))).mul (hρ.comp contDiff_fst)

private theorem spatialSourceObservation_aux_line {c : Constants} (B : StationaryEnergy c)
    {y : Amp} (J : Source) (t : ℝ) (u : Auxiliary 2)
    (s : ℝ) (r : Space3) :
    spatialSourceObservation B y J t (r, s • auxValuesAt u r) =
      (contract (J.1 (t,r)) (liftMetric c y (realizeAux (B.w (coordinates 2 y) + s • u)) r) +
        J.2 (t,r) * position y sc r) * massElement (liftMetric c y (B.lift y) r) := by
  rw [realizeAux_line]
  have h : (Matrix.of fun i j => spatialMetric c y (B.lift y) r i j +
      (s * scalarValue r (slot (false,none) u)) * kr i j) =
      spatialMetric c y (B.lift y + s • realizeAux u) r := by
    ext i j
    change (1 + (B.lift y).1.1 r) * kr i j + c.kappa * position y (tt i j) r +
      (s * scalarValue r (slot (false,none) u)) * kr i j =
      (1 + ((B.lift y).1.1 r + s * scalarValue r (slot (false,none) u))) * kr i j +
        c.kappa * position y (tt i j) r
    ring
  have hmetric : ScalarModel.assemble
      (Matrix.of fun i j => spatialMetric c y (B.lift y) r i j +
        (s * scalarValue r (slot (false,none) u)) * kr i j)
      ((1 + (B.lift y).2.1 r) + s * scalarValue r (slot (true,none) u))
      (fun i => (B.lift y).2.2 i r + s * scalarValue r (slot (true,some i) u)) =
      liftMetric c y (B.lift y + s • realizeAux u) r := by
    rw [h]
    congr 1
    exact add_assoc (1 : ℝ) ((B.lift y).2.1 r) (s * scalarValue r (slot (true,none) u))
  exact congrArg (fun M => (contract (J.1 (t,r)) M + J.2 (t,r) * position y sc r) *
    massElement (liftMetric c y (B.lift y) r)) hmetric

/-- The spatial value coefficient of the auxiliary observation load. -/
def sliceAuxiliaryValueCoefficient {c : Constants} (B : StationaryEnergy c)
    (y : Amp) (J : Source) (t : ℝ) (i : AuxiliarySlot) (r : Space3) : ℝ :=
  fderiv ℝ (spatialSourceObservation B y J t) (r,0) (0,Pi.single i 1)

private theorem strongSliceLoad_aux_spatial_coefficients_schwartz {c : Constants} (B : StationaryEnergy c)
    {g : Metric4} {φ : Function4} {I : Set ℝ} {J : Source} (hJ : CompleteSource g φ I J)
    (t : ℝ) {y : Amp} (hy : inBall B.radius y) (hys : SmoothEnergy y)
    (hm : ∀ i j, Integrable (sliceWeight J t
      (fun r => massElement (liftMetric c y (B.lift y) r)) i j))
    (hs : Integrable (sliceScalarWeight J t (fun r => massElement (liftMetric c y (B.lift y) r)))) :
    ∃ a : AuxiliarySlot → Test,
      (∀ i r, a i r = sliceAuxiliaryValueCoefficient B y J t i r) ∧
      ∀ b : TestAux, strongSliceLoad B J t
      (fun r => massElement (liftMetric c y (B.lift y) r)) hm hs (coordinates 2 y)
        (0,includeAux 2 b) =
      ∑ i : AuxiliarySlot, ∫ r, a i r * testSlot i b r := by
  classical
  let ρ := fun r => massElement (liftMetric c y (B.lift y) r)
  let P : FieldInput := (coordinates 2 y, B.w (coordinates 2 y))
  let Q := spatialSourceObservation B y J t
  let K : Set Space3 := Prod.snd '' locus J
  let w (i : AuxiliarySlot) (r : Space3) : ℝ :=
    fderiv ℝ Q (r,0) (0, Pi.single i 1)
  have hK : IsCompact K := (hJ.1.1.union hJ.2.1).image continuous_snd
  have hQ := spatialSourceObservation_smooth B hy hys hJ t
  have hD : ContDiff ℝ ∞ (fderiv ℝ Q) := hQ.fderiv_right (by simp)
  have hzero (r : Space3) (hr : r ∉ K) (v : AuxValues) : Q (r,v) = 0 := by
    obtain ⟨hm,hs⟩ := source_off_locus (J := J)
      (show (t,r) ∉ locus J from fun h => hr ⟨(t,r),h,rfl⟩)
    simp [Q, spatialSourceObservation, contract, hm, hs]
  have hwzero (i : AuxiliarySlot) (r : Space3) (hr : r ∉ K) : w i r = 0 := by
    let line := fun s : ℝ => (r, s • (Pi.single i 1 : AuxValues))
    have hline : HasDerivAt line ((0,Pi.single i 1) : Space3 × AuxValues) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) r).prodMk
        ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i 1 : AuxValues))
      rwa [one_smul] at h
    have h0 : line 0 = (r,0) := by simp [line]
    have h := ((hQ.differentiable (by simp) (r,0)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hline h0.symm)
    exact (h.congr_of_eventuallyEq (.of_forall fun s => (hzero r hr _).symm)).unique
      (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hw (i : AuxiliarySlot) : ContDiff ℝ ∞ (w i) :=
    (hD.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
  have hws (i : AuxiliarySlot) : HasCompactSupport (w i) := HasCompactSupport.intro hK (hwzero i)
  let a (i : AuxiliarySlot) : Test := (hws i).toSchwartzMap (hw i)
  refine ⟨a, fun _ _ => rfl, ?_⟩
  intro b
  let u := includeAux 2 b
  let V := auxValuesAt u
  let D (s : ℝ) (r : Space3) := fderiv ℝ Q (r,s • V r) (0,V r)
  let O (s : ℝ) (r : Space3) := Q (r,s • V r)
  have hV := auxValuesAt_continuous u
  have hO : Continuous (fun z : ℝ × Space3 => O z.1 z.2) :=
    hQ.continuous.comp (continuous_snd.prodMk (continuous_fst.smul (hV.comp continuous_snd)))
  have hDc : Continuous (fun z : ℝ × Space3 => D z.1 z.2) :=
    ((hD.continuous.comp (continuous_snd.prodMk (continuous_fst.smul (hV.comp continuous_snd)))).clm_apply
      (continuous_const.prodMk (hV.comp continuous_snd)))
  have hder (r : Space3) (s : ℝ) : HasDerivAt (fun z => O z r) (D s r) s := by
    have hline : HasDerivAt (fun z : ℝ => (r,z • V r)) (0,V r) s := by
      have h := (hasDerivAt_const s r).prodMk ((hasDerivAt_id' s).smul_const (V r))
      rwa [one_smul] at h
    exact ((hQ.differentiable (by simp) (r,s • V r)).hasFDerivAt.comp_hasDerivAt s hline)
  have hg (s : ℝ) (r : Space3) (hr : r ∉ K) : O s r = 0 := hzero r hr (s • V r)
  have hderInt := compact_integral_hasDerivAt hK (show (0 : ℝ) ∈ Set.Ioo (-1) 1 by norm_num)
    hO.continuousOn hDc.continuousOn (fun r _ s _ => hder r s)
  have hderWhole : HasDerivAt (fun s => ∫ r, O s r) (∫ r in K, D 0 r) 0 :=
    hderInt.congr_of_eventuallyEq (.of_forall fun s =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero (hg s)).symm)
  let ray := fun s : ℝ => P + s • ((0,u) : FieldInput)
  have hray : HasDerivAt ray (0,u) 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const ((0,u) : FieldInput)).const_add P
    rwa [one_smul] at h
  have h0 : ray 0 = P := by simp [ray]
  have hload := ((strongSliceReading_contDiff c J t ρ hm hs).differentiable
    (by simp) P).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hray h0.symm
  have hval : (fun s => ∫ r, O s r) =ᶠ[𝓝 0] (strongSliceReading c J t ρ hm hs ∘ ray) := by
    apply Filter.Eventually.of_forall
    intro s
    have hcoords : ray s = (coordinates 2 y, B.w (coordinates 2 y) + s • u) := by
      apply Prod.ext
      · change coordinates 2 y + s • (0 : Phase) = coordinates 2 y
        simp
      · rfl
    change _ = strongSliceReading c J t ρ hm hs (ray s)
    rw [hcoords, strongSliceReading_eq _ _ _ _ _ _ hys]
    exact integral_congr_ae (.of_forall (spatialSourceObservation_aux_line B J t u s))
  have he := (hload.congr_of_eventuallyEq hval).unique hderWhole
  change fderiv ℝ (strongSliceReading c J t ρ hm hs) P (0,u) = _
  rw [he]
  have hDsum (r : Space3) : D 0 r = ∑ i : AuxiliarySlot, w i r * testSlot i b r := by
    have hv : (∑ i : AuxiliarySlot, V r i • (Pi.single i 1 : AuxValues)) = V r := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · simp
    change fderiv ℝ Q (r, (0 : ℝ) • V r) (0,V r) = _
    rw [zero_smul, ← hv]
    have hsum :
        ((0, ∑ i : AuxiliarySlot, V r i • (Pi.single i 1 : AuxValues)) : Space3 × AuxValues) =
          ∑ i : AuxiliarySlot, V r i • ((0,Pi.single i 1) : Space3 × AuxValues) := by
      simp [Prod.fst_sum, Prod.snd_sum, Prod.ext_iff]
    rw [hsum, map_sum]
    simp only [map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by
      change auxValuesAt (includeAux 2 b) r i * w i r = _
      rw [auxValuesAt_test,mul_comm]
  have hT (i : AuxiliarySlot) : Integrable (fun r => w i r * testSlot i b r) :=
    ((a i).memLp 2 volume).integrable_mul ((testSlot i b).memLp 2 volume)
  calc
    (∫ r in K, D 0 r) = ∫ r, ∑ i : AuxiliarySlot, w i r * testSlot i b r := by
      simp_rw [hDsum]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro r hr
      exact Finset.sum_eq_zero fun i _ => by rw [hwzero i r hr, zero_mul]
    _ = _ := integral_finsetSum _ fun i _ => hT i

/-- The exact auxiliary observation load has a strong elliptic test pullback.
Compact support is retained by differentiating in the auxiliary value variables. -/
theorem strongSliceLoad_elliptic {c : Constants} (B : StationaryEnergy c)
    {g : Metric4} {φ : Function4} {I : Set ℝ} {J : Source} (hJ : CompleteSource g φ I J)
    (t : ℝ) {y : Amp} (hy : inBall B.radius y) (hys : SmoothEnergy y)
    (hm : ∀ i j, Integrable (sliceWeight J t
      (fun r => massElement (liftMetric c y (B.lift y) r)) i j))
    (hs : Integrable (sliceScalarWeight J t (fun r => massElement (liftMetric c y (B.lift y) r)))) :
    SliceEllipticLoad (strongSliceLoad B J t
      (fun r => massElement (liftMetric c y (B.lift y) r)) hm hs (coordinates 2 y)) := by
  obtain ⟨a, _, h⟩ := strongSliceLoad_aux_spatial_coefficients_schwartz B hJ t hy hys hm hs
  exact sliceEllipticLoad_of_spatial_tests _ a h

/-- The exact compact auxiliary observation load pairs its smooth spatial
value coefficients with the auxiliary test slots. -/
theorem strongSliceLoad_aux_spatial_coefficients {c : Constants} (B : StationaryEnergy c)
    {g : Metric4} {φ : Function4} {I : Set ℝ} {J : Source} (hJ : CompleteSource g φ I J)
    (t : ℝ) {y : Amp} (hy : inBall B.radius y) (hys : SmoothEnergy y)
    (hm : ∀ i j, Integrable (sliceWeight J t
      (fun r => massElement (liftMetric c y (B.lift y) r)) i j))
    (hs : Integrable (sliceScalarWeight J t (fun r => massElement (liftMetric c y (B.lift y) r)))) :
    ∀ b : TestAux, strongSliceLoad B J t
      (fun r => massElement (liftMetric c y (B.lift y) r)) hm hs (coordinates 2 y)
        (0,includeAux 2 b) =
      ∑ i : AuxiliarySlot, ∫ r, sliceAuxiliaryValueCoefficient B y J t i r * testSlot i b r := by
  obtain ⟨a, ha, h⟩ := strongSliceLoad_aux_spatial_coefficients_schwartz B hJ t hy hys hm hs
  intro b
  simpa only [ha] using h b

private def jointAuxObservation {c : Constants} (B : StationaryEnergy c)
    (y : ℝ → Amp) (J : Source) (p : ScalarModel.Four × AuxValues) : ℝ :=
  spatialSourceObservation B (y p.1.1) J p.1.1 (p.1.2,p.2)

private theorem jointAuxObservation_off {c : Constants} (B : StationaryEnergy c)
    (y : ℝ → Amp) (J : Source) (p : ScalarModel.Four × AuxValues) (h : p.1 ∉ locus J) :
    jointAuxObservation B y J p = 0 := by
  obtain ⟨h₁,h₂⟩ := source_off_locus h
  simp [jointAuxObservation, spatialSourceObservation, h₁, h₂, contract]

theorem sliceDensity_contDiffOn {c : Constants} (B : StationaryEnergy c)
    {y : ℝ → Amp} {I : Set ℝ} (hfields : Canonical.RegularSlices.SmoothFields B.lift y I)
    (hy : ∀ t ∈ I, inBall B.radius (y t) ∧ SmoothEnergy (y t)) :
    ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => massElement (liftMetric c (y p.1) (B.lift (y p.1)) p.2))
      (I ×ˢ univ) := by
  have hd : ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => (liftMetric c (y p.1) (B.lift (y p.1)) p.2).det)
      (I ×ˢ univ) := by
    simp only [Matrix.det_apply']
    exact ContDiffOn.sum fun s _ => contDiffOn_const.mul
      (contDiffOn_prod fun _ _ => hfields.metric c _ _)
  refine hd.neg.sqrt fun p hp => neg_ne_zero.mpr ?_
  have hstat := (B.constrained _ (hy p.1 hp.1).1 (hy p.1 hp.1).2).1
  simpa only [Pi.zero_apply, add_zero, StationaryEnergy.lift] using
    (hstat.margins p.2).2.2.2.ne

private theorem jointAuxObservation_contDiff {c : Constants} (B : StationaryEnergy c)
    {y : ℝ → Amp} {I : Set ℝ} (hI : IsOpen I)
    (hfields : Canonical.RegularSlices.SmoothFields B.lift y I)
    (hy : ∀ t ∈ I, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    {g : Metric4} {φ : Function4} {J : Source} (hJ : CompleteSource g φ I J) :
    ContDiff ℝ ∞ (jointAuxObservation B y J) := by
  let D : Set (ScalarModel.Four × AuxValues) := (I ×ˢ univ) ×ˢ univ
  have hD : IsOpen D := (hI.prod isOpen_univ).prod isOpen_univ
  have hf : ContDiffOn ℝ ∞ Prod.fst D :=
    contDiff_fst.contDiffOn
  have hfMap : MapsTo (Prod.fst : ScalarModel.Four × AuxValues → ScalarModel.Four) D (I ×ˢ univ) :=
    fun _ hp => hp.1
  let h (p : ScalarModel.Four × AuxValues) := Matrix.of fun i j =>
    spatialMetric c (y p.1.1) (B.lift (y p.1.1)) p.1.2 i j + p.2 (false,none) * kr i j
  let n (p : ScalarModel.Four × AuxValues) := 1 + (B.lift (y p.1.1)).2.1 p.1.2 + p.2 (true,none)
  let V (p : ScalarModel.Four × AuxValues) (i : Axis) := (B.lift (y p.1.1)).2.2 i p.1.2 + p.2 (true,some i)
  have hu (i : AuxiliarySlot) : ContDiffOn ℝ ∞ (fun p : ScalarModel.Four × AuxValues => p.2 i) D :=
    ((contDiff_pi.mp contDiff_snd) i).contDiffOn
  have hh (i j : Axis) : ContDiffOn ℝ ∞ (fun p => h p i j) D := by
    have hs : ContDiffOn ℝ ∞ (fun p : ScalarModel.Four =>
        spatialMetric c (y p.1) (B.lift (y p.1)) p.2 i j) (I ×ˢ univ) :=
      ((contDiffOn_const.add hfields.conformal).mul contDiffOn_const).add
        (contDiffOn_const.mul (hfields.position (tt i j)))
    exact (hs.comp hf hfMap).add ((hu _).mul contDiffOn_const)
  have hn : ContDiffOn ℝ ∞ n D :=
    (contDiffOn_const.add (hfields.lapse.comp hf hfMap)).add (hu _)
  have hV (i : Axis) : ContDiffOn ℝ ∞ (fun p => V p i) D :=
    ((hfields.shift i).comp hf hfMap).add (hu _)
  have hb (i : Axis) : ContDiffOn ℝ ∞ (fun p => ∑ j, h p i j * V p j) D :=
    ContDiffOn.sum fun j _ => (hh i j).mul (hV j)
  have hM (i j : Index) : ContDiffOn ℝ ∞ (fun p => ScalarModel.assemble (h p) (n p) (V p) i j) D := by
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact (hn.pow 2).neg.add (ContDiffOn.sum fun k _ => (hb k).mul (hV k))
    · exact hb _
    · exact hb _
    · exact hh _ _
  have hJ₁ : ContDiff ℝ ∞ (J.1 ∘ (Prod.fst : ScalarModel.Four × AuxValues → ScalarModel.Four)) :=
    (contDiff_infty.mpr hJ.1.2.1).comp contDiff_fst
  have hJ₂ : ContDiff ℝ ∞ (J.2 ∘ (Prod.fst : ScalarModel.Four × AuxValues → ScalarModel.Four)) :=
    (contDiff_infty.mpr hJ.2.2.1).comp contDiff_fst
  have hentry (i j : Index) : ContDiff ℝ ∞ (fun p : ScalarModel.Four × AuxValues => J.1 p.1 i j) := by
    let E : Tensor →L[ℝ] ℝ :=
      ({ toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        Tensor →ₗ[ℝ] ℝ).toContinuousLinearMap
    exact E.contDiff.comp hJ₁
  have hLocal : ContDiffOn ℝ ∞ (jointAuxObservation B y J) D :=
    ((ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (hentry i j).contDiffOn.mul (hM i j)).add
      (hJ₂.contDiffOn.mul ((hfields.position sc).comp hf hfMap))).mul
        ((sliceDensity_contDiffOn B hfields hy).comp hf hfMap)
  let K := Prod.fst '' locus J
  have hK : IsCompact K := (hJ.1.1.union hJ.2.1).image continuous_fst
  have hKI : K ⊆ I := hJ.2.2.2.1
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p.1.1 ∈ I
  · have hpD : p ∈ D := ⟨⟨hp,mem_univ _⟩,mem_univ _⟩
    exact (hLocal p hpD).contDiffAt (hD.mem_nhds hpD)
  · have hpK : p.1.1 ∈ Kᶜ := fun hp' => hp (hKI hp')
    have hN : {q : ScalarModel.Four × AuxValues | q.1.1 ∈ Kᶜ} ∈ 𝓝 p :=
      (hK.isClosed.isOpen_compl.preimage
      (continuous_fst.comp (continuous_fst : Continuous (Prod.fst : ScalarModel.Four × AuxValues → ScalarModel.Four)))).mem_nhds hpK
    have he : jointAuxObservation B y J =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) :=
      Filter.Eventually.mono hN fun q hq => jointAuxObservation_off B y J q
        (fun h => hq (mem_image_of_mem Prod.fst h))
    exact contDiffAt_const.congr_of_eventuallyEq he

/-- Each auxiliary observation coefficient is jointly smooth and
supported in the original spacetime source locus. -/
theorem smooth_sliceAuxiliaryCoefficients {c : Constants} (B : StationaryEnergy c)
    {y : ℝ → Amp} {I : Set ℝ} (hI : IsOpen I)
    (hfields : Canonical.RegularSlices.SmoothFields B.lift y I)
    (hy : ∀ t ∈ I, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    {g : Metric4} {φ : Function4} {J : Source} (hJ : CompleteSource g φ I J) :
    ∀ i : AuxiliarySlot,
      ContDiff ℝ ∞ (fun p : ScalarModel.Four => sliceAuxiliaryValueCoefficient B (y p.1) J p.1 i p.2) ∧
      ∀ p ∉ locus J, sliceAuxiliaryValueCoefficient B (y p.1) J p.1 i p.2 = 0 := by
  classical
  let Q := jointAuxObservation B y J
  have hQ := jointAuxObservation_contDiff B hI hfields hy hJ
  let V (i : AuxiliarySlot) : AuxValues := Pi.single i 1
  let w (i : AuxiliarySlot) (p : ScalarModel.Four) := fderiv ℝ Q (p,0) (0,V i)
  have hw (i : AuxiliarySlot) : ContDiff ℝ ∞ (w i) :=
    ((hQ.fderiv_right (by simp)).comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
  have hn (i : AuxiliarySlot) (p : ScalarModel.Four) (hp : p ∉ locus J) : w i p = 0 := by
    let e := fun s : ℝ => (p,s • V i)
    have he : HasDerivAt e (0,V i) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) p).prodMk ((hasDerivAt_id' (0 : ℝ)).smul_const (V i))
      rwa [one_smul] at h
    have h0 : e 0 = (p,0) := by simp [e]
    have hd := ((hQ.differentiable (by simp) (p,0)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) he h0.symm)
    exact (hd.congr_of_eventuallyEq (.of_forall fun s =>
      (jointAuxObservation_off B y J (e s) hp).symm)).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have heq (i : AuxiliarySlot) (t : ℝ) (r : Space3) :
      w i (t,r) = sliceAuxiliaryValueCoefficient B (y t) J t i r := by
    let e := fun z : Space3 × AuxValues => ((t,z.1),z.2)
    let x : Space3 × AuxValues := (r,0)
    have hconst : HasFDerivAt (fun _ : Space3 × AuxValues => t) (0 : Space3 × AuxValues →L[ℝ] ℝ) x :=
      hasFDerivAt_const t x
    have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ Space3 AuxValues) x :=
      hasFDerivAt_fst
    have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ Space3 AuxValues) x :=
      hasFDerivAt_snd
    have he := (hconst.prodMk hfst).prodMk hsnd
    have hd := ((hQ.differentiable (by simp) ((t,r),0)).hasFDerivAt.comp
      (r,(0 : AuxValues)) (show HasFDerivAt e _ (r,(0 : AuxValues)) from he))
    have hF := congrArg (fun L : Space3 × AuxValues →L[ℝ] ℝ => L (0,V i)) hd.fderiv
    exact hF.symm
  intro i
  have he : w i = fun p : ScalarModel.Four => sliceAuxiliaryValueCoefficient B (y p.1) J p.1 i p.2 :=
    funext fun p => heq i p.1 p.2
  exact ⟨he ▸ hw i, fun p hp => (heq i p.1 p.2).symm.trans (hn i p hp)⟩

/-- Joint smoothness of the canonical fields supplies continuous spatial
Schwartz sections for each actual compact auxiliary observation coefficient. -/
theorem continuous_sliceAuxiliaryCoefficients {c : Constants} (B : StationaryEnergy c)
    {y : ℝ → Amp} {I : Set ℝ} (hI : IsOpen I)
    (hfields : Canonical.RegularSlices.SmoothFields B.lift y I)
    (hy : ∀ t ∈ I, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    {g : Metric4} {φ : Function4} {J : Source} (hJ : CompleteSource g φ I J) :
    ∃ a : ℝ → AuxiliarySlot → Test, Continuous a ∧
      ∀ t i r, a t i r = sliceAuxiliaryValueCoefficient B (y t) J t i r := by
  let K : Set Space3 := Prod.snd '' locus J
  have hK : IsCompact K := (hJ.1.1.union hJ.2.1).image continuous_snd
  let w (i : AuxiliarySlot) (p : ScalarModel.Four) := sliceAuxiliaryValueCoefficient B (y p.1) J p.1 i p.2
  have hwi := smooth_sliceAuxiliaryCoefficients B hI hfields hy hJ
  have hw (i : AuxiliarySlot) : ContDiff ℝ ∞ (w i) := (hwi i).1
  have hz (i : AuxiliarySlot) (t : ℝ) (r : Space3) (hr : r ∉ K) : w i (t,r) = 0 :=
    (hwi i).2 (t,r) (fun h => hr ⟨(t,r),h,rfl⟩)
  let a (t : ℝ) (i : AuxiliarySlot) : Test :=
    (HasCompactSupport.intro hK (hz i t)).toSchwartzMap
      ((hw i).comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun r : Space3 => (t,r))))
  exact ⟨a, continuous_pi fun i => continuous_compactSliceSchwartz (hw i) hK (hz i), fun _ _ _ => rfl⟩



end QG.Scalar.Fields
