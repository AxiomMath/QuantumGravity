import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOneParticle
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOpeningContinuation
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Ordered tensor coordinates for the installed merge on the full
two-wave carrier. The charts are fixed before either dated cut is taken. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness TopologicalSpace Filter
open QG.Scalar.Binding.PressureHardExterior QG.Scalar.Binding.PressureSymmetricCounts
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Evaporation.ClockJoinCoherentCoordinates

open private isometry_of_gram exponential_pair exponential_total from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.TwoWaves
open private coherent_pairs_total from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOpeningContinuation
open private embedOld old new from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOneParticle

open ClockJoinOneParticle

private def orderedCarriers (H : Hilbert) : ℕ → Hilbert
  | 0 => Register Unit
  | n + 1 => (hasSplit H (orderedCarriers H n)).choose

/-- One tower of completed tensor products for both cuts. -/
def orderedModel (H : Hilbert) : TensorModel H where
  carrier := orderedCarriers H
  vacuum := LinearIsometryEquiv.refl ℂ _
  split n := (hasSplit H (orderedCarriers H n)).choose_spec.some

private theorem lpSeparable (K : ℕ → Hilbert) : SeparableSpace (lp (fun n => (K n).E) 2) := by
  let F := fun (s : Finset ℕ) (f : ∀ i : s, (K i.1).E) =>
    ∑ i : s, lp.single (E := fun n => (K n).E) 2 i.1 (f i)
  let D := ⋃ s : Finset ℕ, Set.range (F s)
  have hD : IsSeparable D := by
    refine IsSeparable.iUnion fun s => isSeparable_range ?_
    exact continuous_finsetSum _ fun i _ => (lp.isometry_single (p := 2)
      (E := fun n => (K n).E) i.1).continuous.comp (continuous_apply i)
  have hdense : Dense D := by
    intro v
    refine mem_closure_of_tendsto (lp.hasSum_single (by simp) v) (Eventually.of_forall fun s => ?_)
    refine Set.mem_iUnion.mpr ⟨s, (fun i => v i.1), ?_⟩
    exact Finset.sum_coe_sort s (fun i => lp.single 2 i (v i))
  exact hdense.isSeparable_iff.mp hD

abbrev CountSum {H : Hilbert} (T : TensorModel H) : Hilbert where
  E := lp (fun n => (T.carrier n).E) 2
  separable := lpSeparable T.carrier

variable {H : Hilbert} (T : TensorModel H)

private def vacuum : (T.carrier 0).E := T.vacuum (ket ())

private theorem vacuum_inner : ⟪vacuum T, vacuum T⟫_ℂ = 1 := by
  rw [vacuum, T.vacuum.inner_map_map, inner_self_eq_norm_sq_to_K,
    show ‖ket (())‖ = 1 from (EuclideanSpace.basisFun Unit ℂ).norm_eq_one ()]
  norm_num

private def expPart (v : H.E) (n : ℕ) : (T.carrier n).E :=
  ((Real.sqrt n.factorial : ℂ)⁻¹) • orderedProduct T n (fun _ => v) (vacuum T)

private theorem expPart_inner (v w : H.E) (n : ℕ) :
    ⟪expPart T v n, expPart T w n⟫_ℂ = ⟪v,w⟫_ℂ ^ n / n.factorial := by
  rw [expPart, expPart, inner_smul_left, inner_smul_right, orderedProduct_inner, vacuum_inner]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_one, map_inv₀,
    Complex.conj_ofReal, div_eq_mul_inv]
  have hsq : (↑(Real.sqrt (n.factorial : ℝ)) : ℂ) ^ 2 = n.factorial := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [← hsq, pow_two, mul_inv]
  ring

private theorem expPart_hasSum (v w : H.E) :
    HasSum (fun n => ⟪expPart T v n, expPart T w n⟫_ℂ) (Complex.exp ⟪v,w⟫_ℂ) := by
  simp_rw [expPart_inner, Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp _

private def coherent (v : H.E) : (CountSum T).E :=
  ⟨expPart T v, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_eq_complex_re] using
      (Complex.hasSum_re (expPart_hasSum T v v)).summable)⟩

private theorem coherent_inner (v w : H.E) :
    ⟪coherent T v, coherent T w⟫_ℂ = Complex.exp ⟪v,w⟫_ℂ :=
  (lp.hasSum_inner (coherent T v) (coherent T w)).unique (expPart_hasSum T v w)

private theorem expPart_map (A : Op H) (v : H.E) (n : ℕ) :
    tensorPower T A n (expPart T v n) = expPart T (A v) n := by
  simp only [expPart, map_smul, tensorPower_orderedProduct]
  rfl

section Charts

variable {K U : Hilbert} {c : Constants} (x : Realized c) (J : Split x.H x.H K)
  (S : TensorModel (WaveInputs U))

private abbrev ValidAmp := {f : Amp // Amplitude f}

private def doubled (ι : ValidAmp → U.E) (p : ValidAmp × ValidAmp) : (WaveInputs U).E :=
  WithLp.toLp 2 (ι p.1, ι p.2)

private def outputPoint (ι : ValidAmp → U.E) (f : ValidAmp) : (WaveInputs U).E :=
  embedOld (ι f)

variable (ι : ValidAmp → U.E)
  (hι : ∀ f g, ⟪ι f, ι g⟫_ℂ = pairAmp f.val g.val)

include hι in
private theorem input_coordinates_exists :
    ∃ V : Iso K (CountSum S), ∀ p : ValidAmp × ValidAmp,
      V (J.pair (x.F.expVec p.1.val) (x.F.expVec p.2.val)) = coherent S (doubled ι p) := by
  apply isometry_of_gram
  · exact coherent_pairs_total x J
  · ext p q
    simp only [Matrix.gram_apply, J.inner, exponential_pair x.F p.1.property q.1.property,
      exponential_pair x.F p.2.property q.2.property]
    refine Eq.trans ?_ (coherent_inner S (doubled ι p) (doubled ι q)).symm
    rw [WithLp.prod_inner_apply]
    change _ = Complex.exp (⟪ι p.1, ι q.1⟫_ℂ + ⟪ι p.2, ι q.2⟫_ℂ)
    rw [hι, hι, Complex.exp_add]

include hι in
private theorem output_coordinates_exists :
    ∃ V : Iso x.H (CountSum S), ∀ f : ValidAmp,
      V (x.F.expVec f.val) = coherent S (outputPoint ι f) := by
  apply isometry_of_gram (exponential_total x.F)
  ext f g
  simp only [Matrix.gram_apply, exponential_pair x.F f.property g.property]
  refine Eq.trans ?_ (coherent_inner S (outputPoint ι f) (outputPoint ι g)).symm
  rw [outputPoint, outputPoint, LinearIsometry.inner_map_map, hι]

/-- Input count coordinates on the original tensor product of the two waves. -/
def inputCoordinates : Iso K (CountSum S) :=
  (input_coordinates_exists x J S ι hι).choose

/-- The same count tower reads the merged output, using the first copy. -/
def outputCoordinates : Iso x.H (CountSum S) :=
  (output_coordinates_exists x S ι hι).choose

private def coord (n : ℕ) : (CountSum S).E →L[ℂ] (S.carrier n).E :=
  lp.evalCLM ℂ (E := fun i => (S.carrier i).E) (p := 2) n

/-- A merge specified on the original exponential vectors acts by the
literal contraction on each count of every input in the completed carrier. -/
theorem coordinate_merge (M : Between K x.H) (P : Op U)
    (m : ValidAmp × ValidAmp → ValidAmp)
    (hM : ∀ p, M (J.pair (x.F.expVec p.1.val) (x.F.expVec p.2.val)) = x.F.expVec (m p).val)
    (hm : ∀ p, outputPoint ι (m p) = mergeOp P (doubled ι p))
    (v : K.E) (n : ℕ) :
    outputCoordinates x S ι hι (M v) n =
      tensorPower S (mergeOp P) n (inputCoordinates x J S ι hι v n) := by
  let V := outputCoordinates x S ι hι
  let W := inputCoordinates x J S ι hι
  have he : (coord S n).comp (V.toContinuousLinearMap.comp M) =
      (tensorPower S (mergeOp P) n).comp ((coord S n).comp W.toContinuousLinearMap) := by
    apply onTotal (coherent_pairs_total x J)
    intro p
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      hM, V, W, outputCoordinates, inputCoordinates,
      (output_coordinates_exists x S ι hι).choose_spec,
      (input_coordinates_exists x J S ι hι).choose_spec]
    change expPart S (outputPoint ι (m p)) n =
      tensorPower S (mergeOp P) n (expPart S (doubled ι p) n)
    rw [hm, expPart_map]
  exact DFunLike.congr_fun he v

end Charts

section Physical

open QG.Scalar.Microscopic QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open private cartesianAmp pairAmp_cartesian from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalWaveProjection
open private Cartesian from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOneParticle

/-- Each physical one-body component has its original Lebesgue norm.
Both scalar and tensor components enter the same chart. -/
abbrev PhysicalModes : Hilbert := .mk (PiLp 2 (fun _ : Component => Cartesian.E))

private def ampCoordinates (f : ValidAmp) : PhysicalModes.E :=
  WithLp.toLp 2 (cartesianAmp f.property)

private theorem ampCoordinates_inner (f g : ValidAmp) :
    ⟪ampCoordinates f, ampCoordinates g⟫_ℂ = pairAmp f.val g.val := by
  rw [PiLp.inner_apply, pairAmp_cartesian f.property g.property]
  rfl

/-- Lift the physical Cartesian projection to all polarizations. -/
def openingCut (c : Constants) (s : IdleLaw.Setting) (b : ℝ) : Op PhysicalModes :=
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Component => Cartesian.E)
  e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun j : Component =>
    (physicalCut c s b).comp (PiLp.proj 2 (fun _ : Component => Cartesian.E) j))

private theorem openingCut_apply (c : Constants) (s : IdleLaw.Setting) (b : ℝ)
    (v : PhysicalModes.E) (j : Component) :
    openingCut c s b v j = physicalCut c s b (v j) := rfl

theorem openingCut_project (c : Constants) (s : IdleLaw.Setting) (b : ℝ) :
    IsStarProjection (openingCut c s b) := by
  constructor
  · change openingCut c s b * openingCut c s b = openingCut c s b
    ext v : 1
    change openingCut c s b (openingCut c s b v) = openingCut c s b v
    apply PiLp.ext
    intro j
    change openingCut c s b (openingCut c s b v) j = openingCut c s b v j
    exact DFunLike.congr_fun (physicalCut_project c s b).isIdempotentElem.eq (v j)
  · apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro u v
    simp only [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => (physicalCut_project c s b).isSelfAdjoint.isSymmetric
      (u j) (v j)

private theorem mergeAmp_coordinates {c : Constants} (x : Realized c)
    (h : QG.ScalarModel.Null.Harmonics) (s : IdleLaw.Setting) (b : ℝ) (p : ValidAmp × ValidAmp) :
    let m : ValidAmp := ⟨(openingWaveCombine x h s).L b p.1.val p.2.val,
      openingWaveCombine_amplitude x h s b p.1.property p.2.property⟩
    outputPoint ampCoordinates m = mergeOp (openingCut c s b) (doubled ampCoordinates p) := by
  intro m
  change embedOld (ampCoordinates m) = embedOld
    (openingCut c s b (ampCoordinates p.1) + (1 - openingCut c s b) (ampCoordinates p.2))
  congr 1
  apply PiLp.ext
  intro j
  change cartesianAmp m.property j =
    (openingCut c s b (ampCoordinates p.1) + (1 - openingCut c s b) (ampCoordinates p.2)) j
  rw [sub_apply, one_apply_eq_self]
  change cartesianAmp m.property j =
    openingCut c s b (ampCoordinates p.1) j +
      (ampCoordinates p.2 j - openingCut c s b (ampCoordinates p.2) j)
  rw [openingCut_apply, openingCut_apply]
  have he := openingWaveCombine_component x h s b p.1.property p.2.property j
  exact he

abbrev physicalModel : TensorModel (WaveInputs PhysicalModes) := orderedModel _

variable {c : Constants} (x : Realized c) (h : QG.ScalarModel.Null.Harmonics) (s : IdleLaw.Setting)

local notation "J" => openingWaveCombine x h s

/-- One fixed chart for the full entangled input to all dated merges. -/
def physicalInputCoordinates : Iso (J).total (CountSum physicalModel) :=
  inputCoordinates x (J).joint physicalModel ampCoordinates ampCoordinates_inner

private def physicalOutputCoordinates : Iso x.H (CountSum physicalModel) :=
  outputCoordinates x physicalModel ampCoordinates ampCoordinates_inner

/-- The original merge and the tensor contraction have identical coordinates
at every occupation on the complete two-wave Hilbert space. -/
theorem physical_coordinate_merge (b : ℝ) (v : (J).total.E) (n : ℕ) :
    physicalOutputCoordinates x ((J).mix b v) n =
      tensorPower physicalModel (mergeOp (openingCut c s b)) n
        (physicalInputCoordinates x h s v n) := by
  let m : ValidAmp × ValidAmp → ValidAmp := fun p =>
    ⟨(J).L b p.1.val p.2.val,
      openingWaveCombine_amplitude x h s b p.1.property p.2.property⟩
  exact coordinate_merge x (J).joint physicalModel ampCoordinates ampCoordinates_inner
    ((J).mix b) (openingCut c s b) m
    (fun p => ((J).Γ b).2 p.1.val p.2.val p.1.property p.2.property)
    (mergeAmp_coordinates x h s b) v n

end Physical

end QG.Scalar.Evaporation.ClockJoinCoherentCoordinates
