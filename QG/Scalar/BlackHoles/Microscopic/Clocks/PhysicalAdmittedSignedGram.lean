import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalPreplacementAction
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColours
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRead
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonPackedMate

/-! Gram of the original positive optical placement and its physical mate,
and off-key separation on the actual signed polygon charts. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Shape41 mate)
open QG.Canonical QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (Live Opening Feed PolygonRead places polygonMeasure fieldContinued)
open scoped Classical ENNReal ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalAdmittedSignedGram

open PhysicalPolygonRead (Base Coefficients OrderedCoordinates IsOccupied)
open PhysicalPolygonOccupationScreen (ReadsTT)
open PhysicalPackedCoefficientSynthesis
  (JointContinuation jointContinuation coefficient coefficient_identity keyShape recoilKey synthesis)
open PhysicalOrderedCoefficientMap (coefficientIdentity_unique)
open PhysicalAdmittedColours (slot_mate_orthogonal)
open PhysicalOpeningFrames (frameHaar_uniform)
open QG.Scalar.Binding.RowMate (mateOp)
open private mate_scale from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColours
open private elementary_mem_generators from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColours
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
open private occupied_mate from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonPackedMate
open private inner_eq_zero_of_sums from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFrameBankInsert

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : QG.ScalarModel.BH.IdleLaw.Setting} {b : Radius} {price : Body.Calibration b}

section CrossKey

variable (S : PhysicalStationaryOpening.Family B)

/-- The original shape allocation separates all simultaneous physical keys.
This is a test on the full charts, hence also on all copy depths. -/
theorem separated_of_keys {q q' : Live B} (hne : q ≠ q') :
    PhysicalPolygonFocusSeparation.Separated (S.table.atKey q).polygonChart
      (S.table.atKey q').polygonChart := by
  apply S.charts.separated frameHaar_uniform frameHaar_uniform S.copy
  intro h
  exact hne (congrArg Subtype.val h)

/-- Two actual copy generators of distinct keys are orthogonal regardless
of the two copy depths. -/
theorem cross_key_inner {IZ : Iso x.H x.H} {q q' : Live B} (hne : q ≠ q')
    {G : Feed price (S.table.atKey q)} {G' : Feed price (S.table.atKey q')}
    (D : EmissionSpace.Copies price (S.table.atKey q).initial G.bodies.τ G.bodies.C
      (S.table.atKey q).d (S.table.atKey q).polygonShapes IZ)
    (D' : EmissionSpace.Copies price (S.table.atKey q').initial G'.bodies.τ G'.bodies.C
      (S.table.atKey q').d (S.table.atKey q').polygonShapes IZ)
    {k l : ℕ} {u v : x.H.E} (hu : u ∈ D.generators k) (hv : v ∈ D'.generators l) :
    ⟪u,v⟫_ℂ = 0 := by
  obtain ⟨_, _, _, _, _, hp⟩ := hu
  obtain ⟨_, _, _, _, _, hq⟩ := hv
  exact PhysicalPolygonFocusSeparation.occupied_inner_eq_zero _ _
    (S.readsTT q) (S.readsTT q') (separated_of_keys S hne) hp.1 hq.1

/-- The same chart separation handles the mate of any placed output of a
different live key. -/
theorem cross_key_mate_inner {q q' : Live B} (hne : q ≠ q')
    {u v : x.H.E} (hu : IsOccupied (S.table.atKey q).polygonChart u)
    (hv : IsOccupied (S.table.atKey q').polygonChart v) :
    ⟪u,mate x v⟫_ℂ = 0 :=
  PhysicalPolygonFocusSeparation.occupied_inner_eq_zero _ _
    (S.readsTT q) (S.readsTT q') (separated_of_keys S hne) hu (occupied_mate hv)

theorem separated_foci (K : ∀ q : Live B, PolygonRead (S.table.atKey q)) :
    Pairwise fun q q' => (K q).focus * (K q').focus = 0 :=
  PhysicalPolygonFocusSeparation.separate K S.readsTT (fun _ _ h => separated_of_keys S h)

/-- The density of the concrete chart gives its complete occupied ordered
reconstruction on the original polygon measure. -/
theorem orderedCoordinates_of_key (q : Live B) :
    OrderedCoordinates (c := c) (x := x) (S.table.atKey q).polygonChart := by
  apply PhysicalPolygonReconstruction.orderedCoordinates_of_density
  intro odd
  exact (PhysicalPolygonCentredMeasure.density_measurable.comp
    (show Measurable Row.shape from measurable_id.snd.snd.snd.fst)).aemeasurable

end CrossKey

section Optical

variable {P : Opening B s} (K : PolygonRead P)

/-- The original bounded views, taken together in the square-summable slot
space measured by the exact canonical polygon law. -/
private def views : x.H.E →ₗ[ℂ] lp (fun _ : Slot => Coefficients P) 2 where
  toFun u := ⟨fun z => K.view z u, (memℓp_gen_iff (by norm_num)).mpr (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (K.total u).summable)⟩
  map_add' u v := lp.ext (funext fun z => (K.view z).map_add u v)
  map_smul' a u := lp.ext (funext fun z => (K.view z).map_smul a u)

private theorem views_norm_sq (u : x.H.E) : ‖views K u‖ ^ 2 = ‖K.focus u‖ ^ 2 := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (views K u)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  apply h.unique
  exact K.total u

private theorem focus_inner (u v : x.H.E) :
    ⟪views K u, views K v⟫_ℂ = ⟪K.focus u, K.focus v⟫_ℂ := by
  apply Complex.ext
  · have h := views_norm_sq K (u + v)
    simp only [map_add, norm_add_sq (𝕜 := ℂ), views_norm_sq] at h
    change _ + 2 * (⟪views K u, views K v⟫_ℂ).re + _ =
      _ + 2 * (⟪K.focus u, K.focus v⟫_ℂ).re + _ at h
    linarith only [h]
  · have h := views_norm_sq K (u + Complex.I • v)
    simp only [map_add, map_smul, norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul,
      Complex.norm_I, one_mul, views_norm_sq] at h
    change _ + 2 * (Complex.I * ⟪views K u, views K v⟫_ℂ).re + _ =
      _ + 2 * (Complex.I * ⟪K.focus u, K.focus v⟫_ℂ).re + _ at h
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at h
    linarith only [h]

private theorem inner_zero_of_views {u v : x.H.E} (hu : K.focus u = u)
    (h : ∀ z, ⟪K.view z u,K.view z v⟫_ℂ = 0) : ⟪u,v⟫_ℂ = 0 := by
  have hinner := focus_inner K u v
  rw [lp.inner_eq_tsum] at hinner
  have hz : (∑' z, ⟪views K u z, views K v z⟫_ℂ) = 0 := by
    simp only [show ∀ z, ⟪views K u z, views K v z⟫_ℂ = 0 from h, tsum_zero]
  rw [hz, hu] at hinner
  have hadj := (ContinuousLinearMap.isSelfAdjoint_iff').mp K.projection.1
  calc
    ⟪u,v⟫_ℂ = ⟪K.focus u,v⟫_ℂ := by rw [hu]
    _ = ⟪u,K.focus v⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
    _ = 0 := hinner.symm

private theorem inner_shape_sum {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
    (a : ι → Shape41 → ℂ) (d : κ → Shape41 → ℂ) (u : ι → x.H.E) (v : κ → x.H.E)
    (orth : ∀ i j, P.polygonChart.mateOrthogonal (a i) (d j)) :
    (∫ y, ⟪∑ i, a i y • u i, ∑ j, P.polygonChart.timeReverse (d j) y • v j⟫_ℂ) = 0 := by
  let pair (i : ι) (j : κ) (y : Shape41) :=
    (conj (a i y) * P.polygonChart.timeReverse (d j) y) * ⟪u i,v j⟫_ℂ
  have hpair i j : Integrable (pair i j) := (orth i j).1.mul_const _
  have hzero i j : (∫ y, pair i j y) = 0 := by
    unfold pair
    rw [integral_mul_const, (orth i j).2, zero_mul]
  have he (y : Shape41) :
      ⟪∑ i, a i y • u i, ∑ j, P.polygonChart.timeReverse (d j) y • v j⟫_ℂ =
        ∑ i, ∑ j, pair i j y := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [inner_smul_left, inner_smul_right, pair]
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hpair i j))]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_finsetSum _ (fun j _ => hpair i j)]
  exact Finset.sum_eq_zero fun j _ => hzero i j

private abbrev OpticalTerm (P : Opening B s) := PartnerFrame.Signs × Bool × Fin P.packed.n

private def termShape (z : Slot) (ζ : ℝ) (i : OpticalTerm P) (y : Shape41) : ℂ :=
  PartnerEntry.scalarFourier i.1 i.2.1 * keyShape P z i.1 i.2.2 ζ y

private def termResidual (R : PartnerFrame.Signs → Mat3 × Four → x.H.E)
    (g : Mat3) (q : Space3) (i : OpticalTerm P) : x.H.E :=
  recoilKey P (R (i.1.1,i.2.1)) i.2.2 (g,q)

private theorem synthesis_sum (z : Slot) (R : PartnerFrame.Signs → Mat3 × Four → x.H.E)
    (g : Mat3) (q : Space3) (ζ : ℝ) (y : Shape41) :
    synthesis P z R (g,q,ζ,y) =
      ∑ i : OpticalTerm P, termShape z ζ i y • termResidual R g q i := by
  simp [synthesis, termShape, termResidual, Fintype.sum_prod_type, Finset.smul_sum, mul_smul]

/-- The literal finite optical synthesis and its reflected synthesis have
zero shape Gram at every fixed frame, momentum, energy and pair of slots. -/
theorem synthesis_mate_shape_inner (z z' : Slot)
    (R R' : PartnerFrame.Signs → Mat3 × Four → x.H.E) (g : Mat3) (q : Space3) (ζ : ℝ) :
    (∫ y, ⟪synthesis P z R (g,q,ζ,y),
      mate x (synthesis P z' R' (g,-q,ζ,P.polygonChart.mirror y))⟫_ℂ) = 0 := by
  have hm (y : Shape41) :
      mate x (synthesis P z' R' (g,-q,ζ,P.polygonChart.mirror y)) =
        ∑ j : OpticalTerm P, P.polygonChart.timeReverse (termShape z' ζ j) y •
          mate x (termResidual R' g (-q) j) := by
    rw [synthesis_sum]
    change mateOp x.θ.boundary.symmetry (∑ j : OpticalTerm P,
      termShape z' ζ j (P.polygonChart.mirror y) • termResidual R' g (-q) j) = _
    rw [map_sum]
    simp only [Chart.timeReverse, ContinuousLinearMap.map_smulₛₗ]
    rfl
  simp_rw [hm, synthesis_sum]
  apply inner_shape_sum
  intro i j
  exact mate_scale (slot_mate_orthogonal P.polygonShapes P.d z z' i.1 j.1 i.2.2 j.2.2 ζ ζ)
    (PartnerEntry.scalarFourier i.1 i.2.1) (PartnerEntry.scalarFourier j.1 j.2.1)

private theorem integral_zero_of_shape {h : PhysicalPolygonRead.Base → ℂ}
    (hi : Integrable h (polygonMeasure P.frame.μ))
    (hz : ∀ᵐ g ∂P.frame.μ, ∀ᵐ q : Space3 ∂volume, ∀ᵐ ζ : ℝ ∂volume,
      (∫ y, h (g,q,ζ,y)) = 0) :
    (∫ a, h a ∂polygonMeasure P.frame.μ) = 0 := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  unfold polygonMeasure at hi ⊢
  rw [integral_prod _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [hi.prod_right_ae, hz] with g hg hzero
  rw [integral_prod _ hg]
  apply integral_eq_zero_of_ae
  filter_upwards [hg.prod_right_ae, hzero] with q hq hzero
  rw [integral_prod _ hq]
  exact integral_eq_zero_of_ae hzero

variable (G : Feed price P)

private theorem view_synthesis {v u : x.H.E} (hp : places G K v u) (z : Slot)
    (U : JointContinuation G v z) (hkey : ∀ j, MemLp (P.packed.key j) 2 volume) :
    ∀ᵐ g ∂P.frame.μ, ∀ᵐ q : Space3 ∂volume, ∀ᵐ ζ : ℝ ∂volume, ∀ᵐ y : Shape41 ∂volume,
      K.view z u (g,q,ζ,y) = synthesis P z U.transform (g,q,ζ,y) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  have hcoef : K.view z u = coefficient G U hkey :=
    coefficientIdentity_unique G (hp.2 z) (coefficient_identity G U hkey)
  rw [hcoef]
  have hae : ⇑(coefficient G U hkey) =ᵐ[polygonMeasure P.frame.μ] synthesis P z U.transform :=
    (PhysicalPackedCoefficientSynthesis.synthesis_memLp P z U.square hkey).coeFn_toLp
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with g hg
  filter_upwards [Measure.ae_ae_of_ae_prod hg] with q hq
  exact Measure.ae_ae_of_ae_prod hq

private theorem mate_view_synthesis
    (hm : MeasurePreserving P.polygonChart.mirror (volume : Measure Shape41) volume)
    {v u : x.H.E} (hp : places G K v u) (z : Slot)
    (U : JointContinuation G v z) (hkey : ∀ j, MemLp (P.packed.key j) 2 volume) :
    ∀ᵐ g ∂P.frame.μ, ∀ᵐ q : Space3 ∂volume, ∀ᵐ ζ : ℝ ∂volume, ∀ᵐ y : Shape41 ∂volume,
      K.view z (mate x u) (g,q,ζ,y) =
        mate x (synthesis P z U.transform (g,-q,ζ,P.polygonChart.mirror y)) := by
  filter_upwards [K.physical.mateView z u, view_synthesis K G hp z U hkey] with g hg hgu
  let hneg := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving
  filter_upwards [hneg.ae hg, hneg.ae hgu] with q hq hqu
  filter_upwards [hq,hqu] with ζ hζ hζu
  filter_upwards [hm.quasiMeasurePreserving.ae hζ, hm.quasiMeasurePreserving.ae hζu] with y hy hyu
  rw [hyu, neg_neg, P.polygonChart.reflection] at hy
  exact hy

/-- Two outputs satisfying the same literal positive placement have zero
physical inner product after reflection of the second. No bound on the
positive operator or norm of its sum is required. -/
theorem placed_mate_inner
    (hm : MeasurePreserving P.polygonChart.mirror (volume : Measure Shape41) volume)
    (hkey : ∀ j, MemLp (P.packed.key j) 2 volume)
    {v v' u u' : x.H.E} (hp : places G K v u) (hp' : places G K v' u')
    (U : ∀ z, JointContinuation G v z) (U' : ∀ z, JointContinuation G v' z) :
    ⟪u,mate x u'⟫_ℂ = 0 := by
  apply inner_zero_of_views K hp.1
  intro z
  rw [MeasureTheory.L2.inner_def]
  apply integral_zero_of_shape (P := P) (MeasureTheory.L2.integrable_inner _ _)
  filter_upwards [view_synthesis K G hp z (U z) hkey,
    mate_view_synthesis K G hm hp' z (U' z) hkey] with g hg hg'
  filter_upwards [hg,hg'] with q hq hq'
  filter_upwards [hq,hq'] with ζ hζ hζ'
  calc
    _ = ∫ y, ⟪synthesis P z (U z).transform (g,q,ζ,y),
        mate x (synthesis P z (U' z).transform (g,-q,ζ,P.polygonChart.mirror y))⟫_ℂ := by
      apply integral_congr_ae
      filter_upwards [hζ,hζ'] with y hy hy'
      rw [hy,hy']
    _ = 0 := synthesis_mate_shape_inner z z (U z).transform (U' z).transform g q ζ

end Optical

section Actual

variable (S : PhysicalStationaryOpening.Family B)
  (G : ∀ q : Live B, Feed price (S.table.atKey q))
  (K : ∀ q : Live B, PolygonRead (S.table.atKey q))

/-- The forward/reflected physical Gram on the concrete opening uses the
original continued fields and Lebesgue shape mirror already built there. -/
theorem same_key_mate_inner (q : Live B) {v v' u u' : x.H.E}
    (hp : places (G q) (K q) v u) (hp' : places (G q) (K q) v' u') :
    ⟪u,mate x u'⟫_ℂ = 0 := by
  have hk := PhysicalOpeningContinuation.packed_key_memLp S.charts S.copy (late S.charts S.floor q) (S.atKey q)
  have hmem := PhysicalSignedAdmissionMeasurable.fieldContinued_memLp
    S.charts S.copy (late S.charts S.floor q) (S.atKey q) (G q)
  have hm : MeasurePreserving (S.table.atKey q).polygonChart.mirror (volume : Measure Shape41) volume :=
    PhysicalPolygonPackedMate.mirror_volume
  exact placed_mate_inner (K q) (G q) hm hk hp hp'
    (fun z => jointContinuation (G q) v z (fun a => hmem v a z))
    (fun z => jointContinuation (G q) v' z (fun a => hmem v' a z))

theorem placed_pair_mate_inner {q q' : Live B} {v v' u u' : x.H.E}
    (hp : places (G q) (K q) v u) (hp' : places (G q') (K q') v' u') :
    ⟪u,mate x u'⟫_ℂ = 0 := by
  by_cases h : q = q'
  · subst q'
    exact same_key_mate_inner S G K q hp hp'
  · apply cross_key_mate_inner S h (u := u) (v := u')
    · unfold IsOccupied
      simpa only [hp.1] using (K q).physical.occupied u
    · unfold IsOccupied
      simpa only [hp'.1] using (K q').physical.occupied u'

/-- Once the two positive operator sums exist, their reflected Gram is
zero on the same actual live placement terms. -/
theorem placed_sums_mate_inner {v v' u u' : Live B → x.H.E} {y y' : x.H.E}
    (hu : HasSum u y) (hu' : HasSum u' y')
    (hp : ∀ q, places (G q) (K q) (v q) (u q))
    (hp' : ∀ q, places (G q) (K q) (v' q) (u' q)) :
    ⟪y,mate x y'⟫_ℂ = 0 := by
  let M := mateOp x.θ.boundary.symmetry
  exact inner_eq_zero_of_sums x hu (hu'.map M.toLinearMap.toAddMonoidHom M.continuous)
    (fun q q' => placed_pair_mate_inner S G K (hp q) (hp' q'))

variable {IZ : Iso x.H x.H} (copies : ∀ q : Live B,
  EmissionSpace.Copies price (S.table.atKey q).initial (G q).bodies.τ (G q).bodies.C
    (S.table.atKey q).d (S.table.atKey q).polygonShapes IZ)

/-- The original charts and readable copies give full dyad and depth
separation of the admitted generators. -/
theorem admitted_apart : PhysicalAdmittedDepths.Apart copies := by
  apply PhysicalAdmittedColours.apart_of_cross_key copies (orderedCoordinates_of_key S)
  intro q q' h k l _ u hu v hv
  exact cross_key_inner S h (copies q) (copies q') (elementary_mem_generators (copies q) k hu)
    (elementary_mem_generators (copies q') l hv)

/-- The actual chart supplies the reconstruction premise of the sealed
full closed-span transport. -/
theorem admitted_transport : PhysicalAdmittedDepths.Transport copies :=
  PhysicalAdmittedColours.transport copies (orderedCoordinates_of_key S)

/-- The exact predicate consumed by the signed contraction. Its input
is the lead's existing positive operator sum with the literal places
equations on the same terms. -/
theorem outputApart_of_placed_sums (A : PhysicalAdmittedRead.PositiveRead copies)
    (outputs : ∀ j v, ∃ input out : Live B → x.H.E,
      HasSum out (PhysicalAdmittedRead.positive A j v) ∧
        ∀ q, places (G q) (K q) (input q) (out q)) :
    PhysicalAdmittedRead.OutputApart A := by
  intro j v v'
  obtain ⟨u, out, hsum, hplace⟩ := outputs j v
  obtain ⟨u', out', hsum', hplace'⟩ := outputs j v'
  exact placed_sums_mate_inner S G K hsum hsum' hplace hplace'


/-- For the actual preregistration strong sum, forward and reflected
orthogonality follows from its literal per-key placement equations. -/
theorem outputApart_of_slicePlacements {a : QG.Canonical.BH.Inputs B}
    {reads : ∀ j (hj : B.clock.s.floor ≤ j), OpeningInactiveStore.ReleasedRead a hj}
    (U : PhysicalPreplacementAction.SlicePlacements reads copies K) :
    PhysicalAdmittedRead.OutputApart
      (PhysicalPreplacementAction.positiveRead U (separated_foci S K)) := by
  apply outputApart_of_placed_sums S G K copies
  intro j v
  let w := signedLateProjection B true j v
  exact ⟨fun q => PhysicalPreplacementAction.keyProjection reads j q w,
    fun q => PhysicalPreplacementAction.output U j q w,
    (PhysicalPreplacementAction.output_hasSum U (separated_foci S K) j w).1,
    fun q => PhysicalPreplacementAction.output_places U j q w⟩

end Actual

end QG.Scalar.Microscopic.PhysicalAdmittedSignedGram
