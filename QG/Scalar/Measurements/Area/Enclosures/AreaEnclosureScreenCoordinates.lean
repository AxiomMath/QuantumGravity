import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenPolar
import QG.Scalar.Measurements.Area.Modular.AreaAngularScreenCompleteness
import QG.Scalar.BlackHoles.Barriers.Apertures.Modes

/-! The original physical screen as a Hilbert sum of positive-radial mode spaces. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson QG.Scalar.Records
open QG.Scalar.Barriers QG.Scalar.Evaporation.TerminalAngularTranslation
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open private solidModeVector_memLp from QG.Scalar.BlackHoles.Records.Outgoing.SolidAngleModes
open private solidRow solidRow_mem_screen from QG.Scalar.Measurements.Area.Modular.AreaAngularScreenCompleteness
open private memLp_angularIntegral from QG.Scalar.Geometry.Radial.Mesh.RadialStageData

/-- Lebesgue measure on the strictly positive radial axis. -/
abbrev areaRadialMeasure : Measure (Ioi (0 : ℝ)) := volume.comap Subtype.val

/-- Each original mode has the same complex positive-radial Hilbert space. -/
abbrev AreaRadialLp := Lp ℂ 2 areaRadialMeasure

/-- The external Hilbert sum over the entire original mode index. -/
abbrev AreaScreenCoordinates := lp (fun _ : ModeIndex => AreaRadialLp) 2

local instance screenCoordinatesFiniteSolid : IsFiniteMeasure solid := by unfold solid; infer_instance
local instance : SigmaFinite areaRadialMeasure :=
  SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
    rw [map_comap_subtype_coe measurableSet_Ioi]
    infer_instance)
local instance : Countable Species :=
  Function.Injective.countable
    (f := fun s : Species => match s with | .scalar => (0 : ℕ) | .odd => 1 | .polar => 2)
    (fun {s t} h => by cases s <;> cases t <;> simp_all)

local instance : Countable ModeIndex := Countable.of_equiv _ modeEquiv
local instance : CompleteSpace areaTipScreen :=
  (areaEnclosureScreenPolar 0).toIsometryEquiv.completeSpace_iff.mp
    (show IsClosed (dialScreen : Set RealFrameAmbient) from
      QG.Scalar.Fields.screen_closed).completeSpace_coe

private theorem row_bound (j : ModeIndex) (n : Angle) : ‖solidModeVector modes j n‖ ≤ ‖solidRow j‖ :=
  ContinuousMap.norm_coe_le_norm (solidRow j) n

private def columnFun (j : ModeIndex) (f : AreaRadialLp)
    (q : Angle × Ioi (0 : ℝ)) : RealFrameFibre :=
  f q.2 • solidModeVector modes j q.1

private theorem column_memLp (j : ModeIndex) (f : AreaRadialLp) :
    MemLp (columnFun j f) 2 radialAngularMeasure := by
  have hf := (Lp.memLp f).comp_snd solid
  refine hf.of_le_mul (c := ‖solidRow j‖) ?_ (.of_forall fun q => ?_)
  · exact hf.aestronglyMeasurable.smul
      ((solidModeVector_continuous modes j).comp continuous_fst).aestronglyMeasurable
  · rw [columnFun, norm_smul, mul_comm ‖solidRow j‖]
    exact mul_le_mul_of_nonneg_left (row_bound j q.1) (norm_nonneg _)

private def columnPoint (j : ModeIndex) (f : AreaRadialLp) : areaTipScreen := by
  refine ⟨(column_memLp j f).toLp _, ?_⟩
  have hRow : ∀ᵐ n ∂solid, Screen n.val (WithLp.ofLp (solidModeVector modes j n)) := by
    filter_upwards [(areaAngularScreen_mem_iff _).mp (solidRow_mem_screen j),
      (solidModeVector_memLp modes j).coeFn_toLp] with n hn he
    exact he ▸ hn
  change ∀ᵐ q ∂solid.prod areaRadialMeasure,
    Screen q.1.val (WithLp.ofLp ((column_memLp j f).toLp _ q))
  filter_upwards [(column_memLp j f).coeFn_toLp,
    (Measure.quasiMeasurePreserving_fst (μ := solid) (ν := areaRadialMeasure)).ae hRow] with q hq hS
  rw [hq]
  exact screen_smul _ hS

private theorem columnPoint_ae (j : ModeIndex) (f : AreaRadialLp) :
    ((columnPoint j f : AreaTipLp) : Angle × Ioi (0 : ℝ) → RealFrameFibre)
      =ᵐ[radialAngularMeasure] columnFun j f :=
  (column_memLp j f).coeFn_toLp

private def columnLinear (j : ModeIndex) : AreaRadialLp →ₗ[ℂ] areaTipScreen where
  toFun := columnPoint j
  map_add' f g := by
    apply Subtype.ext
    apply Lp.ext
    have hf := (Measure.quasiMeasurePreserving_snd (μ := solid) (ν := areaRadialMeasure)).ae
      (Lp.coeFn_add f g)
    filter_upwards [columnPoint_ae j (f + g), columnPoint_ae j f, columnPoint_ae j g,
      Lp.coeFn_add (columnPoint j f : AreaTipLp) (columnPoint j g : AreaTipLp), hf]
      with q hq hf hg hsum ha
    change _ = ((columnPoint j f : AreaTipLp) + (columnPoint j g : AreaTipLp)) q
    rw [hq, hsum, Pi.add_apply, hf, hg]
    simp only [columnFun, ha, Pi.add_apply, add_smul]
  map_smul' z f := by
    apply Subtype.ext
    apply Lp.ext
    have hf := (Measure.quasiMeasurePreserving_snd (μ := solid) (ν := areaRadialMeasure)).ae
      (Lp.coeFn_smul z f)
    filter_upwards [columnPoint_ae j (z • f), columnPoint_ae j f,
      Lp.coeFn_smul z (columnPoint j f : AreaTipLp), hf] with q hq hf hsm ha
    change _ = (z • (columnPoint j f : AreaTipLp)) q
    rw [hq, hsm, Pi.smul_apply, hf]
    simp only [columnFun, ha, Pi.smul_apply, smul_assoc]

private theorem column_inner (i j : ModeIndex) (f g : AreaRadialLp) :
    ⟪columnPoint i f, columnPoint j g⟫_ℂ = (if i = j then 1 else 0) * ⟪f, g⟫_ℂ := by
  classical
  have hrow := orthonormal_iff_ite.mp (solidModeLp_orthonormal modes) i j
  have hInt : (∫ n, ⟪solidModeVector modes i n, solidModeVector modes j n⟫_ℂ ∂solid) =
      if i = j then 1 else 0 := by
    rw [← hrow, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(solidModeVector_memLp modes i).coeFn_toLp,
      (solidModeVector_memLp modes j).coeFn_toLp] with n hi hj
    rw [show solidModeLp modes i n = _ from hi, show solidModeLp modes j n = _ from hj]
  change ⟪(columnPoint i f : AreaTipLp), (columnPoint j g : AreaTipLp)⟫_ℂ = _
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ q, (fun n => ⟪solidModeVector modes i n, solidModeVector modes j n⟫_ℂ) q.1 *
        (fun p => ⟪f p, g p⟫_ℂ) q.2 ∂solid.prod areaRadialMeasure := by
      apply integral_congr_ae
      filter_upwards [columnPoint_ae i f, columnPoint_ae j g] with q hi hj
      rw [hi, hj]
      simp only [columnFun, inner_smul_left, inner_smul_right, RCLike.inner_apply]
      ring
    _ = _ := by
      rw [integral_prod_mul (fun n => ⟪solidModeVector modes i n, solidModeVector modes j n⟫_ℂ)
        (fun p => ⟪f p, g p⟫_ℂ), hInt]

private def column (j : ModeIndex) : AreaRadialLp →ₗᵢ[ℂ] areaTipScreen :=
  (columnLinear j).isometryOfInner fun f g => by
    change ⟪columnPoint j f, columnPoint j g⟫_ℂ = _
    rw [column_inner, ite_eq_left rfl, one_mul]

private theorem column_orthogonal :
    OrthogonalFamily ℂ (fun _ : ModeIndex => AreaRadialLp) column := by
  intro i j hij f g
  change ⟪columnPoint i f, columnPoint j g⟫_ℂ = 0
  rw [column_inner, ite_eq_right hij, zero_mul]

private theorem rowProduct_memLp (j : ModeIndex) (u : AreaTipLp) :
    MemLp (fun q => ⟪solidModeVector modes j q.1, u q⟫_ℂ) 2 radialAngularMeasure := by
  refine (Lp.memLp u).of_le_mul (c := ‖solidRow j‖) ?_ (.of_forall fun q => ?_)
  · exact ((solidModeVector_continuous modes j).comp continuous_fst).aestronglyMeasurable.inner
      (Lp.aestronglyMeasurable u)
  · exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (row_bound j q.1) (norm_nonneg _))

private def radialCoefficient (j : ModeIndex) (u : AreaTipLp) (p : Ioi (0 : ℝ)) : ℂ :=
  solidModeCoefficient modes j (fun n => u (n, p))

private theorem radialCoefficient_memLp (j : ModeIndex) (u : AreaTipLp) :
    MemLp (radialCoefficient j u) 2 areaRadialMeasure :=
  memLp_angularIntegral (rowProduct_memLp j u)

private theorem column_pair (j : ModeIndex) (f : AreaRadialLp) (u : areaTipScreen) :
    ⟪column j f, u⟫_ℂ =
      ⟪f, (radialCoefficient_memLp j (u : AreaTipLp)).toLp _⟫_ℂ := by
  change ⟪(columnPoint j f : AreaTipLp), (u : AreaTipLp)⟫_ℂ = _
  rw [L2.inner_def, L2.inner_def]
  have hInt : Integrable (fun q => ⟪columnFun j f q, (u : AreaTipLp) q⟫_ℂ)
      (solid.prod areaRadialMeasure) :=
    (L2.integrable_inner (𝕜 := ℂ) (columnPoint j f : AreaTipLp) (u : AreaTipLp)).congr
      ((columnPoint_ae j f).mono fun _ h => by dsimp only; rw [h])
  calc
    _ = ∫ q, ⟪columnFun j f q, (u : AreaTipLp) q⟫_ℂ ∂solid.prod areaRadialMeasure :=
      integral_congr_ae ((columnPoint_ae j f).mono fun _ h => by dsimp only; rw [h])
    _ = ∫ p, (starRingEnd ℂ) (f p) * radialCoefficient j (u : AreaTipLp) p ∂areaRadialMeasure := by
      rw [integral_prod_symm _ hInt]
      simp only [columnFun, inner_smul_left, radialCoefficient, solidModeCoefficient,
        integral_const_mul]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [(radialCoefficient_memLp j (u : AreaTipLp)).coeFn_toLp] with p hp
      rw [hp, RCLike.inner_apply]
      exact mul_comm _ _

private theorem ae_radius_section {P : Angle × Ioi (0 : ℝ) → Prop}
    (h : ∀ᵐ q ∂radialAngularMeasure, P q) :
    ∀ᵐ p ∂areaRadialMeasure, ∀ᵐ n ∂solid, P (n, p) :=
  Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := areaRadialMeasure)
    (ν := solid)).quasiMeasurePreserving.ae h)

private theorem angularSection_memLp (u : AreaTipLp) :
    ∀ᵐ p ∂areaRadialMeasure, MemLp (fun n => u (n, p)) 2 solid := by
  filter_upwards [(Lp.aestronglyMeasurable u).prodMk_right,
    ((Lp.memLp u).norm.integrable_sq).prod_left_ae] with p hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).2 hi

private theorem angularSection_zero {f : Angle → RealFrameFibre} (hf : MemLp f 2 solid)
    (hS : ∀ᵐ n ∂solid, Screen n.val (WithLp.ofLp (f n)))
    (h : ∀ j : ModeIndex, solidModeCoefficient modes j f = 0) : f =ᵐ[solid] 0 := by
  let y : areaAngularScreen := ⟨hf.toLp f, (areaAngularScreen_mem_iff _).2 (by
    filter_upwards [hf.coeFn_toLp, hS] with n hn hs
    rwa [hn])⟩
  have hz : y = 0 := by
    apply areaAngularScreenBasis.repr.injective
    apply lp.ext
    funext j
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply]
    change ⟪(areaAngularScreenBasis j : Lp RealFrameFibre 2 solid), hf.toLp f⟫_ℂ = 0
    rw [areaAngularScreenBasis_row, ← solidModeCoefficient_inner modes j hf]
    exact h j
  have he : hf.toLp f = 0 := congrArg Subtype.val hz
  exact hf.coeFn_toLp.symm.trans (by rw [he]; exact Lp.coeFn_zero _ _ _)

private theorem column_total (u : areaTipScreen)
    (h : ∀ (j : ModeIndex) (f : AreaRadialLp), ⟪column j f, u⟫_ℂ = 0) : u = 0 := by
  let v : AreaTipLp := u
  have hcoef (j : ModeIndex) : radialCoefficient j v =ᵐ[areaRadialMeasure] 0 := by
    let f := (radialCoefficient_memLp j v).toLp _
    have hf : f = 0 := inner_self_eq_zero.mp ((column_pair j f u).symm.trans (h j f))
    refine (radialCoefficient_memLp j v).coeFn_toLp.symm.trans ?_
    change (f : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure] 0
    rw [hf]
    exact Lp.coeFn_zero _ _ _
  have hzero : ∀ᵐ p ∂areaRadialMeasure, (fun n => v (n, p)) =ᵐ[solid] 0 := by
    filter_upwards [angularSection_memLp v, ae_radius_section u.property,
      ae_all_iff.mpr hcoef] with p hp hs hc
    exact angularSection_zero hp hs hc
  let w := (Lp.aestronglyMeasurable v).mk v
  have hw : StronglyMeasurable w := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk
  have hwEq : v =ᵐ[radialAngularMeasure] w := (Lp.aestronglyMeasurable v).ae_eq_mk
  have hzero' : ∀ᵐ q ∂areaRadialMeasure.prod solid, w q.swap = 0 := by
    apply (Measure.ae_prod_iff_ae_ae
      ((hw.measurable.comp measurable_swap) (measurableSet_singleton 0))).2
    filter_upwards [hzero, ae_radius_section hwEq] with p hp he
    filter_upwards [hp, he] with n hn hn'
    exact hn'.symm.trans hn
  have hz : w =ᵐ[radialAngularMeasure] 0 := by
    have he := (Measure.measurePreserving_swap (μ := solid)
      (ν := areaRadialMeasure)).quasiMeasurePreserving.ae hzero'
    exact he.mono fun q hq => by
      change w q = (0 : RealFrameFibre)
      simpa only [Prod.swap_swap] using hq
  exact Subtype.ext (Lp.ext (hwEq.trans (hz.trans (Lp.coeFn_zero _ _ _).symm)))

private theorem screenHilbertSum :
    IsHilbertSum ℂ (fun _ : ModeIndex => AreaRadialLp) column := by
  refine IsHilbertSum.mk column_orthogonal ?_
  let K : Submodule ℂ areaTipScreen := ⨆ j, LinearMap.range (column j).toLinearMap
  change ⊤ ≤ K.topologicalClosure
  have hK : Kᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro u hu
    rw [Submodule.mem_bot]
    apply column_total
    intro j f
    exact (K.mem_orthogonal u).mp hu _ (Submodule.mem_iSup_of_mem j ⟨f, rfl⟩)
  rw [← K.orthogonal_orthogonal_eq_closure, hK, Submodule.bot_orthogonal_eq_top]

/-- Angular analysis of the full unweighted screened product in the original
scalar, odd and polar modes. Each coefficient is in `L²(dp)` on `p > 0`. -/
def areaTipCoordinates : areaTipScreen ≃ₗᵢ[ℂ] AreaScreenCoordinates :=
  screenHilbertSum.linearIsometryEquiv

/-- The actual Cartesian screen in complete chiral angular coordinates. -/
def areaEnclosureScreenCoordinates (t : ℝ) : dialScreen ≃ₗᵢ[ℂ] AreaScreenCoordinates :=
  (areaEnclosureScreenPolar t).trans areaTipCoordinates

/-- Each coordinate is the Bochner angular coefficient against the original row. -/
theorem areaTipCoordinates_apply_ae (u : areaTipScreen) (j : ModeIndex) :
    ((areaTipCoordinates u j : AreaRadialLp) : Ioi (0 : ℝ) → ℂ)
      =ᵐ[areaRadialMeasure] fun p => solidModeCoefficient modes j (fun n => (u : AreaTipLp) (n, p)) := by
  classical
  have he : areaTipCoordinates u j = (radialCoefficient_memLp j (u : AreaTipLp)).toLp _ := by
    apply ext_inner_left ℂ
    intro f
    rw [← lp.inner_single_left j f (areaTipCoordinates u),
      ← areaTipCoordinates.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
    change ⟪screenHilbertSum.linearIsometryEquiv.symm (lp.single 2 j f), u⟫_ℂ = _
    rw [screenHilbertSum.linearIsometryEquiv_symm_apply_single]
    exact column_pair j f u
  rw [he]
  exact (radialCoefficient_memLp j (u : AreaTipLp)).coeFn_toLp

/-- The physical Cartesian coordinate formula uses the published tip chart
with its exact phase and radial half-density. -/
theorem areaEnclosureScreenCoordinates_apply_ae (t : ℝ) (v : dialScreen) (j : ModeIndex) :
    ((areaEnclosureScreenCoordinates t v j : AreaRadialLp) : Ioi (0 : ℝ) → ℂ)
      =ᵐ[areaRadialMeasure] fun p => solidModeCoefficient modes j
        (fun n => areaEnclosureTipChart t (frameRep (v : RealFrameAmbient)) (n, p)) := by
  filter_upwards [areaTipCoordinates_apply_ae (areaEnclosureScreenPolar t v) j,
    ae_radius_section (areaEnclosureScreenPolar_ae t v)] with p hp hS
  change areaTipCoordinates (areaEnclosureScreenPolar t v) j p = _
  rw [hp, solidModeCoefficient, solidModeCoefficient]
  exact integral_congr_ae (hS.mono fun _ h => by dsimp only; rw [h])

/-- A single Hilbert-sum coordinate synthesizes the original angular row
times its positive-radial representative. -/
theorem areaTipCoordinates_symm_single_ae (j : ModeIndex) (f : AreaRadialLp) :
    ((areaTipCoordinates.symm (lp.single 2 j f) : AreaTipLp) :
      Angle × Ioi (0 : ℝ) → RealFrameFibre) =ᵐ[radialAngularMeasure]
        fun q => f q.2 • solidModeVector modes j q.1 := by
  change ((screenHilbertSum.linearIsometryEquiv.symm (lp.single 2 j f) : AreaTipLp) :
    Angle × Ioi (0 : ℝ) → RealFrameFibre) =ᵐ[radialAngularMeasure] _
  rw [screenHilbertSum.linearIsometryEquiv_symm_apply_single]
  exact columnPoint_ae j f

/-- The actual physical momentum projection multiplies every radial
coordinate by the same Borel indicator of the radius. -/
theorem areaEnclosureScreenCoordinates_mask (t : ℝ) (v : dialScreen) (s : Set ℝ)
    (hs : MeasurableSet s) (j : ModeIndex) :
    ((areaEnclosureScreenCoordinates t (areaEnclosureScreenMomentum.P s v) j : AreaRadialLp) :
      Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure]
        (((↑) : Ioi (0 : ℝ) → ℝ) ⁻¹' s).indicator
          ((areaEnclosureScreenCoordinates t v j : AreaRadialLp) : Ioi (0 : ℝ) → ℂ) := by
  let u := areaEnclosureScreenPolar t v
  let w := areaEnclosureScreenPolar t (areaEnclosureScreenMomentum.P s v)
  filter_upwards [areaTipCoordinates_apply_ae u j, areaTipCoordinates_apply_ae w j,
    ae_radius_section (areaEnclosureScreenPolar_mask t v s hs)] with p hp hcut hS
  change areaTipCoordinates w j p = (((↑) : Ioi (0 : ℝ) → ℝ) ⁻¹' s).indicator
    (fun p => areaTipCoordinates u j p) p
  rw [hcut]
  by_cases h : p.val ∈ s
  · rw [indicator_of_mem (show p ∈ ((↑) : Ioi (0 : ℝ) → ℝ) ⁻¹' s from h), hp]
    apply integral_congr_ae
    filter_upwards [hS] with n hn
    rw [hn, indicator_of_mem (show (n, p) ∈
      (fun q : Angle × Ioi (0 : ℝ) => q.2.val) ⁻¹' s from h)]
  · rw [indicator_of_notMem (show p ∉ ((↑) : Ioi (0 : ℝ) → ℝ) ⁻¹' s from h)]
    change (∫ n, ⟪solidModeVector modes j n, (w : AreaTipLp) (n, p)⟫_ℂ ∂solid) = 0
    rw [← integral_zero Angle ℂ]
    apply integral_congr_ae
    filter_upwards [hS] with n hn
    rw [hn, indicator_of_notMem (show (n, p) ∉
      (fun q : Angle × Ioi (0 : ℝ) => q.2.val) ⁻¹' s from h), inner_zero_right]

/-- Finite sums of the original radial-angular coordinates converge in the
full Cartesian screen norm, for every physical vector and every tip date. -/
theorem areaEnclosureScreenCoordinates_hasSum (t : ℝ) (v : dialScreen) :
    HasSum (fun j => (areaEnclosureScreenCoordinates t).symm
      (lp.single 2 j (areaEnclosureScreenCoordinates t v j))) v := by
  let x := areaEnclosureScreenCoordinates t v
  have h := screenHilbertSum.hasSum_linearIsometryEquiv_symm x
  have h' := ((areaEnclosureScreenPolar t).symm.toLinearIsometry.toContinuousLinearMap).hasSum h
  simpa only [areaEnclosureScreenCoordinates, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, areaTipCoordinates,
    screenHilbertSum.linearIsometryEquiv_symm_apply_single,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry, x, LinearIsometryEquiv.symm_apply_apply] using h'

/-- Vectors with finite support in the original mode index are dense in
the actual Cartesian screen with its original Hilbert norm. -/
theorem areaEnclosureScreenCoordinates_finite_dense (t : ℝ) :
    Dense {v : dialScreen | (Function.support
      (fun j => areaEnclosureScreenCoordinates t v j)).Finite} := by
  intro v
  refine mem_closure_of_tendsto (areaEnclosureScreenCoordinates_hasSum t v)
    (Eventually.of_forall fun s => ?_)
  apply s.finite_toSet.subset
  intro j hj
  by_contra hjs
  apply hj
  change (areaEnclosureScreenCoordinates t)
      (∑ i ∈ s, (areaEnclosureScreenCoordinates t).symm
        (lp.single 2 i (areaEnclosureScreenCoordinates t v i))) j = 0
  rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact lp.single_apply_ne _ _ _ (fun h => hjs (h ▸ hi))

end QG.Scalar.Laboratory
