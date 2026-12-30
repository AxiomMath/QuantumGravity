import QG.Scalar.Geometry.Radial.Mesh.RadialFittedSymbolBound
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Measurability of the actual greatest six-mass sphere and its fitted
defect from joint measurable physical fields. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule units)
open private radial_ray_hasDerivAt firstAngle radial_value_bounds
  areaRadius_deriv_lower_of_superharmonic from QG.Scalar.Geometry.Radial.Evolution.RadialOuterSphere
open private regularSolve_laplacian_nonpos from QG.Scalar.Geometry.Radial.Evolution.RadialConformalTail

set_option maxHeartbeats 900000
set_option synthInstance.maxSize 2048

/-- The greatest six-mass sphere lies on a strictly increasing part of
the area radius, with room to its left on the same increasing ray. -/
theorem regularSolve_outerSixSphere_increasing_ray {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (hs : regularSolve q a ψ) (hm : 0 < mass ψ) :
    2 * mass ψ < sSup (sixSphere ψ) ∧ sSup (sixSphere ψ) ≤ 6 * mass ψ ∧
      StrictMonoOn (areaRadius ψ) (Ici (2 * mass ψ)) := by
  have hSign := regularSolve_laplacian_nonpos hs
  obtain ⟨_, _, _, hReg, hInt, hEnd, _, _⟩ := hs
  let l := 2 * mass ψ
  let u := 6 * mass ψ
  have hl : 0 < l := by dsimp only [l]; positivity
  have hlu : l ≤ u := by dsimp only [l, u]; linarith
  have hDiff (r : ℝ) (hr : r ∈ Ici l) : DifferentiableAt ℝ (areaRadius ψ) r :=
    differentiableAt_id.mul
      ((radial_ray_hasDerivAt (hReg 1) firstAngle (hl.trans_le hr)).differentiableAt.pow 2)
  have hCont : ContinuousOn (areaRadius ψ) (Ici l) :=
    fun r hr => (hDiff r hr).continuousAt.continuousWithinAt
  have hMono : StrictMonoOn (areaRadius ψ) (Ici l) :=
    strictMonoOn_of_deriv_pos (convex_Ici l) hCont fun r hr =>
      (by norm_num : (0 : ℝ) < 1 / 2).trans_le
        (areaRadius_deriv_lower_of_superharmonic (hReg 2) hInt hSign hEnd hm (interior_subset hr))
  have hlVal := radial_value_bounds (hReg 2) hInt hSign hEnd hl
  have hlCap : ψ l ≤ 5 / 4 := by
    have h := hlVal.2
    dsimp only [l] at h
    field_simp [hm.ne'] at h
    nlinarith only [h]
  have hlCross : areaRadius ψ l < u := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hlVal.1) hlCap 2)
      hl.le).trans_lt ?_
    dsimp only [l, u]
    linarith only [hm]
  have huVal := (radial_value_bounds (hReg 2) hInt hSign hEnd (hl.trans_le hlu)).1
  have huCross : u ≤ areaRadius ψ u := by
    change u ≤ u * ψ u ^ 2
    exact le_mul_of_one_le_right (hl.le.trans hlu) (one_le_pow₀ huVal)
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hlu (hCont.mono fun _ hx => hx.1)
    (show u ∈ Icc (areaRadius ψ l) (areaRadius ψ u) from ⟨hlCross.le, huCross⟩)
  have hGreat : IsGreatest (sixSphere ψ) r := by
    refine ⟨⟨hl.trans_le hr.1, he⟩, fun b hb => le_of_not_gt fun hbr => ?_⟩
    exact (hMono hr.1 (hr.1.trans hbr.le) hbr).ne (he.trans hb.2.symm)
  rw [hGreat.csSup_eq]
  refine ⟨lt_of_le_of_ne hr.1 (fun h => hlCross.ne ?_), hr.2, hMono⟩
  exact (congrArg (areaRadius ψ) h).trans he

/-- The original greatest root is a measurable function of a measurable
ADM mass and measurable fixed-radius conformal evaluations. -/
theorem measurable_outerSixSphere {T : Type*} [MeasurableSpace T]
    {q : T → Amp} {a : T → Aux} {ψ : T → ℝ → ℝ}
    (hs : ∀ t, regularSolve (q t) (a t) (ψ t)) (hm : ∀ t, 0 < mass (ψ t))
    (hM : Measurable (fun t => mass (ψ t)))
    (hψ : ∀ (r : ℚ), (0 : ℝ) < r → Measurable (fun t => ψ t r)) :
    Measurable (fun t => sSup (sixSphere (ψ t))) := by
  apply measurable_of_Ioi
  intro c
  let U (r : ℚ) : Set T :=
    {t | (0 : ℝ) < r ∧ c < r ∧ 2 * mass (ψ t) < r ∧ areaRadius (ψ t) r < 6 * mass (ψ t)}
  have hU (r : ℚ) : MeasurableSet (U r) := by
    by_cases hr : (0 : ℝ) < r
    · exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((measurableSet_lt (hM.const_mul 2) measurable_const).inter
          (measurableSet_lt ((hψ r hr).pow_const 2 |>.const_mul (r : ℝ)) (hM.const_mul 6))))
    · have he : U r = ∅ := eq_empty_iff_forall_notMem.mpr fun _ ht => hr ht.1
      rw [he]
      exact MeasurableSet.empty
  have he : (fun t => sSup (sixSphere (ψ t))) ⁻¹' Ioi c = ⋃ r : ℚ, U r := by
    ext t
    let r₀ := sSup (sixSphere (ψ t))
    let l := 2 * mass (ψ t)
    have hl : 0 < l := mul_pos (by norm_num) (hm t)
    obtain ⟨hlr, _, hMono⟩ := regularSolve_outerSixSphere_increasing_ray (hs t) (hm t)
    have hEq := (regularSolve_outerSixSphere (hs t) (hm t)).1.1.2
    change c < r₀ ↔ t ∈ ⋃ r : ℚ, U r
    rw [mem_iUnion]
    constructor
    · intro hc
      obtain ⟨r, hr, hr₀⟩ := exists_rat_btwn (max_lt hc hlr)
      obtain ⟨hcr, hlr'⟩ := max_lt_iff.mp hr
      exact ⟨r, hl.trans hlr', hcr, hlr',
        (hMono hlr'.le hlr.le hr₀).trans_eq hEq⟩
    · rintro ⟨r, _, hcr, hlr', hr⟩
      refine hcr.trans (lt_of_not_ge fun hle => hr.not_ge ?_)
      exact hEq.symm.trans_le (hMono.monotoneOn hlr.le hlr'.le hle)
  rw [he]
  exact MeasurableSet.iUnion hU

private theorem measurable_deriv_of_joint {T : Type*} [MeasurableSpace T]
    {f : T → ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    (hd : ∀ t r, DifferentiableAt ℝ (f t) r) :
    Measurable (fun p : T × ℝ => deriv (f p.1) p.2) := by
  let h (n : ℕ) := (1 : ℝ) / (n + 1)
  have hh : Tendsto h atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n => by
      change 0 < h n
      dsimp only [h]
      positivity⟩
  let F (n : ℕ) (p : T × ℝ) := (h n)⁻¹ • (f p.1 (p.2 + h n) - f p.1 p.2)
  apply measurable_of_tendsto_metrizable (f := F)
  · intro n
    change Measurable (fun p : T × ℝ =>
      (h n)⁻¹ * (Function.uncurry f (p.1, p.2 + h n) - Function.uncurry f p))
    exact ((hf.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub hf).const_mul _
  · exact tendsto_pi_nhds.mpr fun p => (hd p.1 p.2).hasDerivAt.tendsto_slope_zero_right.comp hh

private theorem measurable_partialD_of_joint {T : Type*} [MeasurableSpace T]
    {f : T → Space3 → ℝ} (hf : Measurable (Function.uncurry f))
    (hd : ∀ t x, DifferentiableAt ℝ (f t) x) (i : Axis) :
    Measurable (fun p : T × Space3 => partialD (f p.1) i p.2) := by
  let G (p : T × Space3) (r : ℝ) := f p.1 (p.2 + r • axis i)
  have hG : Measurable (Function.uncurry G) :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add (measurable_snd.smul_const _)))
  have hD (p : T × Space3) (r : ℝ) :
      HasDerivAt (G p) (fderiv ℝ (f p.1) (p.2 + r • axis i) (axis i)) r := by
    have hline : HasDerivAt (fun r : ℝ => p.2 + r • axis i) (axis i) r := by
      simpa only [id_eq, one_smul] using (((hasDerivAt_id r).smul_const (axis i)).const_add p.2)
    exact (hd _ _).hasFDerivAt.comp_hasDerivAt r hline
  have h := (measurable_deriv_of_joint hG fun p r => (hD p r).differentiableAt).comp
    (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
  convert h using 1
  funext p
  simp only [Function.comp_apply, id_eq, (hD p 0).deriv, zero_smul, add_zero, partialD]

/-- Joint measurable conformal and shift slots of the original smooth
stationary solves determine a measurable ADM mass, greatest sphere and
normalized physical defect. The mass uses its given spatial Lebesgue
integral, and both radial and spatial derivatives are measurable limits
on the same parameter space. -/
theorem measurable_sixSphere_defect_of_auxiliary_slots {T : Type*} [MeasurableSpace T]
    {q : T → Amp} {a : T → Aux} {ψ : T → ℝ → ℝ}
    (hs : ∀ t, regularSolve (q t) (a t) (ψ t)) (hm : ∀ t, 0 < mass (ψ t))
    (hScalar : ∀ t, ScalarOnly (toEnergy units (q t)))
    (hConf : Measurable (fun p : T × Space3 => (a p.1).1.1 p.2))
    (hShift : ∀ i : Axis, Measurable (fun p : T × Space3 => (a p.1).1.2 i p.2)) :
    Measurable (fun t => 1 - areaMass (q t) (a t) (ψ t) (sSup (sixSphere (ψ t))) / mass (ψ t)) := by
  let U (t : T) (x : Space3) := ψ t ‖x‖
  have hUeq (p : T × Space3) : U p.1 p.2 =
      Real.sqrt (Real.sqrt (1 + (a p.1).1.1 p.2)) := by
    obtain ⟨hPos, he, _⟩ := (hs p.1).2.2.1 p.2
    have he' : 1 + (a p.1).1.1 p.2 = U p.1 p.2 ^ 4 := by
      rw [he]
      change 1 + (U p.1 p.2 ^ 4 - 1) = _
      ring
    rw [he', show (4 : ℕ) = 2 * 2 by decide, pow_mul,
      Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (show 0 ≤ U p.1 p.2 from hPos.le)]
  have hU : Measurable (Function.uncurry U) := by
    change Measurable (fun p : T × Space3 => U p.1 p.2)
    simp_rw [hUeq]
    exact Real.continuous_sqrt.measurable.comp
      (Real.continuous_sqrt.measurable.comp (hConf.const_add 1))
  have hUSmooth (t : T) (n : ℕ) : ContDiff ℝ n (U t) := (hs t).2.2.2.1 n
  have hGrad2 : Measurable (fun p : T × Space3 => grad2 (U p.1) p.2) := by
    unfold grad2
    apply Finset.measurable_sum
    intro i _
    apply measurable_partialD_of_joint
      (f := fun t => partialD (U t) i)
      (measurable_partialD_of_joint hU
        (fun t x => ((hUSmooth t 1).differentiable (by decide)) x) i)
    exact fun t x => ((partialD_smooth (m := 1) (hUSmooth t 2) i).differentiable (by decide)) x
  have hMass : Measurable (fun t => mass (ψ t)) :=
    (hGrad2.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.neg.div_const _
  have hPoint : Continuous radialPoint := continuous_id.smul continuous_const
  have hNorm (r : ℝ) (hr : 0 ≤ r) : ‖radialPoint r‖ = r := by
    simp [radialPoint, norm_smul, Real.norm_of_nonneg hr, axis]
  have hRoot := measurable_outerSixSphere hs hm hMass fun r hr => by
    have hh := hU.comp (measurable_id.prodMk (measurable_const (a := radialPoint r)))
    change Measurable (fun t => U t (radialPoint (r : ℝ))) at hh
    simpa only [U, hNorm _ hr.le] using hh
  let R (t : T) := sSup (sixSphere (ψ t))
  have hR (t : T) : 0 < R t := (regularSolve_outerSixSphere (hs t) (hm t)).1.1.1
  let V (t : T) (r : ℝ) := r * U t (radialPoint r) ^ 2
  have hV : Measurable (Function.uncurry V) :=
    measurable_snd.mul ((hU.comp (measurable_fst.prodMk (hPoint.measurable.comp measurable_snd))).pow_const 2)
  have hVSmooth (t : T) : Differentiable ℝ (V t) := by
    have hLine : Differentiable ℝ radialPoint := differentiable_id.smul_const _
    exact differentiable_id.mul ((((hUSmooth t 1).differentiable (by decide)).comp hLine).pow 2)
  have hEvalR : Measurable (fun t => (t, R t)) := measurable_id.prodMk hRoot
  have hEvalX : Measurable (fun t => (t, radialPoint (R t))) :=
    measurable_id.prodMk (hPoint.measurable.comp hRoot)
  have hArea : Measurable (fun t => areaRadius (ψ t) (R t)) := by
    have h := hV.comp hEvalR
    change Measurable (fun t => V t (R t)) at h
    convert h using 1
    funext t
    simp only [V, U, hNorm _ (hR t).le, areaRadius]
  have hAreaDeriv : Measurable (fun t => deriv (areaRadius (ψ t)) (R t)) := by
    have h := (measurable_deriv_of_joint hV hVSmooth).comp hEvalR
    change Measurable (fun t => deriv (V t) (R t)) at h
    convert h using 1
    funext t
    have heq : V t =ᶠ[𝓝 (R t)] areaRadius (ψ t) := by
      filter_upwards [Ioi_mem_nhds (hR t)] with r hr
      exact congrArg (fun z : ℝ => r * ψ t z ^ 2) (hNorm r (le_of_lt hr))
    exact heq.deriv_eq.symm
  have hψr : Measurable (fun t => ψ t (R t)) := by
    have h := hU.comp hEvalX
    change Measurable (fun t => U t (radialPoint (R t))) at h
    have he : (fun t => U t (radialPoint (R t))) = (fun t => ψ t (R t)) :=
      funext fun t => congrArg (ψ t) (hNorm _ (hR t).le)
    rwa [he] at h
  have hPartial (i j : Axis) :
      Measurable (fun p : T × Space3 => partialD ((a p.1).1.2 i) j p.2) :=
    measurable_partialD_of_joint (hShift i) (fun t x =>
      ((((hs t).2.1.regular _ (auxiliarySlot_mem (a t) (false, some i))).1 1).differentiable
        (by decide)) x) j
  have hMom : Measurable (fun p : T × Space3 =>
      spatialMomentum units (toEnergy units (q p.1)) (a p.1) p.2 1 1) := by
    simp_rw [fun t => scalar_momentum_longitudinal units (hScalar t) (a t)]
    exact ((hPartial 1 1).add (hPartial 1 1)).sub
      ((Finset.measurable_sum Finset.univ fun i _ => hPartial i i).const_mul (2 / 3 * kr 1 1))
  have hCurv (t : T) : angularCurvature (q t) (a t) (R t) =
      units.gamma * ψ t (R t) ^ 2 *
        spatialMomentum units (toEnergy units (q t)) (a t) (radialPoint (R t)) 1 1 := by
    let x := radialPoint (R t)
    have hEq := (hs t).2.2.1
    have hGeom := (conformal_stationary_geometry (hs t).2.1 (hScalar t)
      (fun y => (hEq y).2.1) (fun y => (hEq y).1.le)).1
    unfold angularCurvature
    change (CommonDevelopment.cauchyData units (a t) (toEnergy units (q t))).curvature x 1 1 = _
    rw [conformal_curvature hGeom (hEq x).1 (scalar_momentum_trace units (hScalar t) (a t) x),
      show ‖x‖ = R t from hNorm _ (hR t).le]
    rfl
  have hAngular : Measurable (fun t => angularCurvature (q t) (a t) (R t)) := by
    let F (t : T) :=
      spatialMomentum units (toEnergy units (q t)) (a t) (radialPoint (R t)) 1 1
    have hF := Measurable.comp hMom hEvalX
    change Measurable F at hF
    change ∀ t, angularCurvature (q t) (a t) (R t) = units.gamma * ψ t (R t) ^ 2 * F t at hCurv
    rw [funext hCurv]
    exact ((hψr.pow_const (2 : ℕ)).const_mul units.gamma).mul hF
  have hE := (hAreaDeriv.div (hψr.pow_const (2 : ℕ))).pow_const (2 : ℕ)
  have hN := ((hArea.mul hAngular).div (hψr.pow_const (4 : ℕ))).pow_const (2 : ℕ)
  have hTerm := ((measurable_const (a := (1 : ℝ))).sub hE).add hN
  have hResult := (measurable_const (a := (1 : ℝ))).sub
    (((hArea.div_const (2 : ℝ)).mul hTerm).div hMass)
  exact hResult

/-- The active projected orbit needs only the conformal and shift fields
on its measurable subtype. The original physical defect is then a.e.
strongly measurable for the restricted translation Lebesgue measure. -/
theorem stage_projected_six_aestronglyMeasurable_of_auxiliary_slots {s : Schedule} {j : ℕ}
    (S : Stage s j) {z : Amp} (hz : Amplitude z) (hValid : S.valid)
    (hProj : ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
      S.project (DS.translate y z) ∈ S.tube)
    (hAux : let w (y : Space3) := S.project (DS.translate y z)
      let U := {y : Space3 | S.edge < probePower S.probe (w y)}
      ∀ i : Option Axis, Measurable (fun p : U × Space3 =>
        auxiliarySlot (S.solve (S.radialData (w p.1))) (false, i) p.2)) :
    AEStronglyMeasurable (fun y => S.six (S.project (DS.translate y z)))
      (volume.restrict {y : Space3 |
        S.edge < probePower S.probe (S.project (DS.translate y z))}) := by
  let w (y : Space3) := S.project (DS.translate y z)
  let U := {y : Space3 | S.edge < probePower S.probe (w y)}
  have hU : MeasurableSet U := (isOpen_lt continuous_const
    (stage_projected_probePower_continuous_tendsto S hz).1).measurableSet
  let q (y : U) := S.radialData (w y)
  let a (y : U) := S.solve (q y)
  let ψ (y : U) := S.conformal (q y)
  obtain ⟨_, _, hLower, _, _, hLaw⟩ := hValid
  have hs (y : U) := hLaw (w y) (hProj y y.prop)
  have hReg (y : U) : regularSolve (q y) (a y) (ψ y) := (hs y).2.2.2.2.1
  have hM (y : U) : 0 < mass (ψ y) := hLower.trans_le (hs y).2.2.2.2.2.1
  have hDef := measurable_sixSphere_defect_of_auxiliary_slots hReg hM
    (fun y => scalarOnly_spherical_energy _)
    (hAux none) (fun i => hAux (some i))
  let F (y : U) := S.six (w y)
  have hF : Measurable F := hDef
  let G := Function.extend (fun y : U => (y : Space3)) F (fun _ => (0 : ℝ))
  have hG : Measurable G := (MeasurableEmbedding.subtype_coe hU).measurable_extend hF measurable_const
  apply hG.aestronglyMeasurable.congr
  exact (ae_restrict_mem hU).mono fun y hy =>
    (Function.Injective.extend_apply Subtype.coe_injective F (fun _ => (0 : ℝ)) (⟨y, hy⟩ : U))

/-- The exact strong graph representatives supply continuous physical
slots along any continuous free coordinate family on which the stationary
solutions agree with the graph. Spatial dilation preserves this property. -/
theorem continuous_phaseSix_auxiliary_slots_of_graph
    {T : Type*} [TopologicalSpace T]
    (p : T → Canonical.BH.RegularFlow.Phase) (hp : Continuous p)
    (Z : Canonical.BH.RegularFlow.Phase → (AuxiliarySlot → Dirichlet.ScalarCompletion 6))
    (hZ : ContinuousOn Z (range p)) (base : Aux)
    (hb : ∀ i : AuxiliarySlot, Continuous (auxiliarySlot base i))
    {a : T → Aux} (L : ℝ)
    (ha : ∀ t, a t = dilatedAux L (Dirichlet.phaseSixAuxiliary base (p t, Z (p t)))) :
    ∀ i : Option Axis, Continuous (fun w : T × Space3 => auxiliarySlot (a w.1) (false, i) w.2) := by
  have hZp : Continuous (Z ∘ p) := hZ.comp_continuous hp fun t => mem_range_self t
  intro i
  let x (w : T × Space3) : Space3 := L⁻¹ • w.2
  have hx : Continuous x := (continuous_const_smul (T := Space3) L⁻¹).comp continuous_snd
  have hq : Continuous (fun t => Z (p t) (false, i)) :=
    (continuous_apply (false, i)).comp hZp
  let D := Dirichlet.dirichletValue 4
  have hInc : Continuous (fun w : T × Space3 => D (Z (p w.1) (false, i)) (x w)) :=
    ((D.continuous.comp hq).comp continuous_fst).eval hx
  refine (((hb (false, i)).comp hx).add hInc).congr fun w => ?_
  rw [ha]
  have he (c : Aux) : auxiliarySlot (dilatedAux L c) (false, i) w.2 =
      auxiliarySlot c (false, i) (x w) := by
    cases i <;> rfl
  rw [he, Dirichlet.phaseSixAuxiliary_slot, Dirichlet.nativeAuxiliaryIncrement_slot]
  rfl

/-- With the physical auxiliary fields measurable on the active orbit,
the same stage and order-six overlap satisfy the original fitted tube
contract. -/
theorem continuation_stage_onTube_of_fitted_measurable_auxiliary
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {d : ℝ} (hd : 0 < d) {B : ℕ → ℝ}
    (chart : Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    {s : Schedule} {j : ℕ} (S : Stage s j) {L : ℝ} (hL : L ∈ Icc (1 / 4 : ℝ) 4)
    {z : Amp} (hz : Amplitude z) (hValid : S.valid) (hInput : z ∈ S.tube)
    (hProj : ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
      S.project (DS.translate y z) ∈ S.tube)
    (hPlaced : ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
      let q := S.radialData (S.project (DS.translate y z))
      let e := toEnergy units q
      S.solve q = dilatedSolve L (A.solve t) e ∧
      xNorm 6 (e - toEnergy units (scalar (L • dilate L (toAmp units (A.y t))))) <
        d / (2 * 4 ^ (6 : ℕ)))
    (hAux : let w (y : Space3) := S.project (DS.translate y z)
      let U := {y : Space3 | S.edge < probePower S.probe (w y)}
      ∀ i : Option Axis, Measurable (fun p : U × Space3 =>
        auxiliarySlot (S.solve (S.radialData (w p.1))) (false, i) p.2)) :
    S.onTube z :=
  continuation_stage_onTube_of_fitted_overlap A t hd chart S hL hz hValid hInput hProj hPlaced
    (stage_projected_six_aestronglyMeasurable_of_auxiliary_slots S hz hValid hProj hAux)

end QG.Scalar.Geometry
