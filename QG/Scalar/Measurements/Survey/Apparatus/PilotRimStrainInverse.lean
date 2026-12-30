import QG.Scalar.Measurements.Survey.Apparatus.PilotRimTraceFreeSource
import QG.Scalar.Geometry.Flow.SolvedSmooth
import QG.Scalar.Geometry.Flow.EinsteinFlow
import QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! End-normalized inversion of the radial strain in the original isotropic chart. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff Interval

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.BH.RegularFlow QG.Canonical.BH.FractionSymbol
open private norm_radialPoint_of_nonneg from QG.Scalar.Measurements.Survey.Apparatus.PilotRimLapseShell

/-- Inversion on the complete positive radial slice. The measure on the end is
one-dimensional Lebesgue measure. -/
theorem rimStrainInverse {U S : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hU : ∀ t ≥ r, DifferentiableAt ℝ U t)
    (hStrain : ∀ t ≥ r, deriv U t - U t / t = S t)
    (hTail : IntegrableOn (fun t => S t / t) (Ioi r))
    (hEnd : Tendsto (fun t => U t / t) atTop (𝓝 0)) :
    U r = -r * ∫ t in Ioi r, S t / t := by
  have hQ (t : ℝ) (ht : t ∈ Ici r) : HasDerivAt (fun t => U t / t) (S t / t) t := by
    have hpos := hr.trans_le ht
    have h := ((hU t ht).hasDerivAt.div (hasDerivAt_id' t) hpos.ne')
    apply h.congr_deriv
    change (deriv U t * t - U t * 1) / t^2 = S t / t
    rw [← hStrain t ht]
    field_simp [hpos.ne']
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hQ hTail hEnd
  rw [h,zero_sub]
  field_simp [hr.ne']

/-- The readout of the time derivative in the original auxiliary space
decays at the radial end. -/
theorem rimAuxiliarySlot_rate_end {A : ℝ → Auxiliary 2} {a : Auxiliary 2}
    (hA : HasDerivAt A a (0 : ℝ)) (i : AuxiliarySlot) :
    Tendsto (fun r => deriv (fun t => auxiliarySlot (realizeAux (A t)) i (radialPoint r)) 0)
      atTop (𝓝 0) := by
  have hProper : Tendsto radialPoint atTop (Bornology.cobounded Space3) := by
    apply atTop_basis_Ioi.cobounded_of_norm.tendsto_right_iff.mpr
    intro R _
    filter_upwards [eventually_gt_atTop R, eventually_ge_atTop (0 : ℝ)] with r hR hr
    change R < ‖radialPoint r‖
    simpa only [norm_radialPoint_of_nonneg hr] using hR
  apply ((scalarValue_tendsto (slot i a)).comp hProper).congr'
  filter_upwards [] with r
  let ev := (scalarValue (radialPoint r)).comp (slot i)
  simp only [auxiliarySlot_realizeAux]
  change ev a = deriv (ev ∘ A) 0
  exact (ev.hasFDerivAt.comp_hasDerivAt 0 hA).deriv.symm

/-- The solved trajectory in the original analytic stationary graph supplies
the required end condition on its date derivative. -/
theorem rimSolvedShiftRate_end {κ : Constants} {B : StationaryEnergy κ}
    (G : PhaseGradient B) {s T : ℝ} {y : Amp} {f : ℝ → Amp}
    (hT : 0 < T) (hs : s ≤ G.radius) (hf : solves s G.grad y f T) :
    let U (r : ℝ) := deriv (fun t => (B.lift (f t)).2.2 0 (radialPoint r)) 0
    Tendsto U atTop (𝓝 0) ∧ Tendsto (fun r => U r / r) atTop (𝓝 0) := by
  intro U
  have h0 : (0 : ℝ) ∈ Ioo (-T) T := ⟨neg_lt_zero.mpr hT,hT⟩
  have hcoords : DifferentiableAt ℝ (coordinates 2 ∘ f) 0 :=
    ((G.solves_smooth hs hf 2).contDiffAt (isOpen_Ioo.mem_nhds h0)).differentiableAt
      (by simp)
  have hB : coordinates 2 (f 0) ∈ Metric.ball (0 : Phase) B.radius := by
    obtain ⟨hb,_,_⟩ := hf.2 0 (Ioo_subset_Icc_self h0)
    rw [Metric.mem_ball,dist_zero_right]
    exact (coordinates_norm_le_xNorm hb.1).trans_lt (hb.2.trans_le (hs.trans G.subset))
  have hA : DifferentiableAt ℝ (fun t => B.w (coordinates 2 (f t))) 0 :=
    (B.graph_analytic _ hB).differentiableAt.comp 0 hcoords
  have hEnd : Tendsto U atTop (𝓝 0) := rimAuxiliarySlot_rate_end hA.hasDerivAt (true,some 0)
  exact ⟨hEnd, by simpa only [div_eq_mul_inv,mul_zero] using hEnd.mul tendsto_inv_atTop_zero⟩



local notation "Reciprocal" d => C(Icc (0 : ℝ) (d⁻¹), ℝ)

private theorem rimWeighted_integrable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {μ : Measure ℝ} {g : ℝ → X} (hg : ∀ v : C(X,ℝ), Measurable (v ∘ g))
    {w : ℝ → ℝ} (hw : Integrable w μ) (v : C(X,ℝ)) :
    Integrable (fun r => w r * v (g r)) μ :=
  hw.mul_bdd (hg v).aestronglyMeasurable (.of_forall fun _ => ContinuousMap.norm_coe_le_norm _ _)

/-- Integration of a compact continuous profile read along a real observation
map, against an integrable density. -/
def rimWeightedReadout {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {μ : Measure ℝ} (g : ℝ → X) (hg : ∀ v : C(X,ℝ), Measurable (v ∘ g))
    {w : ℝ → ℝ} (hw : Integrable w μ) : C(X,ℝ) →L[ℝ] ℝ :=
  ({ toFun := fun v => ∫ r, w r * v (g r) ∂μ
     map_add' := fun v u => by
       simp only [ContinuousMap.add_apply,mul_add,
         integral_add (rimWeighted_integrable hg hw v) (rimWeighted_integrable hg hw u)]
     map_smul' := fun t v => by
       simp only [Real.ringHom_apply,ContinuousMap.smul_apply,smul_eq_mul]
       simp_rw [mul_left_comm (w _) t,integral_const_mul] } : C(X,ℝ) →ₗ[ℝ] ℝ).mkContinuous
    (∫ r, ‖w r‖ ∂μ) (fun v => by
      change ‖∫ r, w r * v (g r) ∂μ‖ ≤ (∫ r, ‖w r‖ ∂μ) * ‖v‖
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_mul_const]
      apply integral_mono ((rimWeighted_integrable hg hw v).norm) (hw.norm.mul_const _)
      intro r
      change ‖w r * v (g r)‖ ≤ ‖w r‖ * ‖v‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _))

private theorem rimTailWeight (b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun r : ℝ => 1/r^4) (Ioi b) ∧
      (∫ r in Ioi b, 1/r^4) = 1/(3*b^3) := by
  have hRead (r : ℝ) (hr : r ∈ Ioi b) : r ^ (-4 : ℝ) = 1/r^4 := by
    have hp : 0 < r := hb.trans hr
    rw [show (-4 : ℝ) = -(4 : ℝ) by norm_num,Real.rpow_neg hp.le]
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,Real.rpow_natCast,one_div]
  refine ⟨(integrableOn_Ioi_rpow_of_lt (a := -4) (by norm_num) hb).congr_fun hRead
    measurableSet_Ioi,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hRead,
    integral_Ioi_rpow_of_lt (by norm_num) hb,show (-4 : ℝ) + 1 = -3 by norm_num,
    Real.rpow_neg hb.le,show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
  ring

private def rimTailCoordinate {R : ℝ} (hR : 0 < R) (r : ℝ) : Icc (0 : ℝ) R⁻¹ :=
  projIcc 0 R⁻¹ (inv_nonneg.mpr hR.le) r⁻¹

private theorem rimTailCoordinate_eq {R r : ℝ} (hR : 0 < R) (hr : R ≤ r) :
    (rimTailCoordinate hR r : ℝ) = r⁻¹ := by
  exact congrArg Subtype.val (projIcc_of_mem (inv_nonneg.mpr hR.le) (show r⁻¹ ∈ Icc (0 : ℝ) R⁻¹ from
    ⟨inv_nonneg.mpr (hR.le.trans hr),inv_le_inv₀ (hR.trans_le hr) hR |>.mpr hr⟩))

private theorem rimTailMeasurable {R : ℝ} (hR : 0 < R) (v : Reciprocal R) :
    Measurable (v ∘ rimTailCoordinate hR) :=
  v.continuous.measurable.comp (continuous_projIcc.measurable.comp measurable_inv)

/-- The $r^{-4}$ weight and the actual reciprocal radius give a finite tail
readout. Its bound at any outer lower endpoint $b$ is $|v|/(3 b^3)$. -/
theorem rimTailReadout_bound {R b : ℝ} (hR : 0 < R) (hb : R ≤ b)
    (v : Reciprocal R) :
    IntegrableOn (fun r => v (rimTailCoordinate hR r) / r^4) (Ioi b) ∧
    ‖∫ r in Ioi b, v (rimTailCoordinate hR r) / r^4‖ ≤ ‖v‖ / (3*b^3) := by
  have hb' := hR.trans_le hb
  have hw := (rimTailWeight b hb').1
  have hInt : IntegrableOn (fun r => (1/r^4) * v (rimTailCoordinate hR r)) (Ioi b) :=
    rimWeighted_integrable (rimTailMeasurable hR) hw v
  have hEq (r : ℝ) : (1/r^4) * v (rimTailCoordinate hR r) = v (rimTailCoordinate hR r) / r^4 := by
    ring
  refine ⟨by simpa only [hEq] using hInt,?_⟩
  simp_rw [← hEq]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hLe : ∀ r ∈ Ioi b, ‖(1/r^4) * v (rimTailCoordinate hR r)‖ ≤ (1/r^4) * ‖v‖ := by
    intro r _
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (1/r^4 : ℝ))]
    exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm _ _) (by positivity)
  have h := setIntegral_mono_on hInt.norm (hw.mul_const ‖v‖) measurableSet_Ioi hLe
  rwa [integral_mul_const,(rimTailWeight b hb').2,one_div,inv_mul_eq_div] at h



private theorem rimAffineReciprocal_readings {f : ℝ → ℝ} {a C R r : ℝ} (hR : 0 < R)
    (hr : R < r) (h : ∀ t > R, f t = C + a/t) :
    deriv f r = -a/r^2 ∧ deriv (deriv f) r - deriv f r/r = 3*a/r^3 := by
  have hDiff (t : ℝ) (ht : R < t) : HasDerivAt f (-a / t^2) t := by
    have hd := (hasDerivAt_const t C).add
      ((hasDerivAt_const t a).div (hasDerivAt_id' t) (hR.trans ht).ne')
    simp only [zero_mul, mul_one, zero_sub, zero_add] at hd
    apply hd.congr_of_eventuallyEq
    exact (show ∀ᶠ s in 𝓝 t, R < s from Ioi_mem_nhds ht).mono fun s hs => h s hs
  have hD := (hDiff r hr).deriv
  have hE : deriv f =ᶠ[𝓝 r] fun t => -a/t^2 :=
    (show ∀ᶠ t in 𝓝 r, R < t from Ioi_mem_nhds hr).mono fun t ht => (hDiff t ht).deriv
  have hd := (hasDerivAt_const r (-a)).div ((hasDerivAt_id' r).pow 2)
    (pow_ne_zero 2 (hR.trans hr).ne')
  refine ⟨hD,?_⟩
  rw [hD]
  have hD₂ := (hd.congr_of_eventuallyEq hE).deriv
  rw [hD₂]
  simp only [Pi.pow_apply,Nat.reduceSub,Nat.cast_ofNat,pow_one,mul_one,zero_mul,zero_sub]
  field_simp [(hR.trans hr).ne']
  ring

/-- The exact prefactored source on an exterior where the stationary
conformal factor and the lapse product have harmonic monopoles. -/
theorem rimStrain_exteriorFormula {ψ n : ℝ → ℝ} {a b R r : ℝ}
    (hR : 0 < R) (hr : R < r)
    (hψ : ContDiff ℝ 2 (fun x : Space3 => ψ ‖x‖))
    (hn : ContDiff ℝ 2 (fun x : Space3 => n ‖x‖))
    (hpos : ∀ t ≥ 0, 0 < ψ t)
    (hΨ : ∀ t > R, ψ t = 1 + a/t)
    (hL : ∀ t > R, n t * ψ t = 1 + b/t) :
    let P := ψ r
    let L := n r * ψ r
    (-n r / ψ r^4) * rimTraceFreeSpatialSource (fun x => ψ ‖x‖)
      (fun x => n ‖x‖) (radialPoint r) =
      (-3*b*L/P^6 - 3*a*L^2/P^7 + 6*a*b/r*L/P^7)/r^3 := by
  intro P L
  obtain ⟨hψ₁,hψ₂⟩ := rimAffineReciprocal_readings hR hr hΨ
  obtain ⟨hL₁,hL₂⟩ := rimAffineReciprocal_readings hR hr hL
  rw [rimTraceFreeSpatialSource_radial hψ hn hpos (hR.trans hr)]
  dsimp only
  rw [hψ₂,hL₂,hψ₁,hL₁]
  unfold L P
  field_simp [(hpos r (hR.trans hr).le).ne', (hR.trans hr).ne']
  ring



open private rimPower_firstCorrection from QG.Scalar.Measurements.Survey.Apparatus.PilotRimRadialJet

/-- A parameter-smooth compact representation of the quadratic remainder of
the exterior strain. Its physical radial weight is $r^{-3}$, so the strain
divided by $r$ has an absolutely integrable $r^{-4}$ remainder. -/
theorem rimStrain_exteriorExpansion {R c : ℝ} (hR : 0 < R)
    (M A₂ B₂ : Param → ℝ)
    (hM : ContDiffAt ℝ 1 M (0,c))
    (hA₂ : ContDiffAt ℝ 1 A₂ (0,c))
    (hB₂ : ContDiffAt ℝ 1 B₂ (0,c)) :
    ∃ E : Param → Reciprocal R, ContDiffAt ℝ 1 E (0,c) ∧
      ∀ᶠ p in 𝓝 ((0,c) : Param), ∀ r > R,
        let a := p.1 * M p + p.1^2 * A₂ p
        let b := -7 * p.1 * M p + p.1^2 * B₂ p
        let P := 1 + a/r
        let L := 1 + b/r
        (-3*b*L/P^6 - 3*a*L^2/P^7 + 6*a*b/r*L/P^7)/r^3 =
          (18*p.1*M p + p.1^2 * E p (rimTailCoordinate hR r))/r^3 := by
  let q : Reciprocal R := ⟨Subtype.val,continuous_subtype_val⟩
  let a₁ (p : Param) := M p + p.1 * A₂ p
  let b₁ (p : Param) := -7 * M p + p.1 * B₂ p
  let P (p : Param) : Reciprocal R := 1 + (p.1*a₁ p) • q
  let l (p : Param) : Reciprocal R := b₁ p • q
  let L (p : Param) : Reciprocal R := 1 + p.1 • l p
  let V (p : Param) : Reciprocal R := Ring.inverse (P p)
  let v (p : Param) : Reciprocal R := -(a₁ p • (q * V p))
  let powRem (j : ℕ) (p : Param) : Reciprocal R := v p * ∑ i ∈ Finset.range j, V p^i
  let E (p : Param) : Reciprocal R :=
    (-3 : ℝ) • (B₂ p • 1 + b₁ p • (l p * V p^6 + powRem 6 p)) +
    (-3 : ℝ) • (A₂ p • 1 + a₁ p • (l p * (L p+1) * V p^7 + powRem 7 p)) +
    (6*a₁ p*b₁ p) • (q * L p * V p^7)
  have ha : ContDiffAt ℝ 1 a₁ (0,c) := by unfold a₁; fun_prop
  have hb : ContDiffAt ℝ 1 b₁ (0,c) := by unfold b₁; fun_prop
  have hP : ContDiffAt ℝ 1 P (0,c) := by unfold P; fun_prop
  have hP₀ : P (0,c) = 1 := by simp [P]
  have hl : ContDiffAt ℝ 1 l (0,c) := by unfold l; fun_prop
  have hL : ContDiffAt ℝ 1 L (0,c) := by unfold L; fun_prop
  have hV : ContDiffAt ℝ 1 V (0,c) := by
    have hI := contDiffAt_ringInverse ℝ (n := 1) (1 : (Reciprocal R)ˣ)
    apply (show ContDiffAt ℝ 1 Ring.inverse (P (0,c)) from hP₀.symm ▸ hI).comp _ hP
  have hv : ContDiffAt ℝ 1 v (0,c) := by unfold v; fun_prop
  have hpow (j : ℕ) : ContDiffAt ℝ 1 (powRem j) (0,c) :=
    hv.mul (ContDiffAt.sum fun i _ => hV.pow i)
  refine ⟨E,by unfold E; fun_prop,?_⟩
  have hUnit : ∀ᶠ p in 𝓝 ((0,c) : Param), IsUnit (P p) :=
    hP.continuousAt.eventually (Units.isOpen.mem_nhds (hP₀.symm ▸ isUnit_one))
  filter_upwards [hUnit] with p hp r hr
  let z := rimTailCoordinate hR r
  have hz : q z = r⁻¹ := rimTailCoordinate_eq hR hr.le
  have hVP : V p * P p = 1 := (Ring.isUnit_iff_inverse_mul_cancel (P p)).1 hp
  have hV' : V p = 1 + p.1 • v p := by
    rw [show P p = 1 + p.1 • (a₁ p • q) from by simp [P,smul_smul],
      mul_add,mul_one,mul_smul_comm,mul_smul_comm] at hVP
    exact (eq_sub_of_add_eq hVP).trans (by simp [v,sub_eq_add_neg,smul_neg,mul_comm])
  have hVpow (j : ℕ) : V p^j = 1 + p.1 • powRem j p := by
    -- The geometric sum specification is independent of the compact domain.
    rw [show powRem j p = v p * ∑ i ∈ Finset.range j, V p^i from rfl]
    have h := mul_geom_sum (V p) j
    rw [show V p - 1 = p.1 • v p by rw [hV',add_sub_cancel_left],smul_mul_assoc] at h
    rw [h,add_sub_cancel]
  have hVval (j : ℕ) : V p z ^ j = 1 + p.1 * powRem j p z := by
    simpa only [ContinuousMap.pow_apply,ContinuousMap.add_apply,ContinuousMap.one_apply,
      ContinuousMap.smul_apply,smul_eq_mul] using congrArg (fun f : Reciprocal R => f z) (hVpow j)
  have hPval : P p z = 1 + p.1*a₁ p/r := by
    simp [P,hz,div_eq_mul_inv]
  have hLval : L p z = 1 + p.1*b₁ p/r := by
    simp [L,l,hz,div_eq_mul_inv,mul_assoc]
  have hL' : L p z = 1 + p.1*l p z := rfl
  have hV_inv : V p z = (P p z)⁻¹ := by
    have he := congrArg (fun f : Reciprocal R => f z) hVP
    change V p z * P p z = 1 at he
    exact eq_inv_of_mul_eq_one_left he
  dsimp only
  rw [show p.1*M p+p.1^2*A₂ p = p.1*a₁ p by unfold a₁; ring,
    show -7*p.1*M p+p.1^2*B₂ p = p.1*b₁ p by unfold b₁; ring,
    ← hPval,← hLval]
  congr 1
  simp only [div_eq_mul_inv,← inv_pow,← hV_inv]
  change _ = 18*p.1*M p+p.1^2*E p z
  simp only [E,ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply,
    ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul]
  rw [← hz]
  have hv6 := hVval 6
  have hv7 := hVval 7
  rw [hL'] at *
  unfold a₁ b₁ at *
  linear_combination
    (-3 * p.1 * (-7 * M p + p.1 * B₂ p)) * hv6 +
    (-3 * p.1 * (M p + p.1 * A₂ p)) * hv7



open private rimNewtonIntegral_support rimNewtonIntegral_at_pos from
  QG.Scalar.Measurements.Survey.Apparatus.PilotRimNewtonOperator
open QG.Canonical.BH.FractionSymbol

private theorem rimExteriorShell {R r : ℝ} (hR : 0 < R) (hr : R ≤ r)
    (f : ℝ → ℝ) (hf : ∀ t > R, f t = 0) :
    (∫ t in Ioi (0 : ℝ), rimShellKernel r t * f t) =
      R/r * ∫ t in Ioi (0 : ℝ), rimShellKernel R t * f t := by
  rw [← rimNewtonIntegral_support f hf,← rimNewtonIntegral_support f hf,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  simp only [rimShellKernel,abs_of_nonneg ht.1,abs_of_pos hR,abs_of_pos (hR.trans_le hr),
    max_eq_left ht.2,max_eq_left (ht.2.trans hr)]
  field_simp [(hR.trans_le hr).ne',hR.ne']

private theorem rimExteriorNewton {χ : Test} {R r : ℝ} (hR : 0 < R)
    (hSupp : ∀ t > R, completionProfile χ t = 0) (c : ℝ) (hr : R ≤ r) :
    radialNewton χ c r = R * radialNewton χ c R / r := by
  have hRead (y : ℝ) (hy : 0 < y) :
      radialNewton χ c y = ∫ t in Ioi (0 : ℝ), rimShellKernel y t * radialSource χ c t := by
    rw [radialNewton,ite_eq_right hy.ne',rimNewtonIntegral_at_pos hy]
  rw [hRead r (hR.trans_le hr),rimExteriorShell hR hr _ (fun t ht => by simp [radialSource,hSupp t ht]),
    ← hRead R hR]
  ring

/-- The actual stationary shell equations make the coefficients of the two
exterior monopoles jointly C¹ after subtraction of the first Newton term. -/
theorem rimStationary_seed_exteriorMass {κ : Constants} {χ : Test} (hχ : Completion χ)
    {R c : ℝ} (hR : 0 < R) (hSupp : ∀ s > R, completionProfile χ s = 0)
    (z : Param → Label) (aux : Param → Aux) (ψ : Param → ℝ → ℝ)
    (hActual : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      Seed κ χ p (z p) ∧ Energy.Stationary κ (energyData κ (z p)) 0 (aux p) ∧
      (∀ x : Space3, (aux p).1.1 x = ψ p ‖x‖ ^ 4 - 1) ∧
      (∀ x : Space3, 0 ≤ ψ p ‖x‖) ∧ spatialMomentum κ (energyData κ (z p)) (aux p) = 0) :
    let M (p : Param) := R * radialNewton χ p.2 R
    ContDiffAt ℝ 1 M (0,c) ∧
    ∃ A₂ B₂ : Param → ℝ, ContDiffAt ℝ 1 A₂ (0,c) ∧ ContDiffAt ℝ 1 B₂ (0,c) ∧
      ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param), ∀ r ≥ R,
        radialNewton χ p.2 r = M p/r ∧
        ψ p r = 1 + (p.1*M p + p.1^2*A₂ p)/r ∧
        rimStationaryLapseAt (aux p) r * ψ p r = 1 + (-7*p.1*M p + p.1^2*B₂ p)/r := by
  intro M
  let r₀ : Icc (0 : ℝ) R := ⟨R,hR.le,le_rfl⟩
  let ev : C(Icc (0 : ℝ) R,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ r₀
  let N := rimNewtonOperator hR.le
  have hFs : ContDiff ℝ ∞ (rimNewtonSource χ R) := rimNewtonSource_contDiff χ R
  have hF : ContDiffAt ℝ 1 (fun p : Param => rimNewtonSource χ R p.2) (0,c) :=
    (hFs.contDiffAt.of_le (by simp)).comp _ contDiffAt_snd
  have hM : M = fun p : Param => R * ev (N (rimNewtonSource χ R p.2)) := by
    ext p
    change R * radialNewton χ p.2 R = R * N (rimNewtonSource χ R p.2) r₀
    rw [rimNewtonOperator_first hR.le hSupp]
  have hMs : ContDiffAt ℝ 1 M (0,c) := by
    rw [hM]
    exact contDiffAt_const.mul (ev.contDiff.contDiffAt.comp _ (N.contDiff.contDiffAt.comp _ hF))
  refine ⟨hMs,?_⟩
  obtain ⟨E,F,hE,hF',hExp⟩ :=
    rimPhysicalExpansion_of_stationarySeed hχ r₀.2 hSupp z aux ψ hActual
  let D (p : Param) := secondRadialNewton χ p.2 R
  have hD : ContDiffAt ℝ 1 D (0,c) := by
    have hRead : D = fun p : Param =>
        ev (N (rimNewtonSource χ R p.2 * N (rimNewtonSource χ R p.2))) := by
      ext p
      exact (rimNewtonOperator_second hR.le hSupp p.2 r₀).symm
    rw [hRead]
    exact ev.contDiff.contDiffAt.comp _ (N.contDiff.contDiffAt.comp _
      (hF.mul (N.contDiff.contDiffAt.comp _ hF)))
  let A₂ (p : Param) := R * (-7*D p + p.1*E p)
  let B₂ (p : Param) := R * (105*D p + p.1*(-7*E p-8*F p))
  refine ⟨A₂,B₂,by unfold A₂; fun_prop,by unfold B₂; fun_prop,?_⟩
  filter_upwards [hActual,hExp,self_mem_nhdsWithin] with p hactual hExp hpos r hr
  obtain ⟨hs,hstat,hconf,hnonneg,hmom⟩ := hactual
  have hp : 0 ≤ p.1 := (show 0 < p.1 from hpos).le
  obtain ⟨_,_,_,_,hShell⟩ := rimStationary_seed_shells hχ hs hp hstat hconf hnonneg hmom
  let L (t : ℝ) := rimStationaryLapseAt (aux p) t * ψ p t
  have hAt (t : ℝ) (ht : 0 ≤ t) := hShell t ht
  have hG : (∫ t in Ioi (0 : ℝ), rimShellKernel r t *
      (p.1 * radialSource χ p.2 t / ψ p t^7)) =
      R/r * ∫ t in Ioi (0 : ℝ), rimShellKernel R t *
        (p.1 * radialSource χ p.2 t / ψ p t^7) :=
    rimExteriorShell hR hr _ (fun t ht => by simp [radialSource,hSupp t ht])
  have hJ : (∫ t in Ioi (0 : ℝ), rimShellKernel r t *
      (7*p.1 * radialSource χ p.2 t * L t / ψ p t^8)) =
      R/r * ∫ t in Ioi (0 : ℝ), rimShellKernel R t *
        (7*p.1 * radialSource χ p.2 t * L t / ψ p t^8) :=
    rimExteriorShell hR hr _ (fun t ht => by simp [radialSource,hSupp t ht])
  have hΨr := (hAt r (hR.le.trans hr)).1
  have hLr : L r = _ := (hAt r (hR.le.trans hr)).2
  have hΨR := (hAt R hR.le).1
  have hLR : L R = _ := (hAt R hR.le).2
  have hΨR' : (∫ t in Ioi (0 : ℝ), rimShellKernel R t *
      (p.1 * radialSource χ p.2 t / ψ p t^7)) = ψ p R - 1 := by
    linarith only [hΨR]
  rw [hG,hΨR'] at hΨr
  have hLR' : (∫ t in Ioi (0 : ℝ), rimShellKernel R t *
      (7*p.1 * radialSource χ p.2 t * L t / ψ p t^8)) = 1 - L R := by
    change L R = 1 - _ at hLR
    linarith only [hLR]
  rw [hJ,hLR'] at hLr
  have h1 := congrArg Prod.fst hExp
  have h2 := congrArg Prod.snd hExp
  change ψ p R = 1+p.1*radialNewton χ p.2 R-7*p.1^2*D p+p.1^3*E p at h1
  change (1-rimStationaryLapseAt (aux p) R)*ψ p R/8 =
    p.1*radialNewton χ p.2 R-14*p.1^2*D p+p.1^3*(E p+F p) at h2
  have h2' : (ψ p R - L R)/8 =
      p.1*radialNewton χ p.2 R-14*p.1^2*D p+p.1^3*(E p+F p) := by
    rw [← h2]
    unfold L
    ring
  refine ⟨rimExteriorNewton hR hSupp p.2 hr,?_,?_⟩
  · rw [hΨr,h1]
    dsimp only [M,A₂]
    ring
  · change L r = _
    rw [hLr]
    dsimp only [M,B₂]
    linear_combination (R/r)*h1 - (8*R/r)*h2'



/-- A compact sup-norm remainder and a reciprocal-radius sup-norm remainder
integrate to a joint C¹ coefficient at the marked radius. The limits are
those of the original normalized shifts on the positive slice. -/
theorem rimStrainInverse_expansion {b R c : ℝ} (hb : 0 < b) (hbr : b ≤ R)
    (U Ar : Param → ℝ → ℝ) (E : Param → C(Icc b R, ℝ)) (F : Param → Reciprocal R)
    (hE : ContDiffAt ℝ 1 E (0,c)) (hF : ContDiffAt ℝ 1 F (0,c))
    (hData : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      let W (r : ℝ) := U p r - 6*p.1*Ar p r
      (∀ r ≥ b, DifferentiableAt ℝ (W : ℝ → ℝ) r) ∧
      Tendsto (fun r => W r/r) atTop (𝓝 0) ∧
      (∀ r : Icc b R, deriv W r - W r/r = p.1^2 * E p r) ∧
      (∀ r > R, deriv W r - W r/r =
        p.1^2 * F p (rimTailCoordinate (hb.trans_le hbr) r)/r^3)) :
    ∃ J : Param → ℝ, ContDiffAt ℝ 1 J (0,c) ∧
      ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
        U p b = 6*p.1*Ar p b+p.1^2*J p := by
  let hR := hb.trans_le hbr
  let g := projIcc b R hbr
  have hg (v : C(Icc b R, ℝ)) : Measurable (v ∘ g) :=
    v.continuous.measurable.comp continuous_projIcc.measurable
  have hWgt : IntegrableOn (fun r : ℝ => 1/r) (Ioc b R) := by
    apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_const.div continuous_id.continuousOn
      (fun r hr => (hb.trans_le hr.1).ne')
  let B := rimWeightedReadout g hg hWgt
  let T := rimWeightedReadout (rimTailCoordinate hR) (rimTailMeasurable hR) (rimTailWeight R hR).1
  let J (p : Param) := -b * (B (E p) + T (F p))
  have hJ : ContDiffAt ℝ 1 J (0,c) :=
    contDiffAt_const.mul ((B.contDiff.contDiffAt.comp _ hE).add (T.contDiff.contDiffAt.comp _ hF))
  refine ⟨J,hJ,?_⟩
  filter_upwards [hData] with p hp
  let W (r : ℝ) := U p r - 6*p.1*Ar p r
  obtain ⟨hd,hEnd,hE',hF'⟩ := hp
  let S (r : ℝ) := deriv W r - W r/r
  let I (r : ℝ) := S r/r
  let I₁ (r : ℝ) := (1/r) * E p (g r)
  let I₂ (r : ℝ) := (1/r^4) * F p (rimTailCoordinate hR r)
  have hc (r : ℝ) (hr : r ∈ Ioc b R) : I r = p.1^2*I₁ r := by
    have hmem : r ∈ Icc b R := Ioc_subset_Icc_self hr
    let r₀ : Icc b R := ⟨r,hmem⟩
    have he := hE' r₀
    change deriv W r - W r/r = p.1^2*E p r₀ at he
    unfold I S I₁ g
    rw [he,projIcc_of_mem hbr hmem]
    ring
  have ht (r : ℝ) (hr : r ∈ Ioi R) : I r = p.1^2*I₂ r := by
    unfold I S I₂
    rw [hF' r hr]
    field_simp [(hR.trans hr).ne']
  have hBi : IntegrableOn I₁ (Ioc b R) := rimWeighted_integrable hg hWgt _
  have hTi : IntegrableOn I₂ (Ioi R) :=
    rimWeighted_integrable (rimTailMeasurable hR) (rimTailWeight R hR).1 _
  have hC : IntegrableOn I (Ioc b R) :=
    IntegrableOn.congr_fun (hBi.const_mul (p.1^2)) (fun r hr => (hc r hr).symm) measurableSet_Ioc
  have hT : IntegrableOn I (Ioi R) :=
    IntegrableOn.congr_fun (hTi.const_mul (p.1^2)) (fun r hr => (ht r hr).symm) measurableSet_Ioi
  have hUnion : Ioc b R ∪ Ioi R = Ioi b := Ioc_union_Ioi_eq_Ioi hbr
  have hI : IntegrableOn I (Ioi b) := hUnion ▸ hC.union hT
  have h := rimStrainInverse (U := W) (S := S) hb hd (fun _ _ => rfl) hI hEnd
  change W b = -b * ∫ r in Ioi b, I r at h
  rw [← hUnion,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hC hT,
    setIntegral_congr_fun measurableSet_Ioc hc,setIntegral_congr_fun measurableSet_Ioi ht,
    integral_const_mul,integral_const_mul] at h
  change U p b - 6*p.1*Ar p b = -b * (p.1^2*B (E p) + p.1^2*T (F p)) at h
  unfold J
  linear_combination h



open private rimShell_smoothModel from QG.Scalar.Measurements.Survey.Apparatus.PilotRimRadialJet
open private rimCollarRestrict rimCompletion_support_above from QG.Scalar.Measurements.Survey.Apparatus.PilotRimTraceFreeSource
open private rimSeed_energy_scalar from QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedBranch

local notation "Profile" R => C(Icc (0 : ℝ) R, ℝ)

/-- The compact physical lapse/conformal prefactor differs from one by
strength times a jointly C¹ sup-norm coefficient. -/
theorem rimStationary_seed_strainPrefactor {κ : Constants} {χ : Test} (hχ : Completion χ)
    {R b c : ℝ} (hb : 0 < b) (hbr : b ≤ R)
    (hSupp : ∀ s > R, completionProfile χ s = 0)
    (z : Param → Label) (aux : Param → Aux) (ψ : Param → ℝ → ℝ)
    (hActual : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      Seed κ χ p (z p) ∧ Energy.Stationary κ (energyData κ (z p)) 0 (aux p) ∧
      (∀ x : Space3, (aux p).1.1 x = ψ p ‖x‖ ^ 4 - 1) ∧
      (∀ x : Space3, 0 ≤ ψ p ‖x‖) ∧ spatialMomentum κ (energyData κ (z p)) (aux p) = 0) :
    ∃ B : Param → C(Icc b R, ℝ), ContDiffAt ℝ 1 B (0,c) ∧
      ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param), ∀ r : Icc b R,
        rimStationaryLapseAt (aux p) r / (ψ p r)^4 = 1+p.1*B p r := by
  classical
  have hR := hb.le.trans hbr
  let N := rimNewtonOperator hR
  let F := rimNewtonSource χ R
  let Good (p : Param) := 0 ≤ p.1 ∧ Seed κ χ p (z p) ∧
    Energy.Stationary κ (energyData κ (z p)) 0 (aux p) ∧
    (∀ x : Space3, (aux p).1.1 x = ψ p ‖x‖ ^ 4 - 1) ∧
    (∀ x : Space3, 0 ≤ ψ p ‖x‖) ∧ spatialMomentum κ (energyData κ (z p)) (aux p) = 0
  have hProfiles (p : Param) : ∃ u Ψ L : Profile R, Good p →
      (∀ r, Ψ r = ψ p r) ∧ (∀ r, L r = rimStationaryLapseAt (aux p) r * ψ p r) ∧
      ‖u‖ ≤ 1 ∧ u * Ψ = 1 ∧ Ψ = 1 + p.1 • N (F p.2 * u^7) ∧
      L = 1 - (7*p.1) • N (F p.2 * u^8 * L) := by
    by_cases h : Good p
    · obtain ⟨hp,hz,hStat,hConformal,hNonnegative,hMomentum⟩ := h
      obtain ⟨u,Ψ,L,hPayload⟩ :=
        rimStationary_seed_compactBoth hχ hz hp hStat hConformal hNonnegative hMomentum hR hSupp
      exact ⟨u,Ψ,L,fun _ => hPayload⟩
    · exact ⟨1,1,1,fun h' => (h h').elim⟩
  choose u Ψ L hProfiles using hProfiles
  have hGood : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param), Good p := by
    filter_upwards [hActual,self_mem_nhdsWithin] with p h hPos
    exact ⟨le_of_lt hPos,h⟩
  have hBoth := hGood.mono fun p hp => hProfiles p hp
  have hF := (rimNewtonSource_contDiff χ R).contDiffAt (x := c)
  have hLim := rimCompact_inverse_tendsto N hF.continuousAt
    (hBoth.mono fun _ h => ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩)
  obtain ⟨U,P,V,hU,_,hV,hModel,hEq⟩ := rimShell_smoothModel N F hF u Ψ L hLim
    (hBoth.mono fun _ h => h.2.2.2)
  let a (p : Param) := -(U p * N (F p.2 * U p^7))
  let l (p : Param) := (-7 : ℝ) • N (F p.2 * U p^8 * V p)
  let D (p : Param) := a p * ∑ i ∈ Finset.range 5, U p^i
  let I := rimCollarRestrict hb.le (le_rfl : R ≤ R)
  let B (p : Param) := I (l p * U p^5 + D p)
  have hF₁ : ContDiffAt ℝ 1 F c := hF.of_le (by simp)
  have hFs : ContDiffAt ℝ 1 (fun p : Param => F p.2) (0,c) :=
    hF₁.comp (0,c) contDiffAt_snd
  have ha : ContDiffAt ℝ 1 a (0,c) := by unfold a; fun_prop
  have hl : ContDiffAt ℝ 1 l (0,c) := by unfold l; fun_prop
  have hD : ContDiffAt ℝ 1 D (0,c) := ha.mul (ContDiffAt.sum fun i _ => hU.pow i)
  refine ⟨B,by unfold B; fun_prop,?_⟩
  filter_upwards [hBoth,hEq,hModel.filter_mono nhdsWithin_le_nhds] with p hActual hp hm r
  obtain ⟨hu,hΨ,hL⟩ := hp
  obtain ⟨hPU,hmP,hmV⟩ := hm
  have hv : U p = 1 + p.1 • a p := by
    rw [hmP,mul_add,mul_one,mul_smul_comm] at hPU
    exact (eq_sub_of_add_eq hPU).trans (by simp [a,sub_eq_add_neg])
  have hV' : V p = 1 + p.1 • l p := by
    rw [hmV]
    simp [l,smul_smul,sub_eq_add_neg,mul_comm]
  have hU' : U p^5 = 1 + p.1 • D p := rimPower_firstCorrection hv _
  let t : Icc (0 : ℝ) R := ⟨r,hb.le.trans r.2.1,r.2.2⟩
  have hReadP : P p t = ψ p r := by rw [← hΨ]; exact hActual.1 t
  have hReadV : V p t = rimStationaryLapseAt (aux p) r * ψ p r := by
    rw [← hL]
    exact hActual.2.1 t
  have he := congrArg (fun f : Profile R => f t) hPU
  change U p t * P p t = 1 at he
  rw [hReadP] at he
  have hUInv : U p t = (ψ p r)⁻¹ := eq_inv_of_mul_eq_one_left he
  have hVal : V p * U p^5 = 1 + p.1 • (l p * U p^5 + D p) := by
    calc
      _ = U p^5 + p.1 • (l p * U p^5) := by rw [hV',add_mul,one_mul,smul_mul_assoc]
      _ = _ := by rw [smul_add]; nth_rw 1 [hU']; abel
  have h := congrArg (fun f : Profile R => f t) hVal
  simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
    ContinuousMap.one_apply, ContinuousMap.smul_apply, smul_eq_mul] at h
  rw [hReadV,hUInv] at h
  change _ = 1+p.1*((l p) t*(U p t)^5+D p t)
  rw [hUInv,← h]
  have hp0 : ψ p r ≠ 0 := fun hz => by simp [hz] at he
  field_simp [hp0]



open private rimAffineShell_readings from QG.Scalar.Measurements.Survey.Apparatus.PilotRimTraceFreeSource

private theorem rimNewtonRadial_differentiable {χ : Test} (hχ : Completion χ)
    (c : ℝ) {r : ℝ} (hr : 0 < r) : DifferentiableAt ℝ (deriv (radialNewton χ c)) r := by
  have hEq : deriv (radialNewton χ c) =ᶠ[𝓝 r] fun t =>
      (t^2 * deriv (radialNewton χ c) t)/t^2 := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    field_simp [(show 0 < t from ht).ne']
  exact (((radialNewton_poisson hχ c hr).div ((hasDerivAt_id' r).pow 2)
    (pow_ne_zero _ hr.ne')).congr_of_eventuallyEq hEq).differentiableAt

/-- End-normalized solution of the exact scalar strain equation on the
stationary seed. The remainder is joint C¹ in strength and shape on
each fixed positive marked radius. -/
theorem rimStationary_seed_shiftRateExpansion {κ : Constants} {χ : Test}
    (hχ : Completion χ) {b c : ℝ} (hb : 0 < b)
    (z : Param → Label) (aux : Param → Aux) (ψ U : Param → ℝ → ℝ)
    (hActual : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      Seed κ χ p (z p) ∧ Energy.Stationary κ (energyData κ (z p)) 0 (aux p) ∧
      (∀ x : Space3, (aux p).1.1 x = ψ p ‖x‖ ^ 4 - 1) ∧
      (∀ x : Space3, 0 ≤ ψ p ‖x‖) ∧ spatialMomentum κ (energyData κ (z p)) (aux p) = 0)
    (hStrain : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      Tendsto (fun r => U p r/r) atTop (𝓝 0) ∧
      ∀ r ≥ b, DifferentiableAt ℝ (U p) r ∧
        deriv (U p) r - U p r / r =
          (-rimStationaryLapseAt (aux p) r/(ψ p r)^4) *
          rimTraceFreeSpatialSource (fun x => ψ p ‖x‖)
            (fun x => rimStationaryLapseAt (aux p) ‖x‖) (radialPoint r)) :
    ∃ J : Param → ℝ, ContDiffAt ℝ 1 J (0,c) ∧
      ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
        U p b = 6*p.1*deriv (radialNewton χ p.2) b+p.1^2*J p := by
  obtain ⟨R,hbr,hSupp⟩ := rimCompletion_support_above hχ b
  have hR := hb.trans hbr
  let M (p : Param) := R*radialNewton χ p.2 R
  let Ar (p : Param) := deriv (radialNewton χ p.2)
  obtain ⟨hM,A₂,B₂,hA₂,hB₂,hExt⟩ :=
    rimStationary_seed_exteriorMass hχ hR hSupp z aux ψ hActual
  obtain ⟨F,hF,hTail⟩ := rimStrain_exteriorExpansion hR M A₂ B₂ hM hA₂ hB₂
  obtain ⟨B,hB,hPref⟩ := rimStationary_seed_strainPrefactor hχ hb hbr.le hSupp z aux ψ hActual
  have hd := lt_add_one R
  have hRR := (hR.trans hd).le
  have hSupp' (s : ℝ) (hs : R+1 < s) := hSupp s (hd.trans hs)
  obtain ⟨C,hC,hS⟩ := rimStationary_seed_traceFreeExpansion hχ hb hbr.le hd hSupp'
    z aux ψ hActual
  let K := rimNewtonHessianDiffOperator hRR hb hd.le
  let N (p : Param) := K (rimNewtonSource χ (R+1) p.2)
  have hN₀ : ContDiff ℝ ∞ (rimNewtonSource χ (R+1)) := rimNewtonSource_contDiff χ (R+1)
  have hN₁ : ContDiffAt ℝ 1 (rimNewtonSource χ (R+1)) c := hN₀.contDiffAt.of_le (by simp)
  have hN₂ : ContDiffAt ℝ 1 (fun p : Param => rimNewtonSource χ (R+1) p.2) (0,c) :=
    hN₁.comp (0,c) contDiffAt_snd
  have hN : ContDiffAt ℝ 1 N (0,c) := K.contDiff.contDiffAt.comp (0,c) hN₂
  have hNread (p : Param) (r : Icc b R) :
      deriv (Ar p) r - Ar p r/r = N p r := by
    have hAff (y : Icc (0 : ℝ) (R+1)) : radialNewton χ p.2 y =
        0 + 1 * rimNewtonOperator hRR (rimNewtonSource χ (R+1) p.2) y := by
      rw [zero_add,one_mul,rimNewtonOperator_first hRR hSupp']
    simpa only [one_mul] using (rimAffineShell_readings hRR hb hd hAff r).2
  let E (p : Param) := (6 : ℝ) • (B p * N p) - (1+p.1 • B p)*C p
  have hE : ContDiffAt ℝ 1 E (0,c) := by unfold E; fun_prop
  apply rimStrainInverse_expansion hb hbr.le U Ar E F hE hF
  filter_upwards [hActual,hExt,hTail.filter_mono nhdsWithin_le_nhds,hPref,hS,hStrain,
    self_mem_nhdsWithin] with p hActual hExt hTail hPref hS hStrain hp
  let W (r : ℝ) := U p r - 6*p.1*Ar p r
  have hAr (r : ℝ) (hr : 0 < r) : DifferentiableAt ℝ (Ar p) r :=
    rimNewtonRadial_differentiable hχ p.2 hr
  have hMassA (t : ℝ) (ht : R < t) : radialNewton χ p.2 t = 0 + M p/t := by
    simpa only [zero_add] using (hExt t ht.le).1
  have hExterior (r : ℝ) (hr : R < r) := rimAffineReciprocal_readings hR hr hMassA
  have hArEnd : Tendsto (fun r => Ar p r / r) atTop (𝓝 0) := by
    have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hE := ((hi.pow 3).const_mul (-M p))
    have hE' : Tendsto (fun r : ℝ => -M p*r⁻¹^3) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : 3 ≠ 0),mul_zero] using hE
    apply hE'.congr'
    filter_upwards [eventually_gt_atTop R] with r hr
    change -M p*r⁻¹^3 = deriv (radialNewton χ p.2) r / r
    rw [(hExterior r hr).1]
    ring
  have hEnd : Tendsto (fun r => W r / r) atTop (𝓝 0) := by
    have h := hStrain.1.sub (hArEnd.const_mul (6*p.1))
    simpa only [mul_zero,sub_zero,W,sub_div,mul_div_assoc] using h
  have hDiff (r : ℝ) (hr : b ≤ r) : DifferentiableAt ℝ W r :=
    (hStrain.2 r hr).1.sub ((hAr r (hb.trans_le hr)).const_mul _)
  have hResidual (r : ℝ) (hr : b ≤ r) :
      deriv W r - W r/r = (deriv (U p) r - U p r/r) -
        (6*p.1)*(deriv (Ar p) r - Ar p r/r) := by
    unfold W
    rw [deriv_fun_sub (hStrain.2 r hr).1 ((hAr r (hb.trans_le hr)).const_mul _),
      deriv_const_mul _ (hAr r (hb.trans_le hr))]
    ring
  refine ⟨hDiff,hEnd,?_,?_⟩
  · intro r
    have h := hS r
    change _ = (-6*p.1)*(deriv (Ar p) r - Ar p r/r)+p.1^2*C p r at h
    rw [hNread p r] at h
    change deriv W r - W r/r = _
    rw [hResidual r r.2.1,(hStrain.2 r r.2.1).2,h,hNread p r]
    rw [show -rimStationaryLapseAt (aux p) r/(ψ p r)^4 =
      -(1+p.1*B p r) from (neg_div _ _).trans (congrArg Neg.neg (hPref r))]
    simp only [E,ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.add_apply,
      ContinuousMap.one_apply,ContinuousMap.mul_apply,smul_eq_mul]
    ring
  · intro r hr
    obtain ⟨hs,hstat,hconf,hnonneg,hmom⟩ := hActual
    have hp' : 0 ≤ p.1 := (show 0 < p.1 from hp).le
    obtain ⟨hLapse,_,_,_,_⟩ :=
      rimStationary_seed_shells hχ hs hp' hstat hconf hnonneg hmom
    obtain ⟨_,hPos,hSmooth,_⟩ :=
      conformal_stationary_geometry hstat (rimSeed_energy_scalar hs) hconf hnonneg
    let n := rimStationaryLapseAt (aux p)
    have hn : ContDiff ℝ 2 (fun x : Space3 => n ‖x‖) := by
      rw [show (fun x : Space3 => n ‖x‖) = fun x => 1 + (aux p).2.1 x from
        funext fun x => (hLapse x).symm]
      exact contDiff_const.add ((hstat.regular _ (auxiliarySlot_mem (aux p) (true,none))).1 2)
    have hψpos (t : ℝ) (ht : 0 ≤ t) : 0 < ψ p t := by
      have h := hPos (radialPoint t)
      rwa [norm_radialPoint_of_nonneg ht] at h
    have hMassΨ (t : ℝ) (ht : R < t) := (hExt t ht.le).2.1
    have hMassL (t : ℝ) (ht : R < t) : n t * ψ p t = 1 + (-7*p.1*M p+p.1^2*B₂ p)/t := (hExt t ht.le).2.2
    have hSub := rimStrain_exteriorFormula hR hr (hSmooth 2) hn hψpos hMassΨ hMassL
    have hTail' := hTail r hr
    dsimp only at hSub hTail'
    conv_rhs at hSub => rw [hMassL r hr,hMassΨ r hr]
    have hN := (hExterior r hr).2
    change deriv W r - W r/r = _
    rw [hResidual r (hbr.trans hr).le,(hStrain.2 r (hbr.trans hr).le).2]
    change (-n r/(ψ p r)^4)*_ - (6*p.1)*(deriv (Ar p) r-Ar p r/r) = _
    rw [hSub,hTail',hN]
    ring



open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart

/-- The singleton segment has the decaying derivative when the canonical
background carries the tracked Einstein flow and its original stationary
graph. Registration below the flow's size cap supplies the three
background hypotheses. -/
theorem rimRegistered_seedSegment_shiftRate_end {κ : Constants} {x : Realized κ}
    {e : QG.Canonical.Background x} {b : ℝ} {z : Label}
    (D : QG.Canonical.Null.Diamond e b z) (G : EinsteinFlow κ)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift) (hSmall : e.small ≤ G.size) :
    let U (r : ℝ) := deriv (fun t =>
      (e.lift (QG.Canonical.segment e [(z,0)] 0 t)).2.2 0 (radialPoint r)) 0
    Tendsto U atTop (𝓝 0) ∧ Tendsto (fun r => U r / r) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) ∈ D.slab :=
    D.regular.2.1 ⟨D.regular.2.2.1.le,D.regular.2.2.2.1.le⟩
  obtain ⟨δ,hδ,hy,hsize,_⟩ := diamond_regular_date h0
  have hδ' : δ ∈ Ioc 0 G.size := ⟨hδ.1,hδ.2.trans hSmall⟩
  have hT : 0 < G.time/δ := div_pos G.sizes.2.1 hδ.1
  have h := rimSolvedShiftRate_end G.gradient hT G.subset (G.dynamics hy hsize hδ').1
  simp only [QG.Canonical.segment,hFlow,hLift]
  exact h

/-- Specialization of the stationary expansion to the original seed
diamond. The bridge supplies the exact scalar strain with the physical
stationary factors and the normalized rate at the end. -/
theorem rimDiamond_seed_shiftRateExpansion {κ : Constants} {x : Realized κ}
    {e : QG.Canonical.Background x} {χ : Test} (hχ : Completion χ) {b c : ℝ}
    (hb : 0 < b) (z : Param → Label) (D : ∀ p, QG.Canonical.Null.Diamond e b (z p))
    (hSeed : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param), Seed κ χ p (z p))
    (U : Param → ℝ → ℝ)
    (hStrain : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      let aux := e.lift (energyData κ (z p))
      let ψ := rimSeedConformalAt aux
      Tendsto (fun r => U p r/r) atTop (𝓝 0) ∧
      ∀ r ≥ b, DifferentiableAt ℝ (U p) r ∧
        deriv (U p) r - U p r / r =
          (-rimStationaryLapseAt aux r/(ψ r)^4) *
          rimTraceFreeSpatialSource (fun x => ψ ‖x‖)
            (fun x => rimStationaryLapseAt aux ‖x‖) (radialPoint r)) :
    ∃ J : Param → ℝ, ContDiffAt ℝ 1 J (0,c) ∧
      ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
        U p b = 6*p.1*deriv (radialNewton χ p.2) b+p.1^2*J p := by
  apply rimStationary_seed_shiftRateExpansion (κ := κ) hχ hb z
    (fun p => e.lift (energyData κ (z p))) (fun p => rimSeedConformalAt
      (e.lift (energyData κ (z p)))) U ?_ hStrain
  filter_upwards [hSeed] with p hp
  obtain ⟨hy,hstat,_⟩ := rimDiamond_stationary_at_zero (D p)
  obtain ⟨hConf,hPos,hMom,_⟩ :=
    rimSeed_stationary_radial e.stationaryBranch hχ hp hy hstat
  exact ⟨hp,hstat,hConf,hPos,hMom⟩


end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
