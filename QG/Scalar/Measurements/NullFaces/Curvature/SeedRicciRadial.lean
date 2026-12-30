import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial

/-! The radial Ricci variation in the curved areal and generator gauge. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (QuotientPoint)
open QG.Scalar.Geometry.Gauge (coordinate d4_mul matrixD_apply)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatBondiVariation flatBondiAngularDiagonal flatRicci_connectionDerivative
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private base radius sphereFactor sphereFactor_pos slopeR gammaTable gamma_areal
  arealInverse areal_inverse areal_det_unit metric_d4 dconst dneg base_d4
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private connectionDerivativeVariation from QG.Scalar.Fields.Peierls.MetricWaveVariation

set_option autoImplicit false
set_option maxHeartbeats 1400000

private theorem seedRicci_lapseDerivative {K : QuotientPoint → ℝ} {L : Function4} {p : Four}
    (hK : DifferentiableAt ℝ K (base p)) (hL : DifferentiableAt ℝ L p)
    (hk : K (base p) ≠ 0) :
    d4 (fun q => L q / K (base q)) 1 p =
      d4 L 1 p / K (base p) - L p * slopeR K p / (K (base p))^2 := by
  have hBase : DifferentiableAt ℝ base p :=
    ((coordinate 0).prod (coordinate 1)).differentiableAt
  have hB := hK.comp p hBase
  have h := hL.hasFDerivAt.mul ((hasFDerivAt_inv hk).comp p hB.hasFDerivAt)
  have hFun : (fun q => L q / K (base q)) = L * ((fun x : ℝ => x⁻¹) ∘ K ∘ base) := by
    funext q
    exact div_eq_mul_inv _ _
  simp only [Function.comp_apply] at h
  rw [d4,hFun,h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  change L p * (d4 (fun q => K (base q)) 1 p * (-((K (base p))^2)⁻¹)) +
    (K (base p))⁻¹ * d4 L 1 p = _
  rw [base_d4 hK]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp
  ring

private theorem seedRicci_radialConnectionVariation
    {K E : QuotientPoint → ℝ} (T L U₁ U₂ C S : Function4) {p : Four}
    (hK : DifferentiableAt ℝ K (base p)) (hE : DifferentiableAt ℝ E (base p))
    (hL : DifferentiableAt ℝ L p) (hk : K (base p) ≠ 0) (hr : radius p ≠ 0) :
    let g := facePastArealMetric K E
    let m := flatBondiVariation T L U₁ U₂ C S
    let A := d4 (fun q => L q / K (base q)) 1 p
    let Z := flatBondiAngularDiagonal C p
    (∀ a, connectionVariation g m p a 1 1 = ![0,A,0,0] a) ∧
    (∀ a, connectionVariation g m p a a 1 = ![0,A,Z,-Z] a) ∧
    (∀ a, connectionVariation g m p a 1 a = ![0,A,Z,-Z] a) := by
  intro g m A Z
  have hInv : (g p)⁻¹ = arealInverse (K (base p)) (E (base p))
      ((radius p)^2*sphereFactor p) := areal_inverse hk hr
  have hf := (sphereFactor_pos p).ne'
  refine ⟨?_,?_,?_⟩
  all_goals
    intro a
    fin_cases a <;>
      simp [connectionVariation,connectionNumerator,matrixD_apply,hInv,arealInverse,raise,
        Fin.sum_univ_four,g,metric_d4 hK hE,m,flatBondiVariation,A,
        seedRicci_lapseDerivative hK hL hk,Z,flatBondiAngularDiagonal,dconst,dneg] <;>
      field_simp [hk,hr,hf] <;> ring

/-- On the curved Bondi chart, the radial Ricci variation is the
radial derivative of the relative mixed metric entry, multiplied by (2/r). -/
theorem seedRicci_radialVariation_of_chart
    {K E : QuotientPoint → ℝ} (T L U₁ U₂ C S : Function4) {p : Four}
    (hK : ContDiffAt ℝ 2 K (base p)) (hE : ContDiffAt ℝ 2 E (base p))
    (hL : ContDiffAt ℝ 2 L p) (hk : K (base p) ≠ 0) (hr : radius p ≠ 0)
    (hg : ContDiffAt ℝ 2 (facePastArealMetric K E) p)
    (hm : ContDiffAt ℝ 2 (flatBondiVariation T L U₁ U₂ C S) p) :
    ricciVariation (facePastArealMetric K E) (flatBondiVariation T L U₁ U₂ C S) p 1 1 =
      2 * d4 (fun q => L q / K (base q)) 1 p / radius p := by
  let g := facePastArealMetric K E
  let m := flatBondiVariation T L U₁ U₂ C S
  let A (q : Four) := d4 (fun x => L x / K (base x)) 1 q
  let Z := flatBondiAngularDiagonal C
  have hdet : IsUnit (g p).det := areal_det_unit hk hr
  have hBase : ContinuousAt base p := ((coordinate 0).prod (coordinate 1)).continuous.continuousAt
  have hNear : ∀ᶠ q in 𝓝 p, ∀ a, connectionVariation g m q a 1 1 = ![0,A q,0,0] a ∧
      connectionVariation g m q a a 1 = ![0,A q,Z q,-Z q] a ∧
      connectionVariation g m q a 1 a = ![0,A q,Z q,-Z q] a := by
    filter_upwards [hBase.tendsto.eventually (hK.eventually (by decide)),
      hBase.tendsto.eventually (hE.eventually (by decide)),
      hL.eventually (by decide), (hK.continuousAt.comp hBase).eventually_ne hk,
      (show ContinuousAt radius p from (coordinate 1).continuous.continuousAt).eventually_ne hr] with
      q hqK hqE hqL hqk hqr
    obtain ⟨hrr,htr,htr'⟩ := seedRicci_radialConnectionVariation T L U₁ U₂ C S
      (hqK.differentiableAt (by decide)) (hqE.differentiableAt (by decide))
      (hqL.differentiableAt (by decide)) hqk hqr
    exact fun a => ⟨hrr a,htr a,htr' a⟩
  have hΓ (i a j : Index) : connection g p a i j = gammaTable K E i p a j :=
    congrArg (fun M : Tensor => M a j) (gamma_areal
      (hK.differentiableAt two_ne_zero) (hE.differentiableAt two_ne_zero) hk hr i)
  have hR (a : Index) :
      connectionDerivativeVariation g m p a a 1 1 =
        d4 (fun q => ![0,A q,0,0] a) a p := by
    rw [flatRicci_connectionDerivative hg hm hdet]
    have he : (fun q => connectionVariation g m q a 1 1) =ᶠ[𝓝 p]
        (fun q => ![0,A q,0,0] a) := hNear.mono fun q hq => (hq a).1
    exact congrArg (fun F : Four →L[ℝ] ℝ => F (unit4 a)) he.fderiv_eq
  have hT (a : Index) :
      connectionDerivativeVariation g m p 1 a a 1 =
        d4 (fun q => ![0,A q,Z q,-Z q] a) 1 p := by
    rw [flatRicci_connectionDerivative hg hm hdet]
    have he : (fun q => connectionVariation g m q a a 1) =ᶠ[𝓝 p]
        (fun q => ![0,A q,Z q,-Z q] a) := hNear.mono fun q hq => (hq a).2.1
    exact congrArg (fun F : Four →L[ℝ] ℝ => F (unit4 1)) he.fderiv_eq
  change ricciVariation g m p 1 1 = 2*A p/radius p
  simp only [ricciVariation,Matrix.of_apply,hR,hT,Fin.sum_univ_four,ricciVariationQuadratic]
  have hrr (a : Index) := (hNear.self_of_nhds a).1
  have htr (a : Index) := (hNear.self_of_nhds a).2.1
  have htr' (a : Index) := (hNear.self_of_nhds a).2.2
  norm_num [hΓ,gammaTable,hrr,htr,htr',dconst,dneg,div_eq_mul_inv]
  ring

end QG.Scalar.Laboratory
