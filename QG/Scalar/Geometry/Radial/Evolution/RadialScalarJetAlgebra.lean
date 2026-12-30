import QG.Scalar.Geometry.Radial.Evolution.RadialConstraintHessian
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedMomentum
import QG.Geometry.Constraints.SimilarityScalar

/-! Pointwise polynomial form of the normalized Hamiltonian and flat
momentum-trace equations, with the highest derivatives frozen at the
radial inverse metric. -/

noncomputable section
open Matrix

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry
open QG.Geometry.SpatialSimilarity (scalarResidual)
open private partialD_gamma_at from QG.Scalar.Geometry.Spacetime.MetricSecondJetLimit
open private gammaJet gammaJet_eq from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedMomentum

set_option backward.isDefEq.respectTransparency false

/-- The ordered derivative of the lower-index Christoffel expression. -/
abbrev FlatConnectionDerivative := Axis → Axis → Axis → Axis → ℝ

def flatConnectionDerivative (H : Metric3) (x : Space3) : FlatConnectionDerivative :=
  fun k a i j => partialD (flatGamma H a i j) k x

/-- The Ricci terms with two spatial derivatives of the metric. -/
def radialRicciSecond (B : Mat3) (F : FlatConnectionDerivative) (i j : Axis) : ℝ :=
  ∑ k, ∑ a, B k a * (F k a i j - F j a i k)

/-- The Ricci terms quadratic in the first spatial metric jet. -/
def radialRicciFirst (B : Mat3) (D : Axis → Mat3) (i j : Axis) : ℝ :=
  ∑ k, ((gammaJet (-(B * D k * B)) D k i j -
        gammaJet (-(B * D j * B)) D k i k) +
      ∑ l, (gammaJet B D k k l * gammaJet B D l i j -
        gammaJet B D k j l * gammaJet B D l i k))

theorem radial_ricci_jet_split (H : Metric3) {x : Space3}
    (hH : MatSmooth 2 H) (hdet : (H x).det ≠ 0) (i j : Axis) :
    ricci3 H x i j =
      radialRicciSecond (H x)⁻¹ (flatConnectionDerivative H x) i j +
      radialRicciFirst (H x)⁻¹ (fun k => matD H k x) i j := by
  simp only [ricci3, partialD_gamma_at hH hdet, radialRicciSecond,
    radialRicciFirst, flatConnectionDerivative, gammaJet, flatGamma, matD_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hΓ (a d e : Axis) : gamma3 H x a d e =
      ∑ b, (H x)⁻¹ a b * ((entryD H d b e x + entryD H e b d x - entryD H b d e x) / 2) := by
    rw [← gammaJet_eq H x a d e]
    rfl
  simp only [hΓ]
  congr 1
  funext a
  simp only [entryD]
  ring

/-- Curvature normalized by replacing the two inverse entries on the
second metric jet by their radial values. -/
def radialScalarRemainder (b : ℝ) (B : Mat3) (D : Axis → Mat3)
    (F : FlatConnectionDerivative) : ℝ :=
  (∑ i, ∑ j, B i j * radialRicciFirst B D i j) +
    ∑ i, ∑ j, ∑ k, ∑ a, (B i j * B k a - (b * kr i j) * (b * kr k a)) *
      (F k a i j - F j a i k)

theorem radial_frozen_curvature_contraction (b : ℝ) (F : FlatConnectionDerivative) :
    (∑ i : Axis, ∑ j : Axis, ∑ k : Axis, ∑ a : Axis,
      (b * kr i j) * (b * kr k a) * (F k a i j - F j a i k)) =
      b ^ 2 * ∑ i : Axis, ∑ k : Axis, (F k k i i - F i k i k) := by
  simp only [Fin.sum_univ_three]
  norm_num [kr]
  ring

theorem radial_scalar_jet_split (H : Metric3) {x : Space3}
    (hH : MatSmooth 2 H) (hdet : (H x).det ≠ 0) (b : ℝ) :
    scalar3 H x =
      b ^ 2 * (∑ i, flatRicci H i i x) +
      radialScalarRemainder b (H x)⁻¹ (fun k => matD H k x) (flatConnectionDerivative H x) := by
  simp only [scalar3, radial_ricci_jet_split H hH hdet, radialScalarRemainder,
    radialRicciSecond, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    sub_mul, Finset.sum_sub_distrib, mul_assoc]
  have h := radial_frozen_curvature_contraction b (flatConnectionDerivative H x)
  simp only [mul_assoc] at h
  rw [h]
  have he (i : Axis) : flatRicci H i i x = ∑ k,
      (flatConnectionDerivative H x k k i i - flatConnectionDerivative H x i k i k) := rfl
  simp only [he, Finset.mul_sum]
  ring

def radialKineticQuadratic (H P : Mat3) : ℝ :=
  dot3 P (H * P * H) - (dot3 H P) ^ 2 / 2

/-- On the scalar constraint, this expression equals the scalar
curvature. Its variables are only the value and first spatial jets. -/
def radialOnShellCurvature (γ dInv : ℝ) (H B P : Mat3) (q : ℝ) (a : Axis → ℝ) : ℝ :=
  (γ ^ 2 * radialKineticQuadratic H P + γ * q ^ 2 / 2) * dInv +
    γ / 2 * gradPair B a

theorem radial_scalar_constraint_normalized (c : Constants) (z : Fields)
    (p : Potentials) (x : Space3) (hd : 0 < (z.metric c p x).det)
    (hR : scalarResidual c z p x = 0) :
    scalar3 (z.metric c p) x =
      radialOnShellCurvature c.gamma ((z.metric c p x).det)⁻¹
        (z.metric c p x) (z.metric c p x)⁻¹ (z.momentum c p x)
        (z.pi x) (fun k => partialD z.phi k x) := by
  let H := z.metric c p x
  let P := z.momentum c p x
  let v := Real.sqrt H.det
  have hv : 0 < v := Real.sqrt_pos.mpr hd
  have hγ : 0 < c.gamma := mul_pos (mul_pos (by norm_num) Real.pi_pos) c.gravity
  have hs : v ^ 2 = H.det := Real.sq_sqrt hd.le
  change c.gamma / v * radialKineticQuadratic H P -
    v / c.gamma * scalar3 (z.metric c p) x + z.pi x ^ 2 / (2 * v) +
    v / 2 * gradPair H⁻¹ (fun k => partialD z.phi k x) = 0 at hR
  change _ = radialOnShellCurvature c.gamma H.det⁻¹ H H⁻¹ P _ _
  rw [← hs]
  unfold radialOnShellCurvature
  have he := congrArg (fun r : ℝ => c.gamma / v * r) hR
  simp only [mul_zero] at he
  field_simp [hv.ne', hγ.ne'] at he ⊢
  nlinarith only [he]

/-- The coefficient of the varying Ricci tensor in the normalized flat
trace vanishes when the inverse metric is bI. -/
def radialTraceRicciDefect (b : ℝ) (B : Mat3) (k l : Axis) : ℝ :=
  (∑ i, B i k * B i l) - b * B k l

/-- The Cartesian Hessian coefficient in the normalized flat trace. -/
def radialTraceLapseCoefficient (B : Mat3) (k l : Axis) : ℝ :=
  ∑ i, (B i i * B k l - B i k * B i l)

theorem radial_trace_ricci_defect_zero (b : ℝ) (k l : Axis) :
    radialTraceRicciDefect b (b • (1 : Mat3)) k l = 0 := by
  fin_cases k <;> fin_cases l <;>
    norm_num [radialTraceRicciDefect, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_three]

theorem radial_trace_lapse_coefficient_conformal (b : ℝ) (k l : Axis) :
    radialTraceLapseCoefficient (b • (1 : Mat3)) k l = 2 * b ^ 2 * kr k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [radialTraceLapseCoefficient, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_three, kr] <;> ring

/-- The traced pressure multiplied by gamma over the volume. -/
def radialNormalizedPressureTrace (γ dInv : ℝ) (H B P : Mat3) (q : ℝ)
    (a : Axis → ℝ) : ℝ :=
  ∑ i, (γ ^ 2 * dInv *
    (2 * (P * H * P) i i - dot3 H P * P i i -
      B i i * radialKineticQuadratic H P / 2) +
    γ * ((gradPair B a - q ^ 2 * dInv) * B i i / 4 -
      (∑ k, B i k * a k) ^ 2 / 2))

/-- The normalized gauge source after freezing the Cartesian lapse
Hessian coefficient. The scalar curvature argument can be supplied by
the Hamiltonian constraint. The remaining Ricci and lapse Hessian
arguments are multiplied by coefficients that vanish on the radial slice. -/
def radialNormalizedGaugeSource (γ b dInv vInv : ℝ) (H B P : Mat3)
    (D : Axis → Mat3) (q : ℝ) (a : Axis → ℝ) (n : ℝ)
    (dN : Axis → ℝ) (EN R : Axis → Axis → ℝ)
    (S L : ℝ) : ℝ :=
  γ * vInv * L -
    n * ((b - (∑ i, B i i) / 2) * S +
      (∑ k, ∑ l, radialTraceRicciDefect b B k l * R k l) +
      radialNormalizedPressureTrace γ dInv H B P q a) -
    (∑ k, ∑ l, (radialTraceLapseCoefficient B k l - 2 * b ^ 2 * kr k l) * EN k l) +
    ∑ k, ∑ l, radialTraceLapseCoefficient B k l * (∑ j, gammaJet B D j k l * dN j)

theorem radial_unitStress_trace_normalized (c : Constants) (z : Fields)
    (p : Potentials) (x : Space3) (hd : 0 < (z.metric c p x).det) (b : ℝ) :
    let H := z.metric c p x
    let B := H⁻¹
    let v := Real.sqrt H.det
    let R := ricci3 (z.metric c p) x
    c.gamma / v * (∑ i, unitStress c z p i x) =
      (b - (∑ i, B i i) / 2) * scalar3 (z.metric c p) x +
      (∑ k, ∑ l, radialTraceRicciDefect b B k l * R k l) +
      radialNormalizedPressureTrace c.gamma H.det⁻¹ H B (z.momentum c p x)
        (z.pi x) (fun k => partialD z.phi k x) := by
  dsimp only
  let H := z.metric c p x
  let v := Real.sqrt H.det
  let S := scalar3 (z.metric c p) x
  let B := H⁻¹
  let R := ricci3 (z.metric c p) x
  let A (i : Axis) := ∑ k, ∑ l, B i k * B i l * R k l
  have hv : 0 < v := Real.sqrt_pos.mpr hd
  have hγ : 0 < c.gamma := mul_pos (mul_pos (by norm_num) Real.pi_pos) c.gravity
  have hs : v ^ 2 = H.det := Real.sq_sqrt hd.le
  have hterm (i : Axis) :
      c.gamma / v * unitStress c z p i x =
        A i - B i i * S / 2 +
        (c.gamma ^ 2 * H.det⁻¹ *
          (2 * (z.momentum c p x * H * z.momentum c p x) i i -
            dot3 H (z.momentum c p x) * z.momentum c p x i i -
            B i i * radialKineticQuadratic H (z.momentum c p x) / 2) +
          c.gamma * ((gradPair B (fun k => partialD z.phi k x) - z.pi x ^ 2 * H.det⁻¹) * B i i / 4 -
            (∑ k, B i k * partialD z.phi k x) ^ 2 / 2)) := by
    unfold unitStress
    change c.gamma / v * (v / c.gamma * (A i - B i i * S / 2) + _ + _) = _
    rw [← hs, Real.sqrt_sq hv.le]
    unfold radialKineticQuadratic gradPair
    dsimp only [H, B]
    field_simp [hv.ne', hγ.ne']
    ring
  rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]
  change (∑ i, (A i - B i i * S / 2)) + _ = _
  have hcurv : (∑ i, (A i - B i i * S / 2)) =
      (b - (∑ i, B i i) / 2) * S + ∑ k, ∑ l, radialTraceRicciDefect b B k l * R k l := by
    have he1 : (∑ i, A i) = ∑ k, ∑ l, (∑ i, B i k * B i l) * R k l := by
      simp only [A, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    have he2 : ∑ k, ∑ l, b * B k l * R k l = b * S := by
      simp only [mul_assoc, ← Finset.mul_sum]
      rfl
    simp only [radialTraceRicciDefect, sub_mul, Finset.sum_sub_distrib, he1, he2,
      ← Finset.sum_div, ← Finset.sum_mul]
    ring
  rw [hcurv]
  simp only [radialNormalizedPressureTrace, Finset.sum_add_distrib]
  rfl

theorem radial_lapse_principal_trace_normalized (c : Constants) (H : Metric3)
    (n : Function3) (x : Space3) (hd : 0 < (H x).det) (b : ℝ) :
    let B := (H x)⁻¹
    c.gamma / Real.sqrt (H x).det * (∑ i, lapsePrincipal c H n i x) =
      2 * b ^ 2 * grad2 n x +
      (∑ k, ∑ l, (radialTraceLapseCoefficient B k l - 2 * b ^ 2 * kr k l) *
        partialD (partialD n l) k x) -
      ∑ k, ∑ l, radialTraceLapseCoefficient B k l *
        (∑ j, gamma3 H x j k l * partialD n j x) := by
  dsimp only
  let B := (H x)⁻¹
  let v := Real.sqrt (H x).det
  have hv : 0 < v := Real.sqrt_pos.mpr hd
  have hγ : 0 < c.gamma := mul_pos (mul_pos (by norm_num) Real.pi_pos) c.gravity
  have he (i : Axis) :
      c.gamma / v * lapsePrincipal c H n i x =
        ∑ k, ∑ l, (B i i * B k l - B i k * B i l) * covHess H n k l x := by
    unfold lapsePrincipal
    change c.gamma / v * (v / c.gamma * _) = _
    field_simp [hv.ne', hγ.ne']
    rfl
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => he i)]
  have hswap (W : Axis → Axis → ℝ) :
      (∑ i, ∑ k, ∑ l, (B i i * B k l - B i k * B i l) * W k l) =
      ∑ k, ∑ l, radialTraceLapseCoefficient B k l * W k l := by
    simp only [radialTraceLapseCoefficient, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [hswap]
  let U (k l : Axis) := partialD (partialD n l) k x
  have hkr : ∑ k, ∑ l, 2 * b ^ 2 * kr k l * U k l = 2 * b ^ 2 * grad2 n x := by
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp [kr, U, grad2, ite_mul]
  simp only [covHess, mul_sub, sub_mul, Finset.sum_sub_distrib, hkr, U]
  ring

theorem radial_gauge_constraint_normalized (c : Constants) {y : Amp}
    (hy : SmoothEnergy y) (p : Potentials)
    (n : Function3) (V : Vector3) (x : Space3) (b : ℝ)
    (hY : ∀ j, ContDiff ℝ 2 (p.Y j))
    (hd : 0 < ((QG.Canonical.Energy.data y).metric c p x).det)
    (hR : scalarResidual c (QG.Canonical.Energy.data y) p x = 0)
    (hg : (Hamiltonian.generator c (QG.Canonical.Energy.data y) p n V x).momentum.trace = 0) :
    let z := QG.Canonical.Energy.data y
    let G := z.metric c p
    let H := G x
    let B := H⁻¹
    let P := z.momentum c p x
    2 * b ^ 2 * grad2 n x =
      radialNormalizedGaugeSource c.gamma b H.det⁻¹ (Real.sqrt H.det)⁻¹ H B P
        (fun k => matD G k x) (z.pi x) (fun k => partialD z.phi k x) (n x)
        (fun j => partialD n j x) (fun k l => partialD (partialD n l) k x)
        (ricci3 G x)
        (radialOnShellCurvature c.gamma H.det⁻¹ H B P (z.pi x) (fun k => partialD z.phi k x))
        (-(∑ i, ∑ k, (P k i * partialD (V i) k x + P i k * partialD (V i) k x))) := by
  let z := QG.Canonical.Energy.data y
  let G := z.metric c p
  let v := Real.sqrt (G x).det
  let L := ∑ i, lieMomentum (z.momentum c p) V i x
  let T := ∑ i, unitStress c z p i x
  let H := ∑ i, lapsePrincipal c G n i x
  have hr : L - (n x * T + H) = 0 := by
    rw [Hamiltonian.momentum_trace] at hg
    simpa only [gaugeTrace, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] using hg
  have h := congrArg (fun t : ℝ => c.gamma / v * t) hr
  simp only [mul_sub, mul_add, mul_zero] at h
  rw [show c.gamma / v * (n x * T) = n x * (c.gamma / v * T) by ring] at h
  have hL := radial_lieMomentum_trace_energyData c hy p hY V x
  have hT := radial_unitStress_trace_normalized c z p x hd b
  have hH := radial_lapse_principal_trace_normalized c G n x hd b
  have hS := radial_scalar_constraint_normalized c z p x hd hR
  dsimp only at hL hT hH hS ⊢
  rw [show c.gamma / v * T = _ from hT,
    show c.gamma / v * H = _ from hH, hS, show L = _ from hL] at h
  unfold radialNormalizedGaugeSource
  simp only [gammaJet_eq, ← div_eq_mul_inv]
  linarith only [h]

end QG.Scalar.Geometry.Dirichlet
