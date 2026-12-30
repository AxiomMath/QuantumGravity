import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryWave
import QG.Scalar.Geometry.Spacetime.ADMNormalConstraint
import QG.Scalar.Geometry.Spacetime.ADMMixedConstraint
import QG.Scalar.Geometry.Spacetime.ADMEinsteinAssembly
import QG.Scalar.Geometry.Dirichlet.StationaryConstraints

/-! The initial contracted connection and its time derivative vanish when
the reduced development starts from the compact critical ADM data. -/

noncomputable section
open Filter Matrix Set QG.ScalarModel QG.Geometry QG.Canonical
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM
open Gauge

open private frameNormalSpatial frameNormal traceAdjust_residual from
  QG.Scalar.Geometry.Spacetime.ADMEinsteinAssembly

theorem RegularADM.harmonicSource_time_zero_of_admEquations_near
    {c : Constants} {h : ScalarModel.Four → Mat3} {N φ : Function4} {V : Axis → Function4}
    {τ : ℝ} {x : Space3} (H : RegularADM h N V (τ, x))
    (z : Fields) (a : Potentials) (hConstraints : z.AdmEquations c a)
    (hh : (fun y => h (τ, y)) =ᶠ[𝓝 x] z.metric c a) (hSmooth : MatSmooth 1 (z.metric c a))
    (hPSmooth : MatSmooth 1 (z.momentum c a)) (hPs : ∀ y, (z.momentum c a y).IsSymm)
    (hPos : ∀ y, (z.metric c a y).PosDef)
    (hK : ∀ᶠ y in 𝓝 x, ∀ i j, secondForm h N V (τ, y) i j =
      canonicalSecondForm c.gamma (h (τ, y)) (z.momentum c a y) i j)
    (hφ : ∀ i : Axis, d4 φ i.succ (τ, x) = partialD z.phi i x)
    (hφn : normalD V φ (τ, x) = N (τ, x) * (z.pi x / Real.sqrt (h (τ, x)).det))
    {S : Set ScalarModel.Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ 2 (fun q => admMetric h N V q i j) S)
    (hs : ∀ q ∈ S, (admMetric h N V q).IsSymm)
    (hu : ∀ q ∈ S, IsUnit (admMetric h N V q).det)
    (hSlice : ∀ᶠ y : Space3 in 𝓝 x, (τ, y) ∈ S)
    (hGauge : ∀ᶠ y : Space3 in 𝓝 x, waveGauge (admMetric h N V) (τ, y))
    (hReduced : ReducedEinsteinScalar c (admMetric h N V) φ (τ, x)) (i : Index) :
    d4 (harmonicSource (admMetric h N V) i) 0 (τ, x) = 0 := by
  let p : ScalarModel.Four := (τ, x)
  let g := admMetric h N V
  let Q := admFrame V p
  let R := ricciResidual c g φ p
  let n := normalMultiple (fun j => V j p)
  have hMixed (j : Axis) : (n ᵥ* R) j.succ = 0 := by
    have h := H.ricciMixed_eq_of_germ c z a hh hSmooth hPSmooth hPs hPos hK hφ hφn j
      ((hConstraints x).2 j)
    change (Qᵀ * ScalarModel.ricci g p * Q) 0 j.succ = (c.gamma / 2) *
        (normalD V φ p * d4 φ j.succ p) at h
    rw [← frameNormalSpatial V p R]
    change (Qᵀ * (ScalarModel.ricci g p - (c.gamma / 2) • scalarDyad φ p) * Q) 0 j.succ = 0
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show Qᵀ * scalarDyad φ p * Q = _ from frameScalarDyad]
    exact sub_eq_zero.mpr h
  have hNormal : n ⬝ᵥ (traceAdjust (g p) R *ᵥ n) = 0 := by
    have h := H.normalEinstein_eq_stress_of_germ c z a hh (hPs x) hK.self_of_nhds hφ hφn
      (hConstraints x).1
    change (Qᵀ * ein g p * Q) 0 0 = (c.gamma / 2) * (Qᵀ * stress g φ p * Q) 0 0 at h
    rw [← frameNormal V p, traceAdjust_residual]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact sub_eq_zero.mpr h
  exact hReduced.harmonicSource_time_zero_of_germ hS hg hs hu hSlice hGauge
    H.positive.self_of_nhds.1 H.positive.self_of_nhds.2 rfl hMixed hNormal i

theorem RegularADM.harmonicSource_time_zero_of_admEquations
    {c : Constants} {h : ScalarModel.Four → Mat3} {N φ : Function4} {V : Axis → Function4}
    {τ : ℝ} {x : Space3} (H : RegularADM h N V (τ, x))
    (z : Fields) (a : Potentials) (hConstraints : z.AdmEquations c a)
    (hh : (fun y => h (τ, y)) = z.metric c a) (hSmooth : MatSmooth 1 (z.metric c a))
    (hPSmooth : MatSmooth 1 (z.momentum c a)) (hPs : ∀ y, (z.momentum c a y).IsSymm)
    (hPos : ∀ y, (z.metric c a y).PosDef)
    (hK : ∀ y i j, secondForm h N V (τ, y) i j =
      canonicalSecondForm c.gamma (h (τ, y)) (z.momentum c a y) i j)
    (hφ : ∀ i : Axis, d4 φ i.succ (τ, x) = partialD z.phi i x)
    (hφn : normalD V φ (τ, x) = N (τ, x) * (z.pi x / Real.sqrt (h (τ, x)).det))
    {S : Set ScalarModel.Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ 2 (fun q => admMetric h N V q i j) S)
    (hs : ∀ q ∈ S, (admMetric h N V q).IsSymm)
    (hu : ∀ q ∈ S, IsUnit (admMetric h N V q).det)
    (hSlice : ∀ y : Space3, (τ, y) ∈ S) (hGauge : ∀ y : Space3, waveGauge (admMetric h N V) (τ, y))
    (hReduced : ReducedEinsteinScalar c (admMetric h N V) φ (τ, x)) (i : Index) :
    d4 (harmonicSource (admMetric h N V) i) 0 (τ, x) = 0 :=
  H.harmonicSource_time_zero_of_admEquations_near z a hConstraints hh.eventuallyEq
    hSmooth hPSmooth hPs hPos (Filter.Eventually.of_forall hK) hφ hφn hS hg hs hu
    (Filter.Eventually.of_forall hSlice) (Filter.Eventually.of_forall hGauge) hReduced i

/-- The compact critical equations from the priced carrier suffice for the
vanishing gauge time derivative of a reduced solution with the same ADM data. -/
theorem harmonicSource_time_zero_of_critical_developsFrom
    {c : Constants} {h : ScalarModel.Four → Mat3} {N φ : Function4} {V : Axis → Function4}
    {τ : ℝ} (H : ∀ x : Space3, RegularADM h N V (τ, x)) (y : Amp) (a : Aux)
    (hy : SmoothEnergy y) (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f)
    (hMargin : ∀ r, (spatialMetric c y a r).PosDef ∧ 0 < 1 + a.2.1 r)
    (hf : Energy.finite c y 0 a) (hCritical : ∀ v : Aux, ScalarModel.variation v →
      HasDerivAt (fun t : ℝ => Energy.action c y 0 (a + t • v)) 0 0)
    (hDev : developsFrom (admMetric h N V, φ) τ c y a)
    {S : Set ScalarModel.Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ 2 (fun q => admMetric h N V q i j) S)
    (hs : ∀ q ∈ S, (admMetric h N V q).IsSymm)
    (hu : ∀ q ∈ S, IsUnit (admMetric h N V q).det) (hφ : ContDiffOn ℝ 2 φ S)
    (hSlice : ∀ r : Space3, (τ, r) ∈ S) (hGauge : ∀ r : Space3, waveGauge (admMetric h N V) (τ, r))
    {x : Space3} (hReduced : ReducedEinsteinScalar c (admMetric h N V) φ (τ, x)) (i : Index) :
    d4 (harmonicSource (admMetric h N V) i) 0 (τ, x) = 0 := by
  let g := admMetric h N V
  let z := Energy.data y
  let p := Energy.potentials a
  have hConstraints := adm_equations_of_contDiff_two_critical hy ha hMargin hf hCritical
  have hr := regularPoint_of_contDiff_two_fields hy ha hMargin
  have hBlock (q : ScalarModel.Four) : spatialBlock (g q) = h q := Energy.spatialBlock_assemble ..
  have hh : (fun r => h (τ, r)) = z.metric c p := by
    funext r
    have he : g (τ, r) = liftMetric c y a r := (hDev r).1
    rw [← hBlock (τ, r), he]
    exact Energy.spatialBlock_assemble ..
  have hLapse (r : Space3) : lapseOf (g (τ, r)) = N (τ, r) :=
    Energy.lapseOf_assemble _ _ _ (H r).positive.self_of_nhds.1 (H r).positive.self_of_nhds.2
  have hShift (r : Space3) (j : Axis) : shiftOf (admMetric h N V (τ, r)) j = V j (τ, r) :=
    congrFun (Energy.shiftOf_assemble _ _ _ (H r).positive.self_of_nhds.1) j
  have hShiftD (r : Space3) (j k : Axis) :
      d4 (fun q => shiftOf (admMetric h N V q) j) k.succ (τ, r) = d4 (V j) k.succ (τ, r) := by
    have he : (fun q => shiftOf (g q) j) =ᶠ[𝓝 (τ, r)] V j :=
      (H r).positive.mono fun q hq => congrFun (Energy.shiftOf_assemble _ _ _ hq.1) j
    change d4 (fun q => shiftOf (g q) j) k.succ (τ, r) = _
    exact congrArg (fun D : ScalarModel.Four →L[ℝ] ℝ => D (unit4 k.succ))
      (he.fderiv_eq (𝕜 := ℝ))
  have hK (r : Space3) (i j : Axis) : secondForm h N V (τ, r) i j =
      canonicalSecondForm c.gamma (h (τ, r)) (z.momentum c p r) i j := by
    have he := (hDev r).2.2.2 i j
    change d4 (fun q => h q i j) 0 (τ, r) = _ at he
    rw [hLapse r, hBlock (τ, r)] at he
    have hEntries : (fun q => admMetric h N V q i.succ j.succ) = fun q => h q i j := rfl
    simp only [hShift r, hShiftD r, hEntries] at he
    have hP : z.momentum c p r = spatialMomentum c y a r :=
      congrFun (Energy.momentum_data c y a) r
    unfold secondForm lapseCurvature normalD shiftLower
    rw [he, hP]
    change (_ - _ - _) / 2 / N (τ, r) = _
    have hSymm := isHermitian_iff_isSymm.mp (H r).positive.self_of_nhds.1.1
    simp only [Finset.sum_add_distrib, hSymm.apply _ j, canonicalSecondForm]
    field_simp [(H r).positive.self_of_nhds.2.ne']
    ring
  have hφSpace (j : Axis) : d4 φ j.succ (τ, x) = partialD z.phi j x := by
    have hφD := ((hφ.contDiffAt (hS.mem_nhds (hSlice x))).differentiableAt (by simp))
    rw [d4_space hφD, show (fun r => φ (τ, r)) = z.phi from funext fun r => (hDev r).2.1]
  have hφNormal : normalD V φ (τ, x) = N (τ, x) * (z.pi x / Real.sqrt (h (τ, x)).det) := by
    have he := (hDev x).2.2.1
    change d4 φ 0 (τ, x) = _ at he
    rw [hLapse x, hBlock (τ, x)] at he
    simp only [hShift x] at he
    unfold normalD
    rw [he, add_sub_cancel_right]
    exact mul_div_assoc ..
  exact (H x).harmonicSource_time_zero_of_admEquations z p hConstraints hh
    (hr.metric.of_le (by decide)) hr.momentum hr.symmetric hr.positive hK hφSpace hφNormal
    hS hg hs hu hSlice hGauge hReduced i

end QG.Scalar.Geometry.ADM
