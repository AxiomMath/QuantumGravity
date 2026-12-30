import QG.Scalar.Fields.Peierls.WaitAuxiliaryLegendreSlice

/-! Configuration rates for an ADM family whose momenta are read from its
velocities, and transfer of those rates to the chart at first order. -/

noncomputable section

open Matrix Set QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian
open scoped Classical ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open QG.Scalar.Geometry.ADM
open private add sub mul sum div_const inv det coordinate const
  from QG.Scalar.Fields.Peierls.WaitEulerParameterJets
open private sameTangent_congr from QG.Scalar.Fields.Peierls.WaitLegendreMomentum

private abbrev Param := ℝ × ScalarModel.Four

/-- Reading the tensor momentum from the metric velocity gives the exact
configuration equation at each positive ADM point. -/
theorem metricRate_eq_of_tensorLegendreRate (c : Constants) {h : ScalarModel.Four → Mat3}
    {N : Function4} {V : Axis → Function4} {x : ScalarModel.Four} (hh : (h x).PosDef)
    (hN : N x ≠ 0) (i j : Axis) :
    d4 (fun q => h q i j) 0 x =
      N x * speed c.gamma (h x) (tensorLegendreRate c h N V x) i j +
        (∑ k : Axis, V k x * d4 (fun q => h q i j) k.succ x) +
        shiftLower h V x j i + shiftLower h V x i j := by
  have hγ : c.gamma ≠ 0 := (mul_pos (mul_pos (by norm_num) Real.pi_pos) c.gravity).ne'
  have hK := congrArg (fun A : Mat3 => A i j)
    (canonicalSecondForm_legendreMomentum c.gamma (h x) (Matrix.of (secondForm h N V x)) hγ hh)
  change canonicalSecondForm c.gamma (h x) (tensorLegendreRate c h N V x) i j =
    secondForm h N V x i j at hK
  have hspeed (P : Mat3) :
      speed c.gamma (h x) P i j = 2 * canonicalSecondForm c.gamma (h x) P i j := by
    simp only [speed, canonicalSecondForm, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hspeed,hK]
  simp only [secondForm, lapseCurvature, normalD]
  field_simp [hN]
  ring

/-- Reading the scalar momentum from the scalar velocity gives the exact
scalar configuration equation wherever lapse and spatial volume are nonzero. -/
theorem scalarRate_eq_of_scalarLegendreRate {h : ScalarModel.Four → Mat3}
    {N φ : Function4} {V : Axis → Function4} {x : ScalarModel.Four} (hh : (h x).PosDef)
    (hN : N x ≠ 0) :
    d4 φ 0 x = N x * (scalarLegendreRate h N V φ x / Real.sqrt (h x).det) +
      ∑ k : Axis, V k x * d4 φ k.succ x := by
  have hv := (Real.sqrt_pos.mpr hh.det_pos).ne'
  simp only [scalarLegendreRate, normalD]
  field_simp [hN,hv]
  ring

/-- The spatially sliced ADM configuration equations use precisely the
metric and scalar components of the canonical generator. -/
theorem generator_configuration_eq_adm (c : Constants) (z : Fields) (p : Potentials)
    {h P : ScalarModel.Four → Mat3} {N φ π : Function4} {V : Axis → Function4} {t : ℝ} {r : Space3}
    (hh : (fun q => h (t,q)) = z.metric c p) (hP : P (t,r) = z.momentum c p r)
    (hφ : (fun q => φ (t,q)) = z.phi) (hπ : π (t,r) = z.pi r)
    (hs : (h (t,r)).IsSymm)
    (hHd : ∀ i j, DifferentiableAt ℝ (fun q => h q i j) (t,r))
    (hVd : ∀ k, DifferentiableAt ℝ (V k) (t,r)) (hφd : DifferentiableAt ℝ φ (t,r)) :
    let X := generator c z p (fun q => N (t,q)) (fun k q => V k (t,q)) r
    (∀ i j, X.metric i j = N (t,r) * speed c.gamma (h (t,r)) (P (t,r)) i j +
      (∑ k : Axis, V k (t,r) * d4 (fun q => h q i j) k.succ (t,r)) +
      shiftLower h V (t,r) j i + shiftLower h V (t,r) i j) ∧
    X.phi = N (t,r) * (π (t,r) / Real.sqrt (h (t,r)).det) +
      ∑ k : Axis, V k (t,r) * d4 φ k.succ (t,r) := by
  intro X
  constructor
  · intro i j
    simp only [X, generator, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      metricLie, Matrix.of_apply, lieMetric, entryD, shiftLower]
    rw [← hh, ← hP]
    simp only [d4_space (hHd i j), d4_space (hVd _), hs.apply _ j,
      Finset.sum_add_distrib, add_assoc]
  · simp only [X, generator, ← hh, ← hφ, ← hπ, d4_space hφd]

/-- The homogeneous metric-rate defect has zero derivative on each
physical slice when the two sides of the velocity equation have matching jets. -/
theorem hasDerivAt_rateDefect_of_sameTangent {O : Set Param} (hO : IsOpen O)
    {F G R X : Param → ℝ} (h : SameParameterTangent O F G)
    (hR : EqOn R F O) (hX : EqOn X G O) {q : ScalarModel.Four} (hq : (0,q) ∈ O) :
    HasDerivAt (fun s => X (s,q) - R (s,q)) 0 0 := by
  obtain ⟨d, hD, hD'⟩ := (sameTangent_congr hO h hR hX).rate q hq
  simpa only [sub_self] using hD'.fun_sub hD

/-- If the chart momentum and the geometrically reconstructed momentum have
the same first parameter jet, the metric configuration velocity equation
holds to first order on the chart ray. -/
theorem sameTangent_metricRate_of_tensorLegendreRate (c : Constants)
    {O : Set Param} (hO : IsOpen O)
    {h P : Param → Mat3} {N : Param → ℝ} {V : Axis → Param → ℝ}
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun z => h z i j) O)
    (hN : ContDiffOn ℝ ∞ N O) (hV : ∀ i, ContDiffOn ℝ ∞ (V i) O)
    (hPos : ∀ z ∈ O, (h z).PosDef) (hN₀ : ∀ z ∈ O, N z ≠ 0)
    (hP : ∀ i j, SameParameterTangent O
      (fun z => tensorLegendreRate c (fun q => h (z.1,q)) (fun q => N (z.1,q))
        (fun k q => V k (z.1,q)) z.2 i j)
      (fun z => P z i j))
    (i j : Axis) :
    SameParameterTangent O
      (fun z => d4 (fun q => h (z.1,q) i j) 0 z.2)
      (fun z => N z * speed c.gamma (h z) (P z) i j +
        (∑ k : Axis, V k z * d4 (fun q => h (z.1,q) i j) k.succ z.2) +
        shiftLower (fun q => h (z.1,q)) (fun k q => V k (z.1,q)) z.2 j i +
        shiftLower (fun q => h (z.1,q)) (fun k q => V k (z.1,q)) z.2 i j) := by
  let G := fun z : Param => tensorLegendreRate c (fun q => h (z.1,q))
    (fun q => N (z.1,q)) (fun k q => V k (z.1,q)) z.2
  have ht (a b : Axis) := SameParameterTangent.refl hO (hh a b)
  have hShift (a b : Axis) : SameParameterTangent O
      (fun z => shiftLower (fun q => h (z.1,q)) (fun k q => V k (z.1,q)) z.2 a b)
      (fun z => shiftLower (fun q => h (z.1,q)) (fun k q => V k (z.1,q)) z.2 a b) :=
    sum fun k _ => mul (ht a k)
      (coordinate hO (SameParameterTangent.refl hO (hV k)) b.succ)
  have hAdv := sum (s := (Finset.univ : Finset Axis)) fun k _ =>
    mul (SameParameterTangent.refl hO (hV k)) (coordinate hO (ht i j) k.succ)
  have hdet := (det ht).left
  have hVol : ContDiffOn ℝ ∞ (fun z => Real.sqrt (h z).det) O :=
    hdet.sqrt fun z hz => (hPos z hz).det_pos.ne'
  have hFactor := mul (const (O := O) (2 * c.gamma))
    (inv (SameParameterTangent.refl hO hVol)
      (fun z hz => (Real.sqrt_pos.mpr (hPos z hz).det_pos).ne')
      (fun z hz => (Real.sqrt_pos.mpr (hPos z hz).det_pos).ne'))
  have hSpeed : SameParameterTangent O
      (fun z => speed c.gamma (h z) (G z) i j)
      (fun z => speed c.gamma (h z) (P z) i j) := by
    simp only [speed, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.mul_apply, dot3]
    simpa only [div_eq_mul_inv] using mul hFactor
      (sub (sum fun k _ => mul (sum fun l _ => mul (ht i l) (hP l k)) (ht k j))
        (mul (div_const (sum fun a _ => sum fun b _ => mul (ht a b) (hP a b)) 2) (ht i j)))
  refine sameTangent_congr hO
    (add (add (add (mul (SameParameterTangent.refl hO hN) hSpeed) hAdv)
      (hShift j i)) (hShift i j)) ?_ (fun _ _ => rfl)
  intro z hz
  exact metricRate_eq_of_tensorLegendreRate c (h := fun q => h (z.1,q))
    (N := fun q => N (z.1,q)) (V := fun k q => V k (z.1,q))
    (x := z.2) (hPos z hz) (hN₀ z hz) i j

/-- The first parameter jet of the geometric scalar momentum likewise
supplies the first-order scalar configuration velocity equation. -/
theorem sameTangent_scalarRate_of_scalarLegendreRate {O : Set Param} (hO : IsOpen O)
    {h : Param → Mat3} {N φ π : Param → ℝ} {V : Axis → Param → ℝ}
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun z => h z i j) O)
    (hN : ContDiffOn ℝ ∞ N O) (hφ : ContDiffOn ℝ ∞ φ O)
    (hV : ∀ i, ContDiffOn ℝ ∞ (V i) O)
    (hPos : ∀ z ∈ O, (h z).PosDef) (hN₀ : ∀ z ∈ O, N z ≠ 0)
    (hπ : SameParameterTangent O
      (fun z => scalarLegendreRate (fun q => h (z.1,q)) (fun q => N (z.1,q))
        (fun k q => V k (z.1,q)) (fun q => φ (z.1,q)) z.2) π) :
    SameParameterTangent O
      (fun z => d4 (fun q => φ (z.1,q)) 0 z.2)
      (fun z => N z * (π z / Real.sqrt (h z).det) +
        ∑ k : Axis, V k z * d4 (fun q => φ (z.1,q)) k.succ z.2) := by
  have hdet := (det fun a b => SameParameterTangent.refl hO (hh a b)).left
  have hVol : ContDiffOn ℝ ∞ (fun z => Real.sqrt (h z).det) O :=
    hdet.sqrt fun z hz => (hPos z hz).det_pos.ne'
  have hv (z : Param) (hz : z ∈ O) : Real.sqrt (h z).det ≠ 0 :=
    (Real.sqrt_pos.mpr (hPos z hz).det_pos).ne'
  have hAdv := sum (s := (Finset.univ : Finset Axis)) fun k _ =>
    mul (SameParameterTangent.refl hO (hV k))
      (coordinate hO (SameParameterTangent.refl hO hφ) k.succ)
  have hRate := add (mul (SameParameterTangent.refl hO hN)
    (mul hπ (inv (SameParameterTangent.refl hO hVol) hv hv))) hAdv
  refine sameTangent_congr hO hRate ?_ ?_
  · intro z hz
    simpa only [div_eq_mul_inv] using scalarRate_eq_of_scalarLegendreRate (h := fun q => h (z.1,q))
      (N := fun q => N (z.1,q)) (φ := fun q => φ (z.1,q))
      (V := fun k q => V k (z.1,q)) (x := z.2) (hPos z hz) (hN₀ z hz)
  · exact fun z _ => by simp only [div_eq_mul_inv]

end QG.Scalar.Fields
