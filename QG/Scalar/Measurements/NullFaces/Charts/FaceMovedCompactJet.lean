import QG.Scalar.Measurements.NullFaces.Charts.FaceKomarChargeBounds

/-! Coordinate jet estimates for the literal moved compact Ward direction. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology
open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open QG.Scalar.Geometry.Gauge (d4_mul d4_sum gamma_apply linear_expansion matrixD_apply)

namespace QG.Scalar.Laboratory

open private abs_add_le_of_bounds abs_sub_le_of_bounds abs_mul_le_of_bounds abs_sum4_le_of_bounds
  from QG.Scalar.Measurements.NullFaces.Charts.FaceKomarFirstJet
open private faceD4_add faceVectorComponent_contDiffAt from QG.Scalar.Measurements.NullFaces.Charts.FaceCoordinateNoether

set_option autoImplicit false

/-- Additional regular-background estimates in the chart used for the Komar
charges. Every bound is in absolute coordinate components. -/
structure FaceMoveBackgroundCoordinateBound (g : Metric4) (p : Four) (B DB D2B : ℝ) : Prop where
  metric : ∀ i j, |g p i j| ≤ B
  first : ∀ i j a, |d4 (fun q => g q i j) a p| ≤ DB
  second : ∀ i j a b, |d4 (d4 (fun q => g q i j) a) b p| ≤ D2B
  smooth : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p

/-- Coordinate derivatives of the full displacement, including the two
possibly transverse differentiation indices in the second jet. -/
structure FaceMoveDisplacementCoordinateBound (X : Four → Four) (p : Four)
    (V D W : ℝ) : Prop where
  value : ∀ a, |at4 (X p) a| ≤ V
  first : ∀ i a, |d4 (fun q => at4 (X q) a) i p| ≤ D
  second : ∀ i j a, |d4 (d4 (fun q => at4 (X q) a) i) j p| ≤ W
  smooth : ContDiffAt ℝ 2 X p

private theorem faceMove_connection_bound {g : Metric4} {p : Four} {B DB D2B : ℝ}
    (hI : ∀ i j, |(g p)⁻¹ i j| ≤ B)
    (hG : FaceMoveBackgroundCoordinateBound g p B DB D2B) (a i j : Index) :
    |connection g p a i j| ≤ 6 * B * DB := by
  have hNum (k : Index) : |connectionNumerator g p k i j| ≤ 3 * DB := by
    simp only [connectionNumerator, matrixD_apply]
    exact (abs_sub_le_of_bounds (abs_add_le_of_bounds (hG.first k j i) (hG.first k i j))
      (hG.first i j k)).trans_eq (by ring)
  rw [connection_eq_sum, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ (4 * (B * (3 * DB))) / 2 := div_le_div_of_nonneg_right
      (abs_sum4_le_of_bounds fun k => abs_mul_le_of_bounds (hI a k) (hNum k)) (by norm_num)
    _ = _ := by ring

private theorem faceMove_lie_symmetric {g : Metric4} {X : Four → Four} {p : Four}
    (hs : ∀ᶠ q in 𝓝 p, (g q).IsSymm) : (lie g X p).IsSymm := by
  have h0 := hs.self_of_nhds
  have hD (i j k : Index) : d4 (fun q => g q i j) k p = d4 (fun q => g q j i) k p := by
    have he : (fun q => g q i j) =ᶠ[𝓝 p] fun q => g q j i := hs.mono fun q hq => (hq.apply i j).symm
    unfold d4
    rw [he.fderiv_eq]
  apply Matrix.IsSymm.ext
  intro i j
  simp only [lie, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hD i j k, h0.apply k j, h0.apply i k]
  ring

private theorem faceMove_lie_jet_bounds {g : Metric4} {X : Four → Four} {p : Four}
    {B DB D2B V D W : ℝ} (hG : FaceMoveBackgroundCoordinateBound g p B DB D2B)
    (hX : FaceMoveDisplacementCoordinateBound X p V D W) (i j : Index) :
    DifferentiableAt ℝ (fun q => lie g X q i j) p ∧
      |lie g X p i j| ≤ 4 * (V * DB + 2 * (B * D)) ∧
      ∀ a, |d4 (fun q => lie g X q i j) a p| ≤ 4 * (V * D2B + 3 * (DB * D) + 2 * (B * W)) := by
  let U (k : Index) : Function4 := fun q => at4 (X q) k
  let G (i j : Index) : Function4 := fun q => g q i j
  let term (k : Index) : Function4 := fun q =>
    U k q * d4 (G i j) k q + G k j q * d4 (U k) i q + G i k q * d4 (U k) j q
  have hU (k : Index) : ContDiffAt ℝ 2 (U k) p := faceVectorComponent_contDiffAt hX.smooth k
  have hgd (i j : Index) : DifferentiableAt ℝ (G i j) p :=
    (hG.smooth i j).differentiableAt two_ne_zero
  have hud (k : Index) : DifferentiableAt ℝ (U k) p := (hU k).differentiableAt two_ne_zero
  have hgd' (i j k : Index) : DifferentiableAt ℝ (d4 (G i j) k) p :=
    differentiableAt_d4 (hG.smooth i j) k
  have hud' (i k : Index) : DifferentiableAt ℝ (d4 (U k) i) p :=
    differentiableAt_d4 (hU k) i
  have hFirst (k : Index) : DifferentiableAt ℝ (fun q => U k q * d4 (G i j) k q) p :=
    (hud k).mul (hgd' i j k)
  have hSecond (k : Index) : DifferentiableAt ℝ (fun q => G k j q * d4 (U k) i q) p :=
    (hgd k j).mul (hud' i k)
  have hThird (k : Index) : DifferentiableAt ℝ (fun q => G i k q * d4 (U k) j q) p :=
    (hgd i k).mul (hud' j k)
  have ht (k : Index) : DifferentiableAt ℝ (term k) p :=
    ((hFirst k).add (hSecond k)).add (hThird k)
  change DifferentiableAt ℝ (fun q => ∑ k, term k q) p ∧
    |∑ k, term k p| ≤ 4 * (V * DB + 2 * (B * D)) ∧
    ∀ a, |d4 (fun q => ∑ k, term k q) a p| ≤ 4 * (V * D2B + 3 * (DB * D) + 2 * (B * W))
  refine ⟨DifferentiableAt.fun_sum (fun k _ => ht k), ?_, fun a => ?_⟩
  · calc
      _ ≤ 4 * (V * DB + B * D + B * D) := abs_sum4_le_of_bounds fun k =>
        abs_add_le_of_bounds (abs_add_le_of_bounds
          (abs_mul_le_of_bounds (hX.value k) (hG.first i j k))
          (abs_mul_le_of_bounds (hG.metric k j) (hX.first i k)))
          (abs_mul_le_of_bounds (hG.metric i k) (hX.first j k))
      _ = _ := by ring
  · rw [d4_sum (f := term) Finset.univ (fun k _ => ht k)]
    calc
      _ ≤ 4 * ((D * DB + V * D2B) + (DB * D + B * W) + (DB * D + B * W)) :=
        abs_sum4_le_of_bounds fun k => by
          unfold term
          have hPair : DifferentiableAt ℝ
              (fun q => U k q * d4 (G i j) k q + G k j q * d4 (U k) i q) p :=
            (hFirst k).add (hSecond k)
          rw [faceD4_add hPair (hThird k) a, faceD4_add (hFirst k) (hSecond k) a,
            d4_mul (hud k) (hgd' i j k), d4_mul (hgd k j) (hud' i k),
            d4_mul (hgd i k) (hud' j k)]
          exact abs_add_le_of_bounds (abs_add_le_of_bounds
            (abs_add_le_of_bounds (abs_mul_le_of_bounds (hX.first a k) (hG.first i j k))
              (abs_mul_le_of_bounds (hX.value k) (hG.second i j k a)))
            (abs_add_le_of_bounds (abs_mul_le_of_bounds (hG.first k j a) (hX.first i k))
              (abs_mul_le_of_bounds (hG.metric k j) (hX.second i a k))))
            (abs_add_le_of_bounds (abs_mul_le_of_bounds (hG.first i k a) (hX.first j k))
              (abs_mul_le_of_bounds (hG.metric i k) (hX.second j a k)))
      _ = _ := by ring

private theorem faceMove_covariant_add {g m n : Metric4} {p : Four}
    (hm : ∀ i j, DifferentiableAt ℝ (fun q => m q i j) p)
    (hn : ∀ i j, DifferentiableAt ℝ (fun q => n q i j) p)
    (a i j : Index) :
    covariantMetricVariation g (m + n) p a i j =
      covariantMetricVariation g m p a i j + covariantMetricVariation g n p a i j := by
  unfold covariantMetricVariation
  simp only [Pi.add_apply, mul_add, add_mul, Matrix.add_apply, Matrix.sub_apply, matrixD_apply]
  rw [faceD4_add (hm i j) (hn i j)]
  ring

private theorem faceMove_covariant_bound {g h : Metric4} {p : Four} {Γ H DH : ℝ}
    (hΓ : ∀ a i j, |connection g p a i j| ≤ Γ)
    (hH : ∀ i j, |h p i j| ≤ H)
    (hDH : ∀ i j k, |d4 (fun q => h q i j) k p| ≤ DH) (i j k : Index) :
    |covariantMetricVariation g h p k i j| ≤ DH + 8 * Γ * H := by
  simp only [covariantMetricVariation, Matrix.sub_apply, matrixD_apply, Matrix.mul_apply,
    Matrix.transpose_apply, gamma_apply]
  exact (abs_sub_le_of_bounds (abs_sub_le_of_bounds (hDH i j k)
    (abs_sum4_le_of_bounds fun a => abs_mul_le_of_bounds (hΓ a k i) (hH a j)))
    (abs_sum4_le_of_bounds fun a => abs_mul_le_of_bounds (hH i a) (hΓ a k j))).trans_eq (by ring)

/-- The literal moved source has the indicated covariant first jet and scalar
value on the same chart as the charge. The estimates are pointwise and uniform
when these component bounds hold with common constants. -/
theorem faceMovePoints_covariant_bound {g : Metric4} {φ : Function4} {v : Source}
    {X : Four → Four} {p : Four} {B DB D2B V D W H DH Ψ : ℝ}
    (hg : FaceKomarBackgroundBound g φ p B)
    (hG : FaceMoveBackgroundCoordinateBound g p B DB D2B)
    (hX : FaceMoveDisplacementCoordinateBound X p V D W)
    (hv : FaceKomarPerturbationBound g v p H DH Ψ) :
    FaceKomarPerturbationBound g (movePoints g φ v X) p
      (H + 4 * (V * DB + 2 * (B * D)))
      (DH + (4 * (V * D2B + 3 * (DB * D) + 2 * (B * W)) + 48 * B * DB * (4 * (V * DB + 2 * (B * D)))))
      (Ψ + 4 * (V * B)) := by
  have hL := faceMove_lie_jet_bounds hG hX
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact abs_add_le_of_bounds (hv.metric i j) (hL i j).2.1
  · intro i j k
    change |covariantMetricVariation g (v.1 + lie g X) p i j k| ≤ _
    rw [faceMove_covariant_add hv.differentiable (fun i j => (hL i j).1)]
    exact (abs_add_le_of_bounds (hv.derivative i j k)
      (faceMove_covariant_bound (faceMove_connection_bound hg.inverse hG)
        (fun i j => (hL i j).2.1) (fun i j => (hL i j).2.2) j k i)).trans_eq (by ring)
  · change |v.2 p + fderiv ℝ φ p (X p)| ≤ _
    rw [linear_expansion]
    exact abs_add_le_of_bounds hv.scalar
      (abs_sum4_le_of_bounds fun a => abs_mul_le_of_bounds (hX.value a) (hg.scalarDerivative a))
  · intro i j
    exact (hv.differentiable i j).add (hL i j).1
  · exact hv.symmetric.add (faceMove_lie_symmetric hg.symmetric)

/-- One common enlargement of the regular-cut constant for the moved
perturbation and the covariant displacement. -/
def faceMoveCutConstant (B C : ℝ) : ℝ :=
  (1 + 24 * B + 24 * B ^ 2 + 576 * B ^ 3) * C

/-- With coordinate displacement and background jets of orders `1`,
`r⁻¹`, and `r⁻²`, both endpoint inputs have the required radial powers. Bounds are absolute components in the same chart. -/
theorem faceMovePoints_cut_bounds {g : Metric4} {φ : Function4} {v : Source}
    {X : Four → Four} {p : Four} {B C r : ℝ}
    (hB : 1 ≤ B) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hg : FaceKomarBackgroundBound g φ p B)
    (hG : FaceMoveBackgroundCoordinateBound g p B (B/r) (B/r^2))
    (hv : FaceKomarPerturbationBound g v p C C C)
    (hX : FaceMoveDisplacementCoordinateBound X p C (C/r) (C/r^2)) :
    let Ccut := faceMoveCutConstant B C
    FaceKomarDisplacementBound g X p Ccut (Ccut/r) ∧
      FaceKomarPerturbationBound g (movePoints g φ v X) p (Ccut/r) (Ccut/r^2) (Ccut/r) := by
  intro Ccut
  have hB₀ : 0 ≤ B := by linarith
  have hC : 0 ≤ C := (abs_nonneg _).trans hv.scalar
  have hR₁ : C ≤ C/r := (le_div_iff₀ hr).2 (mul_le_of_le_one_right hC hr₁)
  have hR₂ : C/r ≤ C/r^2 := by
    rw [pow_two, ← div_div]
    exact (le_div_iff₀ hr).2 (mul_le_of_le_one_right (div_nonneg hC hr.le) hr₁)
  have hR : C ≤ C/r^2 := hR₁.trans hR₂
  let A := 1 + 24 * B + 24 * B^2 + 576 * B^3
  have hA {a : ℝ} (ha : a ≤ A) : a * C ≤ Ccut := mul_le_mul_of_nonneg_right ha hC
  have hA₁ {a : ℝ} (ha : a ≤ A) : a * (C/r) ≤ Ccut/r := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hA ha) hr.le
  have hA₂ {a : ℝ} (ha : a ≤ A) : a * (C/r^2) ≤ Ccut/r^2 := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hA ha) (sq_nonneg r)
  have h1 : 1 ≤ A := by
    dsimp [A]
    have : 0 ≤ 24 * B + 24 * B^2 + 576 * B^3 := by positivity
    linarith
  have h24B2 : 1 + 24 * B^2 ≤ A := by
    dsimp [A]
    have : 0 ≤ 24 * B + 576 * B^3 := by positivity
    linarith
  have h12B : 1 + 12 * B ≤ A := by
    dsimp [A]
    have : 0 ≤ 12 * B + 24 * B^2 + 576 * B^3 := by positivity
    linarith
  have h576B3 : 1 + 24 * B + 576 * B^3 ≤ A := by
    dsimp [A]
    have : 0 ≤ 24 * B^2 := by positivity
    linarith
  have h4B : 1 + 4 * B ≤ A := by linarith
  have hMove := faceMovePoints_covariant_bound hg hG hX hv
  have hΓC : C/r + 4 * (6 * B * (B/r) * C) = (1 + 24 * B^2) * (C/r) := by
    ring
  have hLC : 4 * (C * (B/r) + 2 * (B * (C/r))) = 12 * B * (C/r) := by
    ring
  have hDC : 4 * (C * (B/r^2) + 3 * ((B/r) * (C/r)) + 2 * (B * (C/r^2))) =
      24 * B * (C/r^2) := by
    field_simp [hr.ne']
    ring
  have hCorr : 48 * B * (B/r) * (12 * B * (C/r)) = 576 * B^3 * (C/r^2) := by
    field_simp [hr.ne']
    ring
  constructor
  · constructor
    · intro a
      exact (hX.value a).trans (by simpa only [one_mul] using hA h1)
    · intro i a
      unfold faceVectorDerivative
      calc
        _ ≤ C/r + 4 * (6 * B * (B/r) * C) := abs_add_le_of_bounds (hX.first i a)
          (abs_sum4_le_of_bounds fun k =>
            abs_mul_le_of_bounds (faceMove_connection_bound hg.inverse hG a i k) (hX.value k))
        _ = (1 + 24 * B^2) * (C/r) := hΓC
        _ ≤ Ccut/r := hA₁ h24B2
  · refine ⟨?_, ?_, ?_, hMove.differentiable, hMove.symmetric⟩
    · intro i j
      calc
        _ ≤ C + 12 * B * (C/r) := by simpa only [hLC] using hMove.metric i j
        _ ≤ C/r + 12 * B * (C/r) := add_le_add hR₁ le_rfl
        _ = (1 + 12 * B) * (C/r) := by ring
        _ ≤ Ccut/r := hA₁ h12B
    · intro i j k
      calc
        _ ≤ C + (24 * B * (C/r^2) + 576 * B^3 * (C/r^2)) := by
          simpa only [hLC, hDC, hCorr] using hMove.derivative i j k
        _ ≤ C/r^2 + (24 * B * (C/r^2) + 576 * B^3 * (C/r^2)) := add_le_add hR le_rfl
        _ = (1 + 24 * B + 576 * B^3) * (C/r^2) := by ring
        _ ≤ Ccut/r^2 := hA₂ h576B3
    · calc
        _ ≤ C + 4 * (C * B) := hMove.scalar
        _ ≤ C/r + 4 * ((C/r) * B) := by gcongr
        _ = (1 + 4 * B) * (C/r) := by ring
        _ ≤ Ccut/r := hA₁ h4B

private theorem faceMove_perturbation_bound_of_germ {g : Metric4} {v w : Source} {p : Four}
    {H DH Ψ : ℝ} (hM : v.1 =ᶠ[𝓝 p] w.1) (hψ : v.2 =ᶠ[𝓝 p] w.2)
    (hw : FaceKomarPerturbationBound g w p H DH Ψ) :
    FaceKomarPerturbationBound g v p H DH Ψ := by
  have he (i j : Index) : (fun q => v.1 q i j) =ᶠ[𝓝 p] fun q => w.1 q i j :=
    hM.mono fun q hq => congrArg (fun M : Tensor => M i j) hq
  refine ⟨?_, ?_, ?_, fun i j => (he i j).differentiableAt_iff.mpr (hw.differentiable i j), ?_⟩
  · intro i j
    rw [hM.self_of_nhds]
    exact hw.metric i j
  · intro i j k
    have hD : d4 (fun q => v.1 q j k) i p = d4 (fun q => w.1 q j k) i p := by
      unfold d4
      rw [(he j k).fderiv_eq]
    simpa only [covariantMetricVariation, Matrix.sub_apply, matrixD_apply, hM.self_of_nhds, hD]
      using hw.derivative i j k
  · rw [hψ.self_of_nhds]
    exact hw.scalar
  · rw [hM.self_of_nhds]
    exact hw.symmetric

private theorem faceMove_perturbation_bound_of_local_movePoints
    {g : Metric4} {φ : Function4} {v v' : Source} {X : Four → Four}
    {S : Set Four} {p : Four} {H DH Ψ : ℝ} (hS : IsOpen S) (hp : p ∈ S)
    (hc : EqOn (v' - v).1 (movePoints g φ (0, 0) X).1 S ∧
      EqOn (v' - v).2 (movePoints g φ (0, 0) X).2 S)
    (hV : FaceKomarPerturbationBound g (movePoints g φ v X) p H DH Ψ) :
    FaceKomarPerturbationBound g v' p H DH Ψ := by
  refine faceMove_perturbation_bound_of_germ ?_ ?_ hV
  · filter_upwards [hS.mem_nhds hp] with q hq
    have he : v'.1 q - v.1 q = (movePoints g φ (0, 0) X).1 q := hc.1 hq
    simpa only [movePoints, Pi.add_apply, Pi.zero_apply, zero_add, add_comm] using
      sub_eq_iff_eq_add.mp he
  · filter_upwards [hS.mem_nhds hp] with q hq
    have he : v'.2 q - v.2 q = (movePoints g φ (0, 0) X).2 q := hc.2 hq
    simpa only [movePoints, Pi.zero_apply, zero_add, add_comm] using sub_eq_iff_eq_add.mp he

/-- The two actual Komar endpoint charges, using the local `movePoints`
identity and regular coordinate bounds for the compact displacement. The
angle remains universally quantified under the same eventual radius. -/
theorem faceKomarOrientedEndpointCharge_eventually_abs_le_pair_of_coordinate_jets
    (future : Bool) {c : Constants} {g : Metric4} {φ : Function4} {u v v' : Source}
    {Xc Xs : Four → Four} {S : Set Four} {R B C : ℝ} (hS : IsOpen S) (hR : 0 < R)
    (hB : 1 ≤ B) (hγ : |c.gamma⁻¹| ≤ B)
    (hRim : ∀ n : Angle, (0,R • n.val) ∈ S ∧
      Xc =ᶠ[𝓝 ((0 : ℝ),R • n.val)] 0 ∧ ZeroPerturbationGerm v (0,R • n.val))
    (hc : EqOn (v' - v).1 (movePoints g φ (0, 0) Xc).1 S ∧
      EqOn (v' - v).2 (movePoints g φ (0, 0) Xc).2 S)
    (hData : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ n : Angle,
      let p := ((0 : ℝ),r • n.val)
      p ∈ S ∧ FaceKomarBackgroundBound g φ p B ∧
      FaceMoveBackgroundCoordinateBound g p B (B/r) (B/r^2) ∧
      FaceKomarPerturbationBound g u p C C C ∧ FaceKomarPerturbationBound g v p C C C ∧
      FaceMoveDisplacementCoordinateBound Xc p C (C/r) (C/r^2) ∧
      FaceKomarDisplacementBound g Xs p (C*r) C) :
    let Ccut := Real.sqrt (1728 * B ^ 4 * MeasureTheory.Measure.real solid univ) *
      faceMoveCutConstant B C
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |faceKomarOrientedEndpointCharge future c g φ u Xc R r| ≤ 4 * Ccut ^ 2 * r ∧
      |faceKomarOrientedEndpointCharge future c g φ v' Xs R r| ≤ 4 * Ccut ^ 2 * r := by
  refine faceKomarOrientedEndpointCharge_eventually_abs_le_pair future hS hR hB hγ hRim hc ?_
  have hPos : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hSmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Iio (1 : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [hData, hPos, hSmall] with r hJet hr hr₁
  intro n
  obtain ⟨hp, hg, hG, hu, hv, hX, hs⟩ := hJet n
  have hB₀ : 0 ≤ B := by linarith
  have hC : 0 ≤ C := (abs_nonneg _).trans hu.scalar
  have hA : 1 ≤ (1 + 24 * B + 24 * B^2 + 576 * B^3) := by
    have : 0 ≤ 24 * B + 24 * B^2 + 576 * B^3 := by positivity
    linarith
  have hL : C ≤ faceMoveCutConstant B C := by
    simpa only [faceMoveCutConstant, one_mul] using mul_le_mul_of_nonneg_right hA hC
  obtain ⟨hXC, hVC⟩ := faceMovePoints_cut_bounds hB hr hr₁.le hg hG hv hX
  refine ⟨hg, ?_, hXC, faceMove_perturbation_bound_of_local_movePoints hS hp hc hVC, ?_⟩
  · exact ⟨fun i j => (hu.metric i j).trans hL, fun i j k => (hu.derivative i j k).trans hL,
      hu.scalar.trans hL, hu.differentiable, hu.symmetric⟩
  · exact ⟨fun i => (hs.value i).trans (mul_le_mul_of_nonneg_right hL hr.le),
      fun i j => (hs.derivative i j).trans hL⟩

end QG.Scalar.Laboratory
