import QG.Scalar.Geometry.Spacetime.ADMNormalLine
import QG.Scalar.Geometry.Spacetime.ADMFormVariation

/-! The spatial Ricci residual with arbitrary Hamiltonian rate defect. -/

noncomputable section
open Filter QG.ScalarModel QG.Geometry Matrix Hamiltonian
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

theorem RegularADM.ricciSpatial_sub_matter_eq_defects {h P : ScalarModel.Four → Mat3} {N φ : Function4}
    {V : Axis → Function4} {t : ℝ} {r : Space3} (H : RegularADM h N V (t,r))
    (c : Constants) (z : Fields) (p : Potentials)
    (hh : (fun y => h (t,y)) = z.metric c p)
    (hP : (fun y => P (t,y)) = z.momentum c p)
    (hPd : ∀ i j, DifferentiableAt ℝ (fun q => P q i j) (t,r))
    (hPs : (P (t,r)).IsSymm)
    (hK : ∀ i j : Axis, (fun q => secondForm h N V q i j) =ᶠ[𝓝 (t,r)]
      fun q => canonicalSecondForm c.gamma (h q) (P q) i j)
    (hφ : ∀ i : Axis, d4 φ i.succ (t,r) = partialD z.phi i r)
    (Dₚ : Mat3)
    (hVelocity : ∀ i j : Axis, HasDerivAt (fun s => P (s,r) i j)
      ((Hamiltonian.generator c z p (fun y => N (t,y)) (fun a y => V a (t,y)) r).momentum i j +
        Dₚ i j) t)
    (i j : Axis) :
    let x : ScalarModel.Four := (t,r)
    let v := Real.sqrt (h x).det
    N x * (ScalarModel.ricci (admMetric h N V) x i.succ j.succ -
      (c.gamma / 2) * (d4 φ i.succ x * d4 φ j.succ x)) =
      (traceReverse3 (h x) (h x)⁻¹ ((c.gamma / v) • (h x * Dₚ * h x))) i j -
        (N x * c.gamma / (4 * v) * SpatialSimilarity.scalarResidual c z p r) * h x i j := by
  dsimp only
  let x : ScalarModel.Four := (t,r)
  let J : Mat3 := Matrix.of fun a b => d4 (V a) b.succ x
  let g := h x
  let B := g⁻¹
  let K := canonicalSecondForm c.gamma g (P x)
  let θ := (B * K).trace
  let q := (B * (K * B * K)).trace
  let v := Real.sqrt g.det
  let n := N x
  let R : Mat3 := Matrix.of (ricci3 (z.metric c p) r)
  let D := dyad (fun i => partialD z.phi i r) (fun i => partialD z.phi i r)
  let Z := CurvatureChange.hessian (z.metric c p) (fun y => N (t,y)) r
  let F := Hamiltonian.stress c z p (fun y => N (t,y)) r
  let F' := F - Dₚ
  let A := (c.gamma / v) • (g * F * g)
  let A' := (c.gamma / v) • (g * F' * g)
  let b := z.pi r / v
  let W := (4 * n) • (K * B * K) - (3 * n * θ) • K + (n * (θ^2 - q)) • g -
    traceReverse3 g B A'
  let line := normalLine V x
  have h0 : line 0 = x := normalLine_zero V x
  have hpos : g.PosDef := H.positive.self_of_nhds.1
  have hs : g.IsSymm := isHermitian_iff_isSymm.mp hpos.1
  have hB : B.IsSymm := hs.inv
  have hunit : IsUnit g.det := isUnit_iff_ne_zero.mpr hpos.det_pos.ne'
  have hInv : B * g = 1 := Matrix.nonsing_inv_mul _ hunit
  have hn : n ≠ 0 := H.positive.self_of_nhds.2.ne'
  have hv : v ≠ 0 := (Real.sqrt_pos.mpr hpos.det_pos).ne'
  have hγ : c.gamma ≠ 0 := (mul_pos (mul_pos (by norm_num) Real.pi_pos) c.gravity).ne'
  have hln : Tendsto line (𝓝 0) (𝓝 x) := h0 ▸ (continuous_normalLine V x).continuousAt
  have hKP (a b : Axis) : secondForm h N V x a b = K a b := (hK a b).eq_of_nhds
  have hKs : K.IsSymm := by
    ext a b
    rw [Matrix.transpose_apply, ← hKP a b, ← hKP b a, secondForm, secondForm,
      H.lapseCurvature_symm a b]
  have hRateH : MatVariation (h ∘ line) ((2 * n) • K + Jᵀ * g + g * J) := by
    intro a b
    have hD := normalLine_derivative ((H.spatial a b).differentiableAt two_ne_zero) V
    have hl : lapseCurvature h V x a b = n * K a b := by
      rw [← hKP a b, secondForm]
      change lapseCurvature h V x a b = n * (lapseCurvature h V x a b / n)
      field_simp
    have hx : (Jᵀ * g) a b = shiftLower h V x b a := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, J, Matrix.of_apply, shiftLower, g]
      exact Finset.sum_congr rfl fun d _ => by
        change _ * g d b = g b d * _
        rw [hs.apply b d, mul_comm]
    have hy : (g * J) a b = shiftLower h V x a b := rfl
    have he : ((2 * n) • K + Jᵀ * g + g * J) a b = normalD V (fun q => h q a b) x := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hx, hy]
      change (normalD V (fun q => h q a b) x - shiftLower h V x b a -
        shiftLower h V x a b) / 2 = n * K a b at hl
      linarith only [hl]
    rw [he]
    exact hD
  have hRateP : MatVariation (P ∘ line)
      (J.trace • P x - J * P x - P x * Jᵀ - F') := by
    intro a b
    have hd := normalLine_derivative (hPd a b) V
    have ht : d4 (fun q => P q a b) 0 x =
        (Hamiltonian.generator c z p (fun y => N (t,y)) (fun a y => V a (t,y)) r).momentum a b + Dₚ a b :=
      (d4_time (hPd a b)).trans (hVelocity a b).deriv
    have hq (i : Axis) : d4 (fun q => P q a b) i.succ x =
        entryD (z.momentum c p) i a b r := by
      rw [d4_space (hPd a b), show (fun y => P (t,y) a b) = _ from
        congrArg (fun f : Metric3 => fun y => f y a b) hP]
      rfl
    have hV (a b : Axis) : partialD (fun y => V a (t,y)) b r = d4 (V a) b.succ x :=
      (d4_space ((H.shift a).differentiableAt two_ne_zero) b).symm
    have hPx : z.momentum c p r = P x := (congrFun hP r).symm
    have he : (J.trace • P x - J * P x - P x * Jᵀ - F') a b =
        normalD V (fun q => P q a b) x := by
      simp only [normalD, ht, hq, Hamiltonian.generator, momentumLie, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, hV, hPx, F', F, Matrix.trace,
        Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, J, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_mul]
      simp only [mul_comm (P x _ _) (d4 _ _ _)]
      ring
    rw [he]
    exact hd
  have hVar : MatVariation (fun s => canonicalSecondForm c.gamma (h (line s)) (P (line s)))
      (Jᵀ * K + K * J + W) := by
    have ha : MatVariation (h ∘ line)
        ((2 * n) • canonicalSecondForm c.gamma ((h ∘ line) 0) ((P ∘ line) 0) +
          Jᵀ * (h ∘ line) 0 + (h ∘ line) 0 * J) := by
      simpa only [Function.comp_apply, h0] using hRateH
    have hp : MatVariation (P ∘ line)
        (J.trace • (P ∘ line) 0 - J * (P ∘ line) 0 - (P ∘ line) 0 * Jᵀ - F') := by
      simpa only [Function.comp_apply, h0] using hRateP
    simpa only [Function.comp_apply, h0] using canonicalSecondForm_deriv c.gamma n J F'
      ((hln.eventually H.positive).mono fun _ hp => hp.1) ha hp
  have hD (a b : Axis) :
      normalD V (fun q => secondForm h N V q a b) x = (Jᵀ * K + K * J + W) a b := by
    have hd := normalLine_derivative ((H.secondForm_smooth a b).differentiableAt one_ne_zero) V
    exact hd.unique ((hVar a b).congr_of_eventuallyEq (hln.eventually (hK a b)))
  have hSymmGerm (a b : Axis) :
      (fun q => secondForm h N V q a b) =ᶠ[𝓝 x] fun q => secondForm h N V q b a := by
    filter_upwards [H.positive.eventually_nhds] with y hy
    have hE : (fun z => h z a b) =ᶠ[𝓝 y] fun z => h z b a :=
      hy.mono fun _ hp => (isHermitian_iff_isSymm.mp hp.1.1).apply b a
    have hF : fderiv ℝ (fun z => h z a b) y = fderiv ℝ (fun z => h z b a) y := hE.fderiv_eq
    simp only [secondForm, lapseCurvature, normalD, d4, hF]
    ring
  have hSD : normalD V (fun q => secondForm h N V q j i) x =
      normalD V (fun q => secondForm h N V q i j) x := by
    have ht : fderiv ℝ (fun z => secondForm h N V z j i) x =
        fderiv ℝ (fun z => secondForm h N V z i j) x := (hSymmGerm j i).fderiv_eq
    simp only [normalD, d4, ht]
  have hL (a b : Axis) : mixedLapseCurvature h V x a b = n * (B * K) a b := by
    have hP (a b : Axis) : lapseCurvature h V x a b = n * K a b := by
      have hn' : N x ≠ 0 := hn
      rw [← hKP a b, secondForm, mul_div_cancel₀ _ hn']
    simp only [mixedLapseCurvature, mulVec, dotProduct, hP, B, g, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hAdj (a b : Axis) : (Jᵀ * K + K * J) a b =
      ∑ d, (d4 (V d) a.succ x * K d b + K a d * d4 (V d) b.succ x) := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, J, Matrix.of_apply,
      Finset.sum_add_distrib]
  have hJs : (Jᵀ * K + K * J).IsSymm := by
    change (Jᵀ * K + K * J)ᵀ = _
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      hKs.eq, Matrix.transpose_transpose, add_comm]
  have hQs : (K * B * K).IsSymm := by
    change (K * B * K)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hKs.eq, hB.eq, Matrix.mul_assoc]
  have hQ₁ (a b : Axis) :
      (∑ d, (B * K) d a * K d b) = (K * B * K) a b := by
    change (((B * K)ᵀ * K) a b) = _
    rw [Matrix.transpose_mul, hB.eq, hKs.eq]
  have hQ₂ (a b : Axis) :
      (∑ d, K a d * (B * K) d b) = (K * B * K) a b := by
    change (K * (B * K)) a b = _
    rw [Matrix.mul_assoc]
  have hcod : (∑ a, (mixedLapseCurvature h V x a a * secondForm h N V x j i -
      (mixedLapseCurvature h V x a j + d4 (V a) j.succ x) * secondForm h N V x a i -
      secondForm h N V x j a * (mixedLapseCurvature h V x a i + d4 (V a) i.succ x))) =
      n * θ * K i j - (2 * n) * (K * B * K) i j - (Jᵀ * K + K * J) i j := by
    rw [hJs.apply j i, hAdj]
    have hTri : (∑ a, (B * K) a a * K j i) = θ * K j i := by
      rw [← Finset.sum_mul]
      rfl
    simp only [hL, hKP, Finset.sum_sub_distrib, Finset.sum_add_distrib, add_mul, mul_add,
      mul_assoc, ← Finset.mul_sum, hTri, hQ₁, ← mul_assoc (K _ _) n, mul_comm (K _ _) n,
      mul_assoc n, hQ₂]
    simp only [← Matrix.mul_assoc]
    rw [hKs.apply i j, hQs.apply i j]
    ring
  have h₁ := H.ricci_spatial i j
  dsimp only at h₁
  change n * ScalarModel.ricci (admMetric h N V) x i.succ j.succ = _ at h₁
  rw [hSD, hD, hcod, H.sliceLapseHessian_eq, hh] at h₁
  have hGeom : n * ScalarModel.ricci (admMetric h N V) x i.succ j.succ =
      (n • R - Z + W + (n * θ) • K - (2 * n) • (K * B * K)) i j := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      R, Z, CurvatureChange.hessian, Matrix.of_apply]
    simp only [Matrix.add_apply] at h₁
    linear_combination h₁
  have hZ : A =
      n • R - Z + ((B * Z).trace - n * (B * R).trace / 2) • g +
      n • ((2 : ℝ) • (K * B * K) - (2 * θ) • K - ((q - θ^2) / 2) • g) +
      (n * c.gamma) • ((((B * D).trace - b^2) / 4) • g - (1/2 : ℝ) • D) := by
    have hg : z.metric c p r = g := (congrFun hh r).symm
    have hp : z.momentum c p r = P x := (congrFun hP r).symm
    have hF := loweredStress c z p (fun y => N (t,y)) r (hg ▸ hpos) (hp ▸ hPs)
    simpa only [hg, hp] using hF
  have hT : (B * R).trace + θ^2 - q - (c.gamma / 2) * ((B * D).trace + b^2) =
      -(c.gamma / v) * SpatialSimilarity.scalarResidual c z p r := by
    have hg : z.metric c p r = g := (congrFun hh r).symm
    have hp : z.momentum c p r = P x := (congrFun hP r).symm
    have hTrace := canonicalSecondForm_trace hpos hPs c.gamma 1
    dsimp only at hTrace
    simp only [one_smul, one_mul, neg_mul] at hTrace
    have hq : q = ((B * K) * (B * K)).trace := by simp only [q, Matrix.mul_assoc]
    have hTrace' : θ^2 - q = -((c.gamma / v)^2 * square g (P x)) := by
      rw [hq]
      exact hTrace
    have hRt : scalar3 (z.metric c p) r = (B * R).trace := by
      change dot3 (z.metric c p r)⁻¹ R = _
      rw [hg, dot3_trace, hB.eq]
    have hDt : (∑ i, ∑ j, (z.metric c p r)⁻¹ i j * partialD z.phi i r * partialD z.phi j r) =
        (B * D).trace := by
      rw [hg, ← hB.eq, ← dot3_trace]
      simp only [dot3, D, dyad, Matrix.of_apply, mul_assoc, B]
    have hC' : SpatialSimilarity.scalarResidual c z p r =
        c.gamma / v * square g (P x) - v / c.gamma * (B * R).trace +
          z.pi r^2 / (2 * v) + v / 2 * (B * D).trace := by
      dsimp only [SpatialSimilarity.scalarResidual]
      rw [hRt, hDt, hg, hp, ← square]
    rw [add_sub_assoc, hTrace', hC']
    change _ = -(c.gamma / v) * _
    dsimp only [b]
    field_simp
    ring
  have hA' : A' = A - (c.gamma / v) • (g * Dₚ * g) := by
    simp only [A', A, F', Matrix.mul_sub, Matrix.sub_mul, smul_sub]
  have hW : W = (4 * n) • (K * B * K) - (3 * n * θ) • K + (n * (θ^2 - q)) • g -
      traceReverse3 g B A + traceReverse3 g B ((c.gamma / v) • (g * Dₚ * g)) := by
    unfold W
    rw [hA']
    simp only [traceReverse3, Matrix.mul_sub, Matrix.trace_sub]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hUnforced (a b' : Axis) :
      (n • R - Z + (2 * n) • (K * B * K) - (2 * n * θ) • K +
        (n * (θ^2 - q)) • g - traceReverse3 g B A) a b' =
      ((n * c.gamma / 2) • D) a b' -
        n * c.gamma / (4 * v) * SpatialSimilarity.scalarResidual c z p r * g a b' := by
    rw [hZ]
    unfold traceReverse3
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_smul, hInv, smul_eq_mul]
    have h1 : (1 : Mat3).trace = 3 := by simp
    rw [h1]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (n * g a b' / 4) * hT
  have hFull :
      n * ScalarModel.ricci (admMetric h N V) x i.succ j.succ =
      ((n * c.gamma / 2) • D) i j -
        n * c.gamma / (4 * v) * SpatialSimilarity.scalarResidual c z p r * g i j +
        (traceReverse3 g B ((c.gamma / v) • (g * Dₚ * g))) i j := by
    rw [hW] at hGeom
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hGeom ⊢
    have hu := hUnforced i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hu
    linear_combination hGeom + hu
  change n * (ScalarModel.ricci (admMetric h N V) x i.succ j.succ -
      c.gamma / 2 * (d4 φ i.succ x * d4 φ j.succ x)) =
      (traceReverse3 g B ((c.gamma / v) • (g * Dₚ * g))) i j -
        (n * c.gamma / (4 * v) * SpatialSimilarity.scalarResidual c z p r) * g i j
  rw [mul_sub, hFull, hφ i, hφ j]
  simp only [Matrix.smul_apply, smul_eq_mul, D, dyad, Matrix.of_apply]
  ring

end QG.Scalar.Geometry.ADM
