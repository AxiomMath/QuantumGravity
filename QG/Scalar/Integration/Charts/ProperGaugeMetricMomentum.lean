import QG.Scalar.Geometry.Spacetime.ADMSpatialEquation
import QG.Scalar.Geometry.Spacetime.HarmonicEinstein
import QG.Scalar.Integration.Charts.Proper
import QG.Scalar.Integration.Charts.ProperGaugeConfiguration

/-! The converse to the spatial ADM Ricci identity. -/

noncomputable section
open Filter QG.ScalarModel QG.Geometry Matrix Hamiltonian
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Integration

open QG.Scalar.Geometry.ADM

private theorem traceReverse3_injective {g B : Mat3} (hInv : B * g = 1) :
    Function.Injective (traceReverse3 g B) := by
  intro A A' h
  have htr : ∀ M : Mat3, (B * traceReverse3 g B M).trace = -(B * M).trace / 2 := by
    intro M
    have h1 : (1 : Mat3).trace = 3 := by simp
    unfold traceReverse3
    rw [Matrix.mul_sub, Matrix.mul_smul, hInv, Matrix.trace_sub, Matrix.trace_smul, h1]
    simp only [smul_eq_mul]
    ring
  have hTrace := congrArg (fun M : Mat3 => (B * M).trace) h
  change (B * traceReverse3 g B A).trace = (B * traceReverse3 g B A').trace at hTrace
  rw [htr, htr] at hTrace
  have he : (B * A).trace = (B * A').trace := by linarith
  unfold traceReverse3 at h
  rw [he] at h
  exact sub_left_injective h

/-- The spatial Einstein–scalar Ricci equation fixes the momentum time derivative
on the slice of a regular ADM chart satisfying the scalar constraint and the
Legendre relation on a neighborhood. -/
theorem admMomentum_evolution {h P : ScalarModel.Four → Mat3} {N φ : Function4}
    {V : Axis → Function4} {t : ℝ} {r : Space3} (H : RegularADM h N V (t,r))
    (c : Constants) (z : Fields) (p : Potentials)
    (hh : (fun y => h (t,y)) = z.metric c p)
    (hP : (fun y => P (t,y)) = z.momentum c p)
    (hPd : ∀ i j, DifferentiableAt ℝ (fun q => P q i j) (t,r))
    (hPs : (P (t,r)).IsSymm)
    (hK : ∀ i j : Axis, (fun q => secondForm h N V q i j) =ᶠ[𝓝 (t,r)]
      fun q => canonicalSecondForm c.gamma (h q) (P q) i j)
    (hφ : ∀ i : Axis, d4 φ i.succ (t,r) = partialD z.phi i r)
    (hC : SpatialSimilarity.scalarResidual c z p r = 0)
    (hRicci : ∀ i j : Axis, ScalarModel.ricci (admMetric h N V) (t,r) i.succ j.succ =
      (c.gamma / 2) * (d4 φ i.succ (t,r) * d4 φ j.succ (t,r)))
    (i j : Axis) :
    HasDerivAt (fun s => P (s,r) i j)
      ((Hamiltonian.generator c z p (fun y => N (t,y)) (fun a y => V a (t,y)) r).momentum i j) t := by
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
  let U : Mat3 := Matrix.of fun a b => normalD V (fun q => P q a b) x
  let T := J.trace • P x - J * P x - P x * Jᵀ
  let Factual := T - U
  let A := (c.gamma / v) • (g * Factual * g)
  let Aexpected := (c.gamma / v) • (g * F * g)
  let b := z.pi r / v
  let W := (4 * n) • (K * B * K) - (3 * n * θ) • K + (n * (θ^2 - q)) • g -
    traceReverse3 g B A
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
  have hRateP : MatVariation (P ∘ line) (T - Factual) := by
    rw [show T - Factual = U by simp [Factual]]
    intro a b
    exact normalLine_derivative (hPd a b) V
  have hVar : MatVariation (fun s => canonicalSecondForm c.gamma (h (line s)) (P (line s)))
      (Jᵀ * K + K * J + W) := by
    have ha : MatVariation (h ∘ line)
        ((2 * n) • canonicalSecondForm c.gamma ((h ∘ line) 0) ((P ∘ line) 0) +
          Jᵀ * (h ∘ line) 0 + (h ∘ line) 0 * J) := by
      simpa only [Function.comp_apply, h0] using hRateH
    have hp : MatVariation (P ∘ line)
        (J.trace • (P ∘ line) 0 - J * (P ∘ line) 0 - (P ∘ line) 0 * Jᵀ - Factual) := by
      simpa only [Function.comp_apply, h0] using hRateP
    simpa only [Function.comp_apply, h0] using canonicalSecondForm_deriv c.gamma n J Factual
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
  have hSD (i j : Axis) : normalD V (fun q => secondForm h N V q j i) x =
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
  have hcod (i j : Axis) : (∑ a, (mixedLapseCurvature h V x a a * secondForm h N V x j i -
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
  have hGeom (i j : Axis) : n * ScalarModel.ricci (admMetric h N V) x i.succ j.succ =
      (n • R - Z + W + (n * θ) • K - (2 * n) • (K * B * K)) i j := by
    have h₁ := H.ricci_spatial i j
    dsimp only at h₁
    change n * ScalarModel.ricci (admMetric h N V) x i.succ j.succ = _ at h₁
    rw [hSD, hD, hcod, H.sliceLapseHessian_eq, hh] at h₁
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      R, Z, CurvatureChange.hessian, Matrix.of_apply]
    simp only [Matrix.add_apply] at h₁
    linear_combination h₁
  have hZ : Aexpected =
      n • R - Z + ((B * Z).trace - n * (B * R).trace / 2) • g +
      n • ((2 : ℝ) • (K * B * K) - (2 * θ) • K - ((q - θ^2) / 2) • g) +
      (n * c.gamma) • ((((B * D).trace - b^2) / 4) • g - (1/2 : ℝ) • D) := by
    have hg : z.metric c p r = g := (congrFun hh r).symm
    have hp : z.momentum c p r = P x := (congrFun hP r).symm
    have hF := loweredStress c z p (fun y => N (t,y)) r (hg ▸ hpos) (hp ▸ hPs)
    simpa only [hg, hp] using hF
  have hT : (B * R).trace + θ^2 - q = (c.gamma / 2) * ((B * D).trace + b^2) := by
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
    have hC' := hC
    dsimp only [SpatialSimilarity.scalarResidual] at hC'
    rw [hRt, hDt, hg, hp, ← square] at hC'
    change c.gamma / v * square g (P x) - v / c.gamma * (B * R).trace +
        z.pi r^2 / (2 * v) + v / 2 * (B * D).trace = 0 at hC'
    rw [add_sub_assoc, hTrace']
    change _ = (c.gamma / 2) * ((B * D).trace + (z.pi r / v)^2)
    field_simp at hC' ⊢
    linear_combination -hC'
  have ht := spatialTraceReverse g B K R Z D n c.gamma b hInv hT
  dsimp only at ht
  let Wexpected := (4 * n) • (K * B * K) - (3 * n * θ) • K +
    (n * (θ^2 - q)) • g - traceReverse3 g B Aexpected
  have hR : n • R - Z + Wexpected + (n * θ) • K - (2 * n) • (K * B * K) =
      (n * c.gamma / 2) • D := by
    unfold Wexpected
    rw [hZ]
    convert ht using 1
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hA : A = Aexpected := by
    apply traceReverse3_injective hInv
    ext a b
    have ha := hGeom a b
    rw [hRicci, hφ a, hφ b] at ha
    have he := congrArg (fun M : Mat3 => M a b) hR
    change (_ + Wexpected + _ - _) a b = _ at he
    simp only [W, Wexpected, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, D, dyad, Matrix.of_apply] at ha he
    linarith only [ha, he]
  have hForce : Factual = F := by
    dsimp only [A, Aexpected] at hA
    have hScale : c.gamma / v ≠ 0 := div_ne_zero hγ hv
    have he := congrArg (fun M : Mat3 => B * ((c.gamma / v)⁻¹ • M) * B) hA
    simp only [smul_smul, inv_mul_cancel₀ hScale, one_smul, ← Matrix.mul_assoc, hInv,
      Matrix.one_mul] at he
    have hInv' : g * B = 1 := Matrix.mul_nonsing_inv _ hunit
    simpa only [Matrix.mul_assoc, hInv', Matrix.mul_one] using he
  have hNrate : U = T - F := by
    rw [← hForce]
    simp [Factual]
  have hq (a : Axis) : d4 (fun q => P q i j) a.succ x =
      entryD (z.momentum c p) a i j r := by
    rw [d4_space (hPd i j), show (fun y => P (t,y) i j) = _ from
      congrArg (fun f : Metric3 => fun y => f y i j) hP]
    rfl
  have hV (a b : Axis) : partialD (fun y => V a (t,y)) b r = d4 (V a) b.succ x :=
    (d4_space ((H.shift a).differentiableAt two_ne_zero) b).symm
  have hPx : z.momentum c p r = P x := (congrFun hP r).symm
  have ht' : d4 (fun q => P q i j) 0 x =
      (Hamiltonian.generator c z p (fun y => N (t,y)) (fun a y => V a (t,y)) r).momentum i j := by
    have hd := congrArg (fun M : Mat3 => M i j) hNrate
    change U i j = (T - F) i j at hd
    simp only [U, T, normalD, hq, Hamiltonian.generator, momentumLie, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, hV, hPx, F, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, J, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_mul] at hd ⊢
    simp only [mul_comm (P x _ _) (d4 _ _ _)] at hd ⊢
    linear_combination hd
  rw [d4_time (hPd i j)] at ht'
  have hh' : DifferentiableAt ℝ (fun s => P (s,r) i j) t := by
    have hLine : DifferentiableAt ℝ (fun s : ℝ => (s,r)) t :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact (hPd i j).comp t hLine
  exact ht' ▸ hh'.hasDerivAt

section Development

open QG.Canonical.ProperChange
open QG.Scalar.Geometry.Gauge

private theorem admInverseTime (g : Tensor) : g⁻¹ 0 0 = (spatialBlock g).det / g.det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp [Fin.succAbove_zero, spatialBlock, div_eq_mul_inv, mul_comm]

private theorem admShiftLower {g : Tensor} (h : (spatialBlock g).PosDef) :
    spatialBlock g *ᵥ shiftOf g = fun i => g 0 i.succ := by
  change spatialBlock g *ᵥ ((spatialBlock g)⁻¹ *ᵥ fun i => g 0 i.succ) = _
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'), one_mulVec]

/-- Pointwise reconstruction of a regular chart metric from its ADM coefficients. -/
theorem admAssemble_of_signature {g : Tensor} (hs : g.IsSymm)
    (hp : (spatialBlock g).PosDef) (hn : g.det < 0) :
    assemble (spatialBlock g) (lapseOf g) (shiftOf g) = g := by
  let V := shiftOf g
  let E := g 0 0 - ∑ i : Axis, g 0 i.succ * V i
  let w : Form4 := Fin.cases 1 (fun i => -V i)
  have hg (i : Axis) := congrFun (admShiftLower hp) i
  have hw : g *ᵥ w = E • Pi.single (0 : Index) 1 := by
    funext i
    simp only [mulVec, dotProduct, Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul]
    refine Fin.cases ?_ (fun a => ?_) i
    · change g 0 0 * 1 + (∑ k : Axis, g 0 k.succ * -V k) =
        E * (Pi.single (0 : Index) 1 : Form4) 0
      simp only [mul_one, mul_neg, Finset.sum_neg_distrib, Pi.single_eq_same, E,
        sub_eq_add_neg]
    · change g a.succ 0 * 1 + (∑ k : Axis, g a.succ k.succ * -V k) =
        E * (Pi.single (0 : Index) 1 : Form4) a.succ
      have hg := hg a
      change (∑ k : Axis, g a.succ k.succ * V k) = g 0 a.succ at hg
      simp only [mul_one, mul_neg, Finset.sum_neg_distrib, hg,
        hs.apply 0 a.succ, Pi.single_eq_of_ne a.succ_ne_zero, mul_zero, add_neg_cancel]
  have hh := congrArg (fun v : Form4 => g⁻¹ *ᵥ v) hw
  change g⁻¹ *ᵥ (g *ᵥ w) = g⁻¹ *ᵥ (E • Pi.single (0 : Index) 1) at hh
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn.ne),
    one_mulVec, mulVec_smul, mulVec_single_one] at hh
  have hE : E * g⁻¹ 0 0 = 1 := (congrFun hh 0).symm
  have hi : g⁻¹ 0 0 < 0 := admInverseTime g ▸ div_neg_of_pos_of_neg hp.det_pos hn
  have hN : -lapseOf g ^ 2 = E := by
    rw [lapseOf, Real.sq_sqrt (neg_nonneg.mpr (inv_lt_zero.mpr hi).le), neg_neg]
    exact (eq_inv_of_mul_eq_one_left hE).symm
  ext i j
  refine Fin.cases (fun j => ?_) (fun a j => ?_) i j
  · refine Fin.cases ?_ (fun b => ?_) j
    · change -(lapseOf g)^2 + (∑ k : Axis, ((spatialBlock g) *ᵥ V) k * V k) = _
      rw [hN, show spatialBlock g *ᵥ V = _ from admShiftLower hp]
      exact sub_add_cancel _ _
    · exact hg b
  · refine Fin.cases ?_ (fun _ => rfl) j
    exact (hg a).trans (hs.apply a.succ 0)

private theorem admTensorInv_smoothAt {g : Metric4} {x : ScalarModel.Four} {n : WithTop ℕ∞}
    (hg : ContDiffAt ℝ n g x) (hdet : IsUnit (g x).det) :
    ContDiffAt ℝ n (fun p => (g p)⁻¹) x := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  have hi := contDiffAt_ringInverse (𝕜 := ℝ) (n := n) u
  rw [hu] at hi
  simpa only [Matrix.nonsing_inv_eq_ringInverse] using hi.fun_comp x hg

theorem admDevelopment_regular {Z : Development} {O : Set ScalarModel.Four} (hO : IsOpen O)
    (hZ : RegularOn Z O) {x : ScalarModel.Four} (hx : x ∈ O) :
    RegularADM (fun p => spatialBlock (Z.1 p)) (fun p => lapseOf (Z.1 p))
      (fun a p => shiftOf (Z.1 p) a) x := by
  have hn : ∀ᶠ y in 𝓝 x, y ∈ O := hO.mem_nhds hx
  have hSig := hZ.signature x hx
  have hg (a b : Index) : ContDiffAt ℝ 2 (fun p => Z.1 p a b) x :=
    (hZ.metric a b 2).contDiffAt hn
  have hh (i j : Axis) : ContDiffAt ℝ 2 (fun p => spatialBlock (Z.1 p) i j) x := hg _ _
  have hInv := contDiffAt_metric_iff.mp (admTensorInv_smoothAt
    (contDiffAt_metric_iff.mpr hg) (isUnit_iff_ne_zero.mpr hSig.2.2.ne))
  have hSpatialInv := contDiffAt_mat3_iff.mp (mat3_inv_smooth_at (contDiffAt_mat3_iff.mpr hh)
    (isUnit_iff_ne_zero.mpr hSig.2.1.det_pos.ne'))
  have hL (p : ScalarModel.Four) (hp : p ∈ O) : (Z.1 p)⁻¹ 0 0 < 0 :=
    admInverseTime (Z.1 p) ▸ div_neg_of_pos_of_neg (hZ.signature p hp).2.1.det_pos
      (hZ.signature p hp).2.2
  refine ⟨hh, ?_, fun a => ?_, hn.mono fun p hp => ?_⟩
  · change ContDiffAt ℝ 2 (fun p => Real.sqrt (-((Z.1 p)⁻¹ 0 0)⁻¹)) x
    exact (((hInv 0 0).inv (hL x hx).ne).neg).sqrt
      (neg_pos.mpr (inv_lt_zero.mpr (hL x hx))).ne'
  · unfold shiftOf
    exact ContDiffAt.sum fun b _ => (hSpatialInv a b).mul (hg 0 b.succ)
  · exact ⟨(hZ.signature p hp).2.1, Real.sqrt_pos.mpr (neg_pos.mpr (inv_lt_zero.mpr (hL p hp)))⟩

/-- Reconstruction of the second form from the gravitational momentum density. -/
theorem admSecondForm_densitized (c : Constants) {g : Metric4} {x : ScalarModel.Four}
    (hp : (spatialBlock (g x)).PosDef) :
    canonicalSecondForm c.gamma (spatialBlock (g x)) (densitized c g x) = Kslice g x := by
  let h := spatialBlock (g x)
  let K := Kslice g x
  let T := dot3 h⁻¹ K
  let S := h⁻¹ * K * h⁻¹ - T • h⁻¹
  let v := Real.sqrt h.det
  have hInv := Matrix.mul_nonsing_inv h (isUnit_iff_ne_zero.mpr hp.det_pos.ne')
  have hInv' := Matrix.nonsing_inv_mul h (isUnit_iff_ne_zero.mpr hp.det_pos.ne')
  have hSym : h.IsSymm := Matrix.isHermitian_iff_isSymm.mp hp.1
  have hL : h * S = K * h⁻¹ - T • (1 : Mat3) := by
    simp only [S, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, hInv, Matrix.one_mul]
  have hB : h * S * h = K - T • h := by
    rw [hL, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc K, hInv',
      Matrix.mul_one]
  have hT : dot3 h S = -2 * T := by
    rw [QG.Geometry.dot3_trace, hSym.eq, hL, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_mul_comm K, Matrix.trace_one]
    have ht : (h⁻¹ * K).trace = T := by
      change _ = dot3 h⁻¹ K
      rw [QG.Geometry.dot3_trace, hSym.inv.eq]
    rw [ht]
    norm_num [Fintype.card_fin]
    ring
  have hvol : v ≠ 0 := (Real.sqrt_pos.mpr hp.det_pos).ne'
  have hγ := (QG.Geometry.gamma_pos c).ne'
  change (c.gamma / v) • (h * ((v / c.gamma) • S) * h -
    (dot3 h ((v / c.gamma) • S) / 2) • h) = K
  rw [Matrix.mul_smul, Matrix.smul_mul, hB, QG.Geometry.dot3_comm h,
    QG.Geometry.dot3_scale, QG.Geometry.dot3_comm S h, hT]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  field_simp
  ring

private theorem admSecondForm_kslice (g : Metric4) (x : ScalarModel.Four)
    (hs : (spatialBlock (g x)).IsSymm) (i j : Axis) :
    secondForm (fun p => spatialBlock (g p)) (fun p => lapseOf (g p))
      (fun a p => shiftOf (g p) a) x i j = Kslice g x i j := by
  simp only [secondForm, lapseCurvature, normalD, shiftLower, Kslice, Matrix.of_apply]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have he : (∑ k : Axis, spatialBlock (g x) k j * d4 (fun q => shiftOf (g q) k) i.succ x) =
      ∑ k : Axis, spatialBlock (g x) j k * d4 (fun q => shiftOf (g q) k) i.succ x := by
    exact Finset.sum_congr rfl fun k _ => by rw [hs.apply j k]
  rw [he]
  simp only [spatialBlock, Matrix.submatrix_apply]
  ring

private theorem admConnectionEntry_germ {g k : Metric4} {x : ScalarModel.Four}
    (hg : g =ᶠ[𝓝 x] k) (a i j : Index) :
    (fun z => connection g z a i j) =ᶠ[𝓝 x] fun z => connection k z a i j := by
  have hd (b c i : Index) :
      d4 (fun z => g z b c) i =ᶠ[𝓝 x] d4 (fun z => k z b c) i :=
    (hg.fun_comp (fun A : Tensor => A b c)).fderiv.fun_comp fun L => L (unit4 i)
  filter_upwards [hg, eventually_all.mpr fun b => eventually_all.mpr fun c =>
    eventually_all.mpr fun i => hd b c i] with z hz hdz
  simp only [connection, hz, hdz]

private theorem admRicci_germ {g k : Metric4} {x : ScalarModel.Four} (hg : g =ᶠ[𝓝 x] k) :
    ScalarModel.ricci g x = ScalarModel.ricci k x := by
  have hdΓ (a i j b : Index) :
      d4 (fun z => connection g z a i j) b x = d4 (fun z => connection k z a i j) b x :=
    ((admConnectionEntry_germ hg a i j).fderiv.fun_comp (fun L => L (unit4 b))).eq_of_nhds
  ext i j
  simp only [ScalarModel.ricci, Matrix.of_apply, riemann, (admConnectionEntry_germ hg _ _ _).eq_of_nhds, hdΓ]

/-- The covariant second form is the spatial Christoffel block with upper
time index, multiplied by the positive ADM lapse. -/
theorem admKslice_eq_lapse_connection {Z : Development} {O : Set ScalarModel.Four}
    (hO : IsOpen O) (hZ : RegularOn Z O) {x : ScalarModel.Four} (hx : x ∈ O) (i j : Axis) :
    Kslice Z.1 x i j = lapseOf (Z.1 x) * connection Z.1 x 0 i.succ j.succ := by
  let h := fun q => spatialBlock (Z.1 q)
  let N := fun q => lapseOf (Z.1 q)
  let V := fun a q => shiftOf (Z.1 q) a
  let g := admMetric h N V
  let Q := admFrame V
  have hReg : RegularADM h N V x := admDevelopment_regular hO hZ hx
  have hEq : g =ᶠ[𝓝 x] Z.1 := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact admAssemble_of_signature (hZ.signature _ hy).1 (hZ.signature _ hy).2.1
      (hZ.signature _ hy).2.2
  have hcol (q : ScalarModel.Four) (a : Index) (b : Axis) : Q q a b.succ = (Pi.single b.succ 1 : Form4) a := by
    refine Fin.cases ?_ (fun k => ?_) a
    · simp [Q, admFrame, shiftFrame, eq_comm (a := (0 : Index)), Fin.succ_ne_zero]
    · change (1 : Mat3) k b = (Pi.single b.succ 1 : Form4) k.succ
      simp [Matrix.one_apply, Pi.single_apply]
  have hrow (a : Index) : (Q x)⁻¹ 0 a = (Pi.single 0 1 : Form4) a := by
    change (shiftFrame (fun a => V a x))⁻¹ 0 a = _
    rw [shiftFrame_inv]
    refine Fin.cases ?_ (fun b => ?_) a
    · simp [shiftFrame]
    · simp [shiftFrame]
  have hQd (a b : Index) (k : Axis) : matrixD Q a x b k.succ = 0 := by
    have he : (fun q => Q q b k.succ) = fun _ => (Pi.single k.succ 1 : Form4) b :=
      funext fun q => hcol q b k
    rw [matrixD_apply, he]
    simp [d4]
  have hFrame : frameConnection g Q i.succ x 0 j.succ = connection g x 0 i.succ j.succ := by
    simp only [frameConnection, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      hcol, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, coordinateFrameConnection, Matrix.mul_apply, Matrix.add_apply, hrow, hQd,
      zero_add, mul_ite, gamma_apply, mul_one, mul_zero]
  have he := congrArg (fun M : Tensor => M 0 j.succ) (hReg.connection_germ i.succ).eq_of_nhds
  change frameConnection g Q i.succ x 0 j.succ = lapseCurvature h V x i j / (N x)^2 at he
  rw [hFrame, (admConnectionEntry_germ hEq 0 i.succ j.succ).eq_of_nhds] at he
  change _ = N x * _
  rw [he, ← admSecondForm_kslice Z.1 x
    (isHermitian_iff_isSymm.mp (hZ.signature x hx).2.1.1), secondForm]
  have hN := hReg.positive.self_of_nhds.2.ne'
  change lapseCurvature h V x i j / N x = _
  field_simp

/-- On a regular Einstein–scalar coordinate patch, the momentum density on a
time slice satisfying the scalar ADM constraint differentiates to the canonical
generator with the actual lapse and shift of the chart. -/
theorem admDevelopment_momentum_evolution (c : Constants) {Z : Development}
    {O : Set ScalarModel.Four} (hO : IsOpen O) (hZ : RegularOn Z O)
    {t : ℝ} {r : Space3} (hx : (t,r) ∈ O) (hSolve : fieldEq c Z.1 Z.2 (t,r) = 0)
    (hP : ∀ i j : Axis, DifferentiableAt ℝ (fun q => densitized c Z.1 q i j) (t,r))
    (hC : SpatialSimilarity.scalarResidual c (sliceFields c (sliceData c Z t)) slicePotentials r = 0)
    (i j : Axis) :
    HasDerivAt (fun s => densitized c Z.1 (s,r) i j)
      ((sliceGenerator c (sliceData c Z t)
        ⟨fun y => lapseOf (Z.1 (t,y)), fun a y => shiftOf (Z.1 (t,y)) a⟩).2.1 r i j) t := by
  let h := fun q => spatialBlock (Z.1 q)
  let N := fun q => lapseOf (Z.1 q)
  let V := fun a q => shiftOf (Z.1 q) a
  let P := densitized c Z.1
  let z := sliceFields c (sliceData c Z t)
  have hReg : RegularADM h N V (t,r) := admDevelopment_regular hO hZ hx
  have hPos := (hZ.signature _ hx).2.1
  have hS := hZ.signature _ hx
  have hEq : admMetric h N V =ᶠ[𝓝 (t,r)] Z.1 := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact admAssemble_of_signature (hZ.signature _ hy).1 (hZ.signature _ hy).2.1
      (hZ.signature _ hy).2.2
  have hR := (ricci_eq_scalarDyad_of_fieldEq (isUnit_iff_ne_zero.mpr hS.2.2.ne)
    hS.1 hSolve).1
  rw [← admRicci_germ hEq] at hR
  have hK (a b : Axis) : (fun q => secondForm h N V q a b) =ᶠ[𝓝 (t,r)]
      fun q => canonicalSecondForm c.gamma (h q) (P q) a b := by
    filter_upwards [hO.mem_nhds hx] with q hq
    have hp := (hZ.signature q hq).2.1
    rw [admSecondForm_kslice Z.1 q (isHermitian_iff_isSymm.mp hp.1), admSecondForm_densitized c hp]
  have hKs : (Kslice Z.1 (t,r)).IsSymm := by
    ext a b
    rw [Matrix.transpose_apply,
      ← admSecondForm_kslice Z.1 (t,r) (isHermitian_iff_isSymm.mp hPos.1) a b,
      ← admSecondForm_kslice Z.1 (t,r) (isHermitian_iff_isSymm.mp hPos.1) b a,
      secondForm, secondForm]
    rw [hReg.lapseCurvature_symm]
  have hPs : (P (t,r)).IsSymm := by
    have hh : (spatialBlock (Z.1 (t,r))).IsSymm := isHermitian_iff_isSymm.mp hPos.1
    unfold P densitized Matrix.IsSymm
    simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_nonsing_inv, show (spatialBlock (Z.1 (t,r)))ᵀ = _ from hh.eq,
      hKs.eq, Matrix.mul_assoc]
  have hφ : ∀ a : Axis, d4 Z.2 a.succ (t,r) = partialD z.phi a r :=
    fun a => d4_space (((hZ.scalar 1).contDiffAt (hO.mem_nhds hx)).differentiableAt_one) a
  exact admMomentum_evolution hReg c z slicePotentials
    (sliceFields_metric c (sliceData c Z t)).symm
    (sliceFields_momentum c (sliceData c Z t)).symm hP hPs hK hφ hC (fun a b => by
      have he := congrArg (fun M : Tensor => M a.succ b.succ) hR
      exact he) i j

/-- Actual coordinate-time evolution at the qualifying base mark of a gauge family. -/
theorem gaugeBaseMomentum_evolution {c : Constants} {Z : Development}
    {u : OpenPartialHomeomorph ScalarModel.Four ScalarModel.Four} {old new : Set ScalarModel.Four} {p : ScalarModel.Four}
    {G : ConstrainedFamily c Z u old new p} (hG : GaugeVariation G) (r : Space3) (i j : Axis) :
    let Z₀ := pullback u Z
    let t := (movedMark u p).1
    HasDerivAt (fun s => densitized c Z₀.1 (s,r) i j)
      ((sliceGenerator c (G.movedSlice 0)
        ⟨fun y => lapseOf (Z₀.1 (t,y)), fun a y => shiftOf (Z₀.1 (t,y)) a⟩).2.1 r i j) t := by
  dsimp only
  let q := ProperGauge.basePoint u p r
  have ho := ProperGauge.baseOverlap G
  have hq := ProperGauge.basePoint_mem hG r
  have hu := (G.overlap 0 G.zero_mem).1.toSmoothChange
  rw [G.base.2.1] at hu
  have hSolve := properCovariantOn hu ho q hq (ho.constrained _ (ho.maps hq))
  have hJets (a b : Axis) : ContDiffAt ℝ 1 (fun y => densitized c (pullback u Z).1 y a b) q := by
    have hx := movedDensitized_smoothAt (F := G) (q := (0,q)) G.zero_mem hq 1 a b
    have hι : ContDiffAt ℝ 1 (fun y : ScalarModel.Four => ((0 : ℝ), y)) q :=
      contDiffAt_const.prodMk contDiffAt_id
    have hc := hx.comp q hι
    change ContDiffAt ℝ 1 (fun y => densitized c (pullback (G.changes 0) (G.developments 0)).1 y a b) q at hc
    rw [G.base.1, G.base.2.1] at hc
    exact hc
  have hC := (hG.toSliceVariation.constrained.self_of_nhds r).1
  rw [G.movedSlice_zero] at hC ⊢
  exact admDevelopment_momentum_evolution c ho.newOpen ho.moved hq hSolve
    (fun a b => (hJets a b).differentiableAt_one) hC i j

private theorem admBump_exists {U : Set ScalarModel.Four} (hU : IsOpen U)
    {x : ScalarModel.Four} (hx : x ∈ U) : ∃ b : ContDiffBump x, tsupport b ⊆ U := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let b : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  exact ⟨b, b.tsupport_eq ▸ (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball⟩

private theorem admBump_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set ScalarModel.Four} (hU : IsOpen U) {x : ScalarModel.Four} {n : ℕ∞} {f : ScalarModel.Four → E}
    (hf : ContDiffOn ℝ n f U) (b : ContDiffBump x) (hb : tsupport b ⊆ U) :
    ContDiff ℝ n (fun y => b y • f y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · exact b.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hy))
  · have hs : y ∈ (tsupport b)ᶜ := fun h => hy (hb h)
    apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hs] with z hz
    have hz' : b z = 0 := Function.notMem_support.mp fun h => hz (subset_closure h)
    simp [hz']

private theorem admGamma_germ {g k : Metric4} {x : ScalarModel.Four}
    (h : g =ᶠ[𝓝 x] k) (i : Index) : gamma g i x = gamma k i x := by
  ext a b
  exact (admConnectionEntry_germ h a i b).eq_of_nhds

/-- The transformation of Christoffel symbols needs only the chart and metric
germs on the two open patches. -/
theorem admPullConnection_on {A B : Development} {O V : Set ScalarModel.Four}
    (hO : IsOpen O) (hV : IsOpen V) (hB : RegularOn B V)
    {f : ScalarModel.Four → ScalarModel.Four} {x : ScalarModel.Four} (hx : x ∈ O) (hy : f x ∈ V)
    (hf : ContDiffOn ℝ 2 f O) (hJ : IsUnit (jacobian f x).det)
    (hg : A.1 =ᶠ[𝓝 x] pullMetric f B.1) (i : Index) :
    jacobian f x * gamma A.1 i x =
      matrixD (jacobian f) i x + pullGamma f B.1 i x * jacobian f x := by
  obtain ⟨b, hb⟩ := admBump_exists hO hx
  obtain ⟨d, hd⟩ := admBump_exists hV hy
  let F : ScalarModel.Four → ScalarModel.Four := fun y => b y • f y
  let g : Metric4 := fun y => d y • B.1 y
  have hFC : ContDiff ℝ 2 F := admBump_smul hO hf b hb
  have hgC : SmoothMatrix 1 g := fun a b =>
    admBump_smul hV (hB.metric a b 1) d hd
  have hge : g =ᶠ[𝓝 (f x)] B.1 := d.eventuallyEq_one.mono fun y hy => by simp [g, hy]
  have hfe : F =ᶠ[𝓝 x] f := b.eventuallyEq_one.mono fun y hy => by simp [F, hy]
  have hgs : ∀ y, (g y)ᵀ = g y := by
    intro y
    by_cases hy : y ∈ V
    · simp only [g, Matrix.transpose_smul, (hB.signature y hy).1.eq]
    · have hz : d y = 0 := Function.notMem_support.mp (fun h => hy (hd (subset_closure h)))
      simp [g, hz]
  have hje : jacobian F =ᶠ[𝓝 x] jacobian f := hfe.fderiv.fun_comp matrixOf
  have hQ := hfe.eq_of_nhds
  have hc : Tendsto F (𝓝 x) (𝓝 (f x)) := hQ ▸ hFC.continuous.continuousAt
  have hge' : g ∘ F =ᶠ[𝓝 x] B.1 ∘ f :=
    (hge.comp_tendsto hc).trans (hfe.fun_comp B.1)
  have hpull : pullMetric F g =ᶠ[𝓝 x] A.1 := by
    apply Filter.EventuallyEq.trans _ hg.symm
    filter_upwards [hje, hge'] with y hy hgy
    change g (F y) = B.1 (f y) at hgy
    simp only [pullMetric, hy, hgy]
  have hΓ := pullMetric_connection hFC hgC hgs i x (hje.eq_of_nhds ▸ hJ)
    (by rw [hQ, hge.eq_of_nhds]; exact isUnit_iff_ne_zero.mpr (hB.signature _ hy).2.2.ne)
  have hpΓ : pullGamma F g i x = pullGamma f B.1 i x := by
    simp only [pullGamma, hje.eq_of_nhds, hQ, admGamma_germ hge]
  have hdJ : matrixD (jacobian F) i x = matrixD (jacobian f) i x := by
    ext a b
    exact ((hje.fun_comp (fun M : Tensor => M a b)).fderiv.fun_comp
      (fun L => L (unit4 i))).eq_of_nhds
  rw [hje.eq_of_nhds, admGamma_germ hpull, hdJ, hpΓ] at hΓ
  exact hΓ

private theorem admSpatialBlock_pull_identity {J g : Tensor}
    (hCol : ∀ (a : Index) (b : Axis), J a b.succ = (Pi.single b.succ 1 : Form4) a) :
    spatialBlock (Jᵀ * g * J) = spatialBlock g := by
  ext i j
  simp only [spatialBlock, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    hCol, Pi.single_apply, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem admJacobian_det_spatial_identity {J : Tensor}
    (hCol : ∀ (a : Index) (b : Axis), J a b.succ = (Pi.single b.succ 1 : Form4) a) :
    J.det = J 0 0 := by
  have hSp : J.submatrix Fin.succ Fin.succ = (1 : Mat3) := by
    ext i j
    simp [hCol, Pi.single_apply, Matrix.one_apply]
  have hrow (j : Axis) : J 0 j.succ = 0 := by simp [hCol, Fin.succ_ne_zero]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hSp, Matrix.det_one,
    mul_one, hrow, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

private theorem admLapse_pull_spatial_identity {J g : Tensor}
    (hCol : ∀ (a : Index) (b : Axis), J a b.succ = (Pi.single b.succ 1 : Form4) a)
    (hTime : 0 < J 0 0) :
    lapseOf (Jᵀ * g * J) = J 0 0 * lapseOf g := by
  rw [lapseOf, lapseOf, admInverseTime, admInverseTime, admSpatialBlock_pull_identity hCol,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, admJacobian_det_spatial_identity hCol]
  have he :
      -(((spatialBlock g).det / (J 0 0 * g.det * J 0 0))⁻¹) =
        (J 0 0)^2 * -(((spatialBlock g).det / g.det)⁻¹) := by
    simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_inv, pow_two]
    ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hTime.le]

/-- Two regular chart metrics give the same canonical momentum density on a
common parametrized spatial slice. The transition preserves the spatial columns
along the slice, has positive time derivative, and obeys connection covariance. -/
theorem admDensitized_sameSlice (c : Constants) {A B : Development} {O V : Set ScalarModel.Four}
    (hO : IsOpen O) (hV : IsOpen V) (hA : RegularOn A O) (hB : RegularOn B V)
    {f : ScalarModel.Four → ScalarModel.Four} {x : ScalarModel.Four} (hx : x ∈ O) (hy : f x ∈ V)
    (hg : A.1 x = pullMetric f B.1 x)
    (hCol : ∀ (a : Index) (b : Axis),
      jacobian f x a b.succ = (Pi.single b.succ 1 : Form4) a)
    (hTime : 0 < jacobian f x 0 0)
    (hD : ∀ i j : Axis, matrixD (jacobian f) i.succ x 0 j.succ = 0)
    (hΓ : ∀ i : Axis, jacobian f x * gamma A.1 i.succ x =
      matrixD (jacobian f) i.succ x + pullGamma f B.1 i.succ x * jacobian f x) :
    densitized c A.1 x = densitized c B.1 (f x) := by
  let J := jacobian f x
  have hMetric : A.1 x = Jᵀ * B.1 (f x) * J := hg
  have hSpace : spatialBlock (A.1 x) = spatialBlock (B.1 (f x)) := by
    rw [hMetric]
    exact admSpatialBlock_pull_identity hCol
  have hL : lapseOf (A.1 x) = J 0 0 * lapseOf (B.1 (f x)) := by
    rw [hMetric]
    exact admLapse_pull_spatial_identity hCol hTime
  have hC (i j : Axis) :
      J 0 0 * connection A.1 x 0 i.succ j.succ = connection B.1 (f x) 0 i.succ j.succ := by
    have he := congrArg (fun M : Tensor => M 0 j.succ) (hΓ i)
    change (J * gamma A.1 i.succ x) 0 j.succ =
      (matrixD (jacobian f) i.succ x + pullGamma f B.1 i.succ x * J) 0 j.succ at he
    have hrow (j : Axis) : J 0 j.succ = 0 := by simp [J, hCol, Fin.succ_ne_zero]
    have hColJ (a : Index) (b : Axis) : J a b.succ = (Pi.single b.succ 1 : Form4) a := hCol a b
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at he
    simp only [hrow, zero_mul, Finset.sum_const_zero, add_zero,
      Matrix.add_apply, hD, zero_add, Matrix.mul_apply, pullGamma, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, hCol, hColJ,
      Pi.single_apply, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, gamma_apply] at he
    exact he
  have hK : Kslice A.1 x = Kslice B.1 (f x) := by
    ext i j
    rw [admKslice_eq_lapse_connection hO hA hx, admKslice_eq_lapse_connection hV hB hy,
      hL, mul_right_comm, hC, mul_comm]
  unfold densitized
  rw [hK, hSpace]

/-- A chart transition that fixes the coordinates on a spatial slice has
identity spatial Jacobian columns and vanishing spatial derivatives of those
columns, at each point of that slice germ. -/
theorem admJacobian_sameSlice {f : ScalarModel.Four → ScalarModel.Four} {t t' : ℝ} {r : Space3}
    (hf : ContDiffAt ℝ 2 f (t,r))
    (hSlice : (fun y => f (t,y)) =ᶠ[𝓝 r] fun y => (t',y)) :
    (∀ (a : Index) (b : Axis),
      jacobian f (t,r) a b.succ = (Pi.single b.succ 1 : Form4) a) ∧
    ∀ (a : Index) (i j : Axis), matrixD (jacobian f) i.succ (t,r) a j.succ = 0 := by
  have hDiff : ∀ᶠ y : Space3 in 𝓝 r, DifferentiableAt ℝ f (t,y) := by
    have ht : Tendsto (fun y : Space3 => (t,y)) (𝓝 r) (𝓝 (t,r)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    exact ht.eventually ((hf.eventually (by simp)).mono fun _ h => h.differentiableAt two_ne_zero)
  have hCol (a : Index) (b : Axis) : (fun y => jacobian f (t,y) a b.succ) =ᶠ[𝓝 r]
      fun _ => (Pi.single b.succ 1 : Form4) a := by
    filter_upwards [hDiff, hSlice.eventuallyEq_nhds] with y hy hys
    let I := (0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)
    have hI (s : ℝ) : HasFDerivAt (fun y : Space3 => (s,y)) I y :=
      (hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)
    have he := (hy.hasFDerivAt.comp y (hI t)).fderiv
    change fderiv ℝ (fun z => f (t,z)) y = _ at he
    rw [hys.fderiv_eq, (hI t').fderiv] at he
    have hUnit : fderiv ℝ f (t,y) (unit4 b.succ) = unit4 b.succ :=
      (congrArg (fun L : Space3 →L[ℝ] ScalarModel.Four => L (axis b)) he).symm
    have hCoord : at4 (unit4 b.succ) a = (Pi.single b.succ 1 : Form4) a := by
      simpa only [matrixOf_apply, ContinuousLinearMap.id_apply, Matrix.one_apply, Pi.single_apply]
        using congrArg (fun M : Tensor => M a b.succ) matrixOf_id
    rw [jacobian, matrixOf_apply, hUnit]
    exact hCoord
  refine ⟨fun a b => (hCol a b).eq_of_nhds, fun a i j => ?_⟩
  have hFD : ContDiffAt ℝ 1 (fun q => fderiv ℝ f q (unit4 j.succ)) (t,r) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have he : DifferentiableAt ℝ (fun q => jacobian f q a j.succ) (t,r) :=
    by
      simpa only [Function.comp_def, coordinate_apply, jacobian, matrixOf_apply] using
        (coordinate a).differentiableAt.comp (t,r) hFD.differentiableAt_one
  rw [matrixD_apply, d4_space he i]
  unfold partialD
  rw [(hCol a j).fderiv_eq]
  simp

/-- A regular metric pullback by a slice-preserving chart transition with positive
time speed preserves the gravitational momentum density at that slice. -/
theorem admDensitized_sameSlice_on (c : Constants) {A B : Development}
    {O V : Set ScalarModel.Four} (hO : IsOpen O) (hV : IsOpen V) (hA : RegularOn A O)
    (hB : RegularOn B V) {f : ScalarModel.Four → ScalarModel.Four} {t t' : ℝ} {r : Space3}
    (hx : (t,r) ∈ O) (hy : f (t,r) ∈ V)
    (hf : ContDiffOn ℝ 2 f O) (hg : A.1 =ᶠ[𝓝 (t,r)] pullMetric f B.1)
    (hSlice : (fun y => f (t,y)) =ᶠ[𝓝 r] fun y => (t',y))
    (hTime : 0 < jacobian f (t,r) 0 0) :
    densitized c A.1 (t,r) = densitized c B.1 (t',r) := by
  obtain ⟨hCol, hD⟩ := admJacobian_sameSlice (hf.contDiffAt (hO.mem_nhds hx)) hSlice
  have hj : IsUnit (jacobian f (t,r)).det := isUnit_iff_ne_zero.mpr
    ((admJacobian_det_spatial_identity hCol).symm ▸ hTime.ne')
  have he := admDensitized_sameSlice c hO hV hA hB hx hy hg.eq_of_nhds hCol hTime
    (fun i j => hD 0 i j) (fun i => admPullConnection_on hO hV hB hx hy hf hj hg i.succ)
  rwa [hSlice.eq_of_nhds] at he

section Offset

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph ScalarModel.Four ScalarModel.Four}
  {old new : Set ScalarModel.Four} {p : ScalarModel.Four} (G : ConstrainedFamily c Z u old new p)

/-- Event in the varying chart at a constant-speed offset from its marked time. -/
def gaugeMomentumOffsetPoint (offset : ℝ) (q : ScalarModel.Four) : ScalarModel.Four :=
  ((movedMark (G.changes q.1) (G.marks q.1)).1 + offset * q.1, q.2)

/-- Offset surface expressed in the original development. -/
def gaugeMomentumOffsetOriginal (offset : ℝ) (q : ScalarModel.Four) : ScalarModel.Four :=
  G.changes q.1 (gaugeMomentumOffsetPoint G offset q)

/-- Coordinate change from the offset spacetime into the chart frozen at (a). -/
def gaugeMomentumOffsetRelative (offset a : ℝ) (q : ScalarModel.Four) : ScalarModel.Four :=
  (G.changes a).symm (gaugeMomentumOffsetOriginal G offset q)

private theorem gaugeMomentumOffsetPoint_smooth (offset : ℝ) {q : ScalarModel.Four}
    (hq : q.1 ∈ G.domain) (n : ℕ) : ContDiffAt ℝ n (gaugeMomentumOffsetPoint G offset) q := by
  unfold gaugeMomentumOffsetPoint
  exact ((((movedMark_smoothAt hq n).fst).comp q contDiffAt_fst).add
    (contDiffAt_const.mul contDiffAt_fst)).prodMk contDiffAt_snd

private theorem gaugeMomentumOffsetOriginal_smooth (offset : ℝ) {q : ScalarModel.Four}
    (hq : q.1 ∈ G.domain) (hIn : gaugeMomentumOffsetPoint G offset q ∈ new) (n : ℕ) :
    ContDiffAt ℝ n (gaugeMomentumOffsetOriginal G offset) q := by
  have ho := (G.overlap q.1 hq).2
  have hPair : (q.1, gaugeMomentumOffsetPoint G offset q) ∈ G.domain ×ˢ new := ⟨hq,hIn⟩
  exact ((G.changeSmooth n).contDiffAt ((G.domainOpen.prod ho.newOpen).mem_nhds hPair)).comp q
    (contDiffAt_fst.prodMk (gaugeMomentumOffsetPoint_smooth G offset hq n))

private theorem gaugeMomentumOffsetRelative_smooth (offset : ℝ) {a : ℝ} {q : ScalarModel.Four}
    (ha : a ∈ G.domain) (hq : q.1 ∈ G.domain)
    (hIn : gaugeMomentumOffsetPoint G offset q ∈ new) (n : ℕ) :
    ContDiffAt ℝ n (fun y : ℝ × ScalarModel.Four => gaugeMomentumOffsetRelative G offset y.1 y.2) (a,q) := by
  have ho := (G.overlap q.1 hq).2
  have hPair : (a, gaugeMomentumOffsetOriginal G offset q) ∈ G.domain ×ˢ old := ⟨ha,ho.maps hIn⟩
  have hComp : ContDiffAt ℝ n (fun y : ℝ × ScalarModel.Four => (y.1, gaugeMomentumOffsetOriginal G offset y.2))
      (a,q) := contDiffAt_fst.prodMk
    ((gaugeMomentumOffsetOriginal_smooth G offset hq hIn n).comp (a,q) contDiffAt_snd)
  exact ((G.inverseSmooth n).contDiffAt ((G.domainOpen.prod ho.oldOpen).mem_nhds hPair)).comp
    (a,q) hComp

private theorem gaugeMomentumOffsetRelative_fixed (offset : ℝ) {q : ScalarModel.Four}
    (hq : q.1 ∈ G.domain) (hIn : gaugeMomentumOffsetPoint G offset q ∈ new) (n : ℕ) :
    ContDiffAt ℝ n (gaugeMomentumOffsetRelative G offset q.1) q := by
  have hc := (gaugeMomentumOffsetRelative_smooth G offset hq hq hIn n).comp q
    (contDiffAt_const.prodMk contDiffAt_id :
      ContDiffAt ℝ n (fun y : ScalarModel.Four => (q.1,y)) q)
  exact hc

private theorem gaugeMomentumOffsetRelative_slice (offset : ℝ) {q : ScalarModel.Four}
    (hq : q.1 ∈ G.domain) (hIn : gaugeMomentumOffsetPoint G offset q ∈ new) :
    (fun y => gaugeMomentumOffsetRelative G offset q.1 (q.1,y)) =ᶠ[𝓝 q.2]
      fun y => ((gaugeMomentumOffsetPoint G offset q).1, y) := by
  let ψ := gaugeMomentumOffsetPoint G offset
  have ho := (G.overlap q.1 hq).2
  have hc : Continuous (fun y : Space3 => ((ψ q).1,y)) := continuous_const.prodMk continuous_id
  have hIn' : ∀ᶠ y in 𝓝 q.2, ((ψ q).1,y) ∈ new :=
    hc.continuousAt.eventually (ho.newOpen.mem_nhds hIn)
  filter_upwards [hIn'] with y hy
  change (G.changes q.1).symm (G.changes q.1 ((ψ q).1,y)) = _
  exact (G.changes q.1).left_inv (ho.newSubset hy)

private theorem gaugeMomentumOffset_point_mem {G : ConstrainedFamily c Z u old new p}
    (hG : GaugeVariation G) (offset : ℝ) (r : Space3) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), r), q.1 ∈ G.domain ∧ gaugeMomentumOffsetPoint G offset q ∈ new := by
  have h0 : gaugeMomentumOffsetPoint G offset (0,r) = ProperGauge.basePoint u p r := by
    simp [gaugeMomentumOffsetPoint, ProperGauge.basePoint, G.base.2.1, G.base.2.2]
  have hc := (gaugeMomentumOffsetPoint_smooth G offset (q := (0,r)) G.zero_mem 1).continuousAt
  have hIn : gaugeMomentumOffsetPoint G offset (0,r) ∈ new :=
    h0 ▸ ProperGauge.basePoint_mem hG r
  exact (continuous_fst.continuousAt.eventually (G.domainOpen.mem_nhds G.zero_mem)).and
    (hc.eventually ((ProperGauge.baseOverlap G).newOpen.mem_nhds hIn))

/-- Positive time speed of the transition to the frozen chart propagates to the
nearby offset slices by joint smoothness. -/
theorem gaugeMomentumOffset_time_eventually {G : ConstrainedFamily c Z u old new p}
    (hG : GaugeVariation G) (offset : ℝ) (r : Space3)
    (hTime : 0 < jacobian (gaugeMomentumOffsetRelative G offset 0) (0,r) 0 0) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), r),
      0 < jacobian (gaugeMomentumOffsetRelative G offset q.1) q 0 0 := by
  let F : ℝ × ScalarModel.Four → ScalarModel.Four := fun y => gaugeMomentumOffsetRelative G offset y.1 y.2
  let q₀ : ScalarModel.Four := (0,r)
  have hMem := gaugeMomentumOffset_point_mem hG offset r
  have hIn := hMem.self_of_nhds.2
  have hF : ContDiffAt ℝ 1 F (0,q₀) :=
    gaugeMomentumOffsetRelative_smooth G offset G.zero_mem G.zero_mem hIn 1
  let e : ℝ × ScalarModel.Four := (0,unit4 0)
  let s : ScalarModel.Four → ℝ := fun q => coordinate 0 (fderiv ℝ F (q.1,q) e)
  have hs : ContinuousAt s q₀ := by
    let I : ScalarModel.Four → ℝ × ScalarModel.Four := fun q => (q.1,q)
    have hI : ContinuousAt I q₀ := continuous_fst.continuousAt.prodMk continuousAt_id
    have hs₁ : ContinuousAt (fun z => fderiv ℝ F z e) (I q₀) :=
      ((hF.fderiv_right (m := 0) (by norm_num)).continuousAt).clm_apply continuousAt_const
    exact (coordinate 0).continuous.continuousAt.comp (hs₁.comp hI)
  have he : (fun q => jacobian (gaugeMomentumOffsetRelative G offset q.1) q 0 0) =ᶠ[𝓝 q₀] s := by
    have hh : ∀ᶠ q in 𝓝 q₀, DifferentiableAt ℝ F (q.1,q) :=
      (continuous_fst.prodMk continuous_id).continuousAt.eventually
        ((hF.eventually (by simp)).mono fun _ hp => hp.differentiableAt_one)
    filter_upwards [hh] with q hq
    let I := (0 : ScalarModel.Four →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ScalarModel.Four)
    have hi : HasFDerivAt (fun y : ScalarModel.Four => (q.1,y)) I q :=
      (hasFDerivAt_const q.1 q).prodMk (hasFDerivAt_id q)
    have h := (hq.hasFDerivAt.comp q hi).fderiv
    change fderiv ℝ (gaugeMomentumOffsetRelative G offset q.1) q = _ at h
    rw [jacobian, matrixOf_apply, h]
    rfl
  have hs0 : 0 < s q₀ := he.eq_of_nhds ▸ hTime
  exact (hs.eventually (eventually_gt_nhds hs0)).congr (he.symm.mono fun _ hy => by rw [hy])

private theorem gaugeMomentumOffset_metric_germ (offset : ℝ) {q : ScalarModel.Four}
    (hq : q.1 ∈ G.domain) (hIn : gaugeMomentumOffsetPoint G offset q ∈ new) :
    pullMetric (gaugeMomentumOffsetOriginal G offset) Z.1 =ᶠ[𝓝 q]
      pullMetric (gaugeMomentumOffsetRelative G offset q.1) (pullback (G.changes q.1) Z).1 := by
  let a := q.1
  let U : ScalarModel.Four → ScalarModel.Four := G.changes a
  let f := gaugeMomentumOffsetRelative G offset a
  let F := gaugeMomentumOffsetOriginal G offset
  have ho := (G.overlap a hq).2
  have hUs := (G.overlap a hq).1.toSmoothChange
  have hF : ContDiffAt ℝ 1 F q := gaugeMomentumOffsetOriginal_smooth G offset hq hIn 1
  have hf : ContDiffAt ℝ 1 f q := gaugeMomentumOffsetRelative_fixed G offset hq hIn 1
  have hVal : f q = gaugeMomentumOffsetPoint G offset q :=
    (G.changes a).left_inv (ho.newSubset hIn)
  have hFmem : ∀ᶠ y in 𝓝 q, F y ∈ old :=
    hF.continuousAt.eventually (ho.oldOpen.mem_nhds (ho.maps hIn))
  have hfmem : ∀ᶠ y in 𝓝 q, f y ∈ new :=
    hf.continuousAt.eventually (ho.newOpen.mem_nhds (hVal ▸ hIn))
  have he : U ∘ f =ᶠ[𝓝 q] F := hFmem.mono fun _ hy =>
    (G.changes a).right_inv (ho.oldSubset hy)
  have hDiff : ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun _ hy => hy.differentiableAt_one
  have hJ : (fun y => jacobian U (f y) * jacobian f y) =ᶠ[𝓝 q] jacobian F := by
    filter_upwards [he.fderiv (𝕜 := ℝ), hfmem, hDiff] with y hdy hym hy
    have hU : DifferentiableAt ℝ U (f y) :=
      ((hUs.smooth 1).contDiffAt ((G.changes a).open_source.mem_nhds (ho.newSubset hym))).differentiableAt_one
    rw [jacobian, jacobian, jacobian, ← matrixOf_comp, ← fderiv_comp y hU hy, hdy]
  have hPull : (pullback (G.changes a) Z).1 = pullMetric U Z.1 :=
    funext fun y => (pullMetric_eq U Z.1 y).symm
  rw [hPull]
  filter_upwards [he, hJ] with y hy hJy
  change U (f y) = F y at hy
  change pullMetric F Z.1 y = pullMetric f (pullMetric U Z.1) y
  unfold pullMetric
  rw [← hJy, ← hy, Matrix.transpose_mul]
  noncomm_ring

/-- The offset chart may be pulled back from the base moved chart or directly
from the original development. Both procedures give the same metric germ. -/
theorem gaugeMomentumOffset_base_metric {G : ConstrainedFamily c Z u old new p}
    (hG : GaugeVariation G) (offset : ℝ) (r : Space3) :
    pullMetric (gaugeMomentumOffsetRelative G offset 0) (pullback u Z).1 =ᶠ[𝓝 ((0 : ℝ),r)]
      pullMetric (gaugeMomentumOffsetOriginal G offset) Z.1 := by
  have hMem := (gaugeMomentumOffset_point_mem hG offset r).self_of_nhds
  simpa only [G.base.2.1] using (gaugeMomentumOffset_metric_germ G offset hMem.1 hMem.2).symm

/-- Along the offset chart, the momentum is the actual varying-chart ADM
momentum evaluated at the time offset. This is a spacetime germ and includes
spatial variations as well as the parameter derivative along a fixed point. -/
theorem gaugeMomentumOffset_densitized {G : ConstrainedFamily c Z u old new p}
    (hG : GaugeVariation G) (offset : ℝ) (r : Space3)
    {A : Development} {O : Set ScalarModel.Four} (hO : IsOpen O) (hA : RegularOn A O)
    (hIn : ((0 : ℝ),r) ∈ O)
    (hAmetric : A.1 =ᶠ[𝓝 ((0 : ℝ),r)] pullMetric (gaugeMomentumOffsetOriginal G offset) Z.1)
    (hTime : 0 < jacobian (gaugeMomentumOffsetRelative G offset 0) (0,r) 0 0) :
    (fun q => densitized c A.1 q) =ᶠ[𝓝 ((0 : ℝ),r)] fun q =>
      densitized c (pullback (G.changes q.1) (G.developments q.1)).1 (gaugeMomentumOffsetPoint G offset q) := by
  have hfirst : Tendsto (fun q : ScalarModel.Four => q.1) (𝓝 ((0 : ℝ),r)) (𝓝 (0 : ℝ)) :=
    continuous_fst.continuousAt
  have hFixed : ∀ᶠ q : ScalarModel.Four in 𝓝 ((0 : ℝ),r), G.developments q.1 = Z :=
    hfirst.eventually (hG.fixed.mono fun _ h => h.1)
  filter_upwards [hO.mem_nhds hIn, hAmetric.eventuallyEq_nhds,
    gaugeMomentumOffset_point_mem hG offset r, gaugeMomentumOffset_time_eventually hG offset r hTime,
    hFixed] with q hqA hg hqG hqt hFix
  let a := q.1
  let B := pullback (G.changes a) Z
  let f := gaugeMomentumOffsetRelative G offset a
  have ho := (G.overlap a hqG.1).2
  have hRegB : RegularOn B new := by
    change G.developments a = Z at hFix
    simpa only [hFix] using ho.moved
  have hf : ContDiffAt ℝ 2 f q := gaugeMomentumOffsetRelative_fixed G offset hqG.1 hqG.2 2
  have hfg : A.1 =ᶠ[𝓝 q] pullMetric f B.1 := hg.trans
    (gaugeMomentumOffset_metric_germ G offset hqG.1 hqG.2)
  have hSlice := gaugeMomentumOffsetRelative_slice G offset hqG.1 hqG.2
  have hY : f q ∈ new := by
    have he : f q = gaugeMomentumOffsetPoint G offset q := hSlice.eq_of_nhds
    rw [he]
    exact hqG.2
  obtain ⟨V, hV, hfOn⟩ := hf.contDiffOn (le_refl 2) (by simp)
  obtain ⟨U, hUV, hU, hqU⟩ := mem_nhds_iff.mp hV
  have hA' : RegularOn A (O ∩ U) :=
    ⟨fun i j n => (hA.metric i j n).mono Set.inter_subset_left,
      fun n => (hA.scalar n).mono Set.inter_subset_left, fun x hx => hA.signature x hx.1⟩
  rw [hFix]
  exact admDensitized_sameSlice_on c (hO.inter hU) ho.newOpen hA' hRegB ⟨hqA,hqU⟩ hY
    (hfOn.mono (Set.inter_subset_right.trans hUV)) hfg hSlice hqt

/-- The offset-chart momentum is smooth with every finite order of joint
spacetime derivatives supplied by the actual varying-chart family. -/
theorem gaugeMomentumOffset_densitized_smoothAt
    {G : ConstrainedFamily c Z u old new p} (hG : GaugeVariation G) (offset : ℝ) (r : Space3)
    {A : Development} {O : Set ScalarModel.Four} (hO : IsOpen O) (hA : RegularOn A O)
    (hIn : ((0 : ℝ),r) ∈ O)
    (hAmetric : A.1 =ᶠ[𝓝 ((0 : ℝ),r)] pullMetric (gaugeMomentumOffsetOriginal G offset) Z.1)
    (hTime : 0 < jacobian (gaugeMomentumOffsetRelative G offset 0) (0,r) 0 0)
    (n : ℕ) (i j : Axis) :
    ContDiffAt ℝ n (fun q => densitized c A.1 q i j) (0,r) := by
  let I : ScalarModel.Four → ℝ × ScalarModel.Four := fun q => (q.1, gaugeMomentumOffsetPoint G offset q)
  have hMem := (gaugeMomentumOffset_point_mem hG offset r).self_of_nhds
  have hI : ContDiffAt ℝ n I (0,r) :=
    contDiffAt_fst.prodMk (gaugeMomentumOffsetPoint_smooth G offset hMem.1 n)
  have hSmooth := movedDensitized_smoothAt (F := G) (q := I (0,r)) hMem.1 hMem.2 n i j
  exact (hSmooth.comp (0,r) hI).congr_of_eventuallyEq
    ((gaugeMomentumOffset_densitized hG offset r hO hA hIn hAmetric hTime).fun_comp
      (fun M : Mat3 => M i j))

/-- Along the initial offset slice the momentum agrees with the base moved
slice as a spatial germ, which suffices to evaluate the local constraints and generator. -/
theorem gaugeMomentumOffset_momentum_slice_zero
    {G : ConstrainedFamily c Z u old new p} (hG : GaugeVariation G) (offset : ℝ) (r : Space3)
    {A : Development} {O : Set ScalarModel.Four} (hO : IsOpen O) (hA : RegularOn A O)
    (hIn : ((0 : ℝ),r) ∈ O)
    (hAmetric : A.1 =ᶠ[𝓝 ((0 : ℝ),r)] pullMetric (gaugeMomentumOffsetOriginal G offset) Z.1)
    (hTime : 0 < jacobian (gaugeMomentumOffsetRelative G offset 0) (0,r) 0 0) :
    (fun y => densitized c A.1 (0,y)) =ᶠ[𝓝 r] (G.movedSlice 0).2.1 := by
  have ht : Tendsto (fun y : Space3 => ((0 : ℝ),y)) (𝓝 r) (𝓝 ((0 : ℝ),r)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have he := ht.eventually (gaugeMomentumOffset_densitized hG offset r hO hA hIn hAmetric hTime)
  filter_upwards [he] with y h
  have hZero : gaugeMomentumOffsetPoint G offset (0,y) =
      ((movedMark (G.changes 0) (G.marks 0)).1, y) := by simp [gaugeMomentumOffsetPoint]
  change densitized c A.1 (0,y) = _
  rw [h, hZero]
  rfl

end Offset

end Development
end QG.Scalar.Integration
