import QG.Scalar.Geometry.Spacetime.ADMLoweredForce

/-! Differentiation of the Legendre relation along the lapse-scaled normal. -/

noncomputable section
open Filter QG.ScalarModel QG.Geometry Matrix
open scoped Classical Topology Matrix

namespace QG.Scalar.Geometry.ADM

private theorem variation_trace {A : ℝ → Mat3} {F : Mat3} (h : MatVariation A F) :
    HasDerivAt (fun s => (A s).trace) F.trace 0 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact HasDerivAt.fun_sum fun i _ => h i i

private theorem variation_smul {A : ℝ → Mat3} {F : Mat3} {b : ℝ → ℝ} {u : ℝ}
    (h : MatVariation A F) (hb : HasDerivAt b u 0) :
    MatVariation (fun s => b s • A s) (u • A 0 + b 0 • F) := by
  intro i j
  change HasDerivAt (b * fun t => A t i j) (u * A 0 i j + b 0 * F i j) 0
  simpa only [add_comm] using hb.mul (h i j)

theorem canonicalSecondForm_deriv {h P : ℝ → Mat3} (γ N : ℝ) (J F : Mat3)
    (hp : ∀ᶠ s in 𝓝 0, (h s).PosDef)
    (hh : MatVariation h
      ((2 * N) • canonicalSecondForm γ (h 0) (P 0) + Jᵀ * h 0 + h 0 * J))
    (hP : MatVariation P (J.trace • P 0 - J * P 0 - P 0 * Jᵀ - F)) :
    let H := h 0
    let B := H⁻¹
    let a := γ / Real.sqrt H.det
    let K := canonicalSecondForm γ H (P 0)
    let θ := (B * K).trace
    let q := (B * (K * B * K)).trace
    let A := a • (H * F * H)
    MatVariation (fun s => canonicalSecondForm γ (h s) (P s))
      (Jᵀ * K + K * J + ((4 * N) • (K * B * K) - (3 * N * θ) • K +
        (N * (θ^2 - q)) • H - traceReverse3 H B A)) := by
  let H := h 0
  let B := H⁻¹
  let K := canonicalSecondForm γ H (P 0)
  let θ := (B * K).trace
  let q := (B * (K * B * K)).trace
  let v := fun s => Real.sqrt (h s).det
  let a := fun s => γ / v s
  let Q := fun s => h s * P s * h s
  let S := fun s => a s • Q s
  let A := a 0 • (H * F * H)
  let U := (2 * N) • K + Jᵀ * H + H * J
  let W := J.trace • P 0 - J * P 0 - P 0 * Jᵀ - F
  let α := N * θ + J.trace
  let DS := (2 * N) • (K * B * S 0 + S 0 * B * K) - (N * θ) • S 0 - A
  have hpos := hp.self_of_nhds
  have hu : IsUnit H.det := isUnit_iff_ne_zero.mpr hpos.det_pos.ne'
  have hHB : H * B = 1 := Matrix.mul_nonsing_inv _ hu
  have hBH : B * H = 1 := Matrix.nonsing_inv_mul _ hu
  have hsym : H.IsSymm := isHermitian_iff_isSymm.mp hpos.1
  have hv : v 0 ≠ 0 := (Real.sqrt_pos.mpr hpos.det_pos).ne'
  have hV : HasDerivAt v (v 0 * α) 0 := by
    have hv' := hh.volume hsym hpos.det_pos
    change HasDerivAt v (v 0 * (dot3 B U / 2)) 0 at hv'
    convert hv' using 1
    have htr : (B * (Jᵀ * H)).trace = J.trace := calc
      _ = ((B * Jᵀ) * H).trace := by rw [Matrix.mul_assoc]
      _ = (Jᵀ).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hHB, Matrix.one_mul]
      _ = _ := Matrix.trace_transpose _
    rw [dot3_trace, hsym.inv.eq]
    change v 0 * α = v 0 * ((B * U).trace / 2)
    simp only [U, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, htr, ← Matrix.mul_assoc B H J, hBH, Matrix.one_mul]
    dsimp [α, θ]
    ring
  have ha : HasDerivAt a (-(a 0 * α)) 0 := by
    have hd := (hasDerivAt_const (0 : ℝ) γ).div hV hv
    convert hd using 1
    change -(γ / v 0 * α) = (0 * v 0 - γ * (v 0 * α)) / (v 0)^2
    field_simp
    ring
  have hS : S 0 = K - θ • H := normalizedMomentum_secondForm hpos γ
  have hRaw : ((U * P 0 + H * W) * H + (H * P 0) * U) =
      Jᵀ * Q 0 + Q 0 * J +
        (2 * N) • (K * P 0 * H + H * P 0 * K) + J.trace • Q 0 - H * F * H := by
    simp only [U, W, Q, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, smul_add]
    abel
  have hCross : a 0 • (K * P 0 * H + H * P 0 * K) = K * B * S 0 + S 0 * B * K := by
    simp only [S, Matrix.smul_mul, Matrix.mul_smul, smul_add]
    have hL : K * B * Q 0 = K * P 0 * H := by
      change K * B * (H * P 0 * H) = _
      calc
        _ = K * (B * H) * P 0 * H := by noncomm_ring
        _ = _ := by rw [hBH, Matrix.mul_one]
    have hR : Q 0 * B * K = H * P 0 * K := by
      change H * P 0 * H * B * K = _
      calc
        _ = H * P 0 * (H * B) * K := by noncomm_ring
        _ = _ := by rw [hHB, Matrix.mul_one]
    rw [hL, hR]
  have hSr : MatVariation S (Jᵀ * S 0 + S 0 * J + DS) := by
    have hD := variation_smul ((hh.mul hP).mul hh) ha
    change MatVariation S ((-(a 0 * α)) • Q 0 + a 0 •
      ((U * P 0 + H * W) * H + (H * P 0) * U)) at hD
    convert hD using 1
    rw [hRaw, smul_sub, smul_add, smul_add, smul_add]
    have hs : a 0 • ((2 * N) • (K * P 0 * H + H * P 0 * K)) =
        (2 * N) • (K * B * S 0 + S 0 * B * K) := by
      rw [smul_comm (a 0), hCross]
    rw [hs]
    simp only [DS, A, S, Matrix.mul_smul, Matrix.smul_mul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, α]
    ring
  let β := fun s => ((h s)⁻¹ * S s).trace
  have hβ0 : β 0 = -2 * θ := by
    have h1 : (1 : Mat3).trace = 3 := by simp
    simp only [β, hS, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul]
    change θ - θ * (B * H).trace = _
    rw [hBH, h1]
    ring
  have hβ : HasDerivAt β ((B * DS).trace - (2 * N) * (B * (K * B * S 0)).trace) 0 := by
    have hD := variation_trace ((hh.inv hpos.det_pos).mul hSr)
    change HasDerivAt β ((-(B * U * B) * S 0 +
      B * (Jᵀ * S 0 + S 0 * J + DS)).trace) 0 at hD
    convert hD using 1
    have hF : B * U * B = (2 * N) • (B * K * B) + B * Jᵀ + J * B := by
      simp only [U, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [← Matrix.mul_assoc B Jᵀ H, Matrix.mul_assoc (B * Jᵀ) H B, hHB, Matrix.mul_one]
      rw [← Matrix.mul_assoc B H J, hBH, Matrix.one_mul]
    rw [hF]
    simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B (S 0) J, Matrix.trace_mul_comm (B * S 0) J]
    ring
  have hk (s : ℝ) (hs : (h s).PosDef) :
      canonicalSecondForm γ (h s) (P s) = S s - (β s / 2) • h s := by
    have hh := normalizedMomentum_secondForm (P := P s) hs γ
    change S s = canonicalSecondForm γ (h s) (P s) -
      (((h s)⁻¹ * canonicalSecondForm γ (h s) (P s)).trace) • h s at hh
    have hI : (1 : Mat3).trace = 3 := by simp
    have hInv := Matrix.nonsing_inv_mul (h s) (isUnit_iff_ne_zero.mpr hs.det_pos.ne')
    have hβs : β s = -2 * (((h s)⁻¹ * canonicalSecondForm γ (h s) (P s)).trace) := by
      unfold β
      rw [hh, Matrix.mul_sub, Matrix.mul_smul, hInv, Matrix.trace_sub, Matrix.trace_smul, hI]
      simp only [smul_eq_mul]
      ring
    rw [hβs, hh]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  change MatVariation (fun s => canonicalSecondForm γ (h s) (P s))
    (Jᵀ * K + K * J + ((4 * N) • (K * B * K) - (3 * N * θ) • K +
      (N * (θ^2 - q)) • H - traceReverse3 H B A))
  intro i j
  have hd := (hSr i j).sub (variation_smul hh (hβ.div_const 2) i j)
  have he := hp.mono fun s hs => congrArg (fun B : Mat3 => B i j) (hk s hs)
  have hd' := hd.congr_of_eventuallyEq he
  convert hd' using 1
  have hR := secondFormRate_of_normalizedMomentum H B K (S 0) A N hBH hHB hS
  change DS - (((B * DS).trace - (2 * N) * (B * (K * B * S 0)).trace) / 2) • H -
      (N * (B * S 0).trace) • K =
      (4 * N) • (K * B * K) - (3 * N * θ) • K + (N * (θ^2 - q)) • H -
        traceReverse3 H B A at hR
  change (Jᵀ * K + K * J + ((4 * N) • (K * B * K) - (3 * N * θ) • K +
    (N * (θ^2 - q)) • H - traceReverse3 H B A)) i j =
    (Jᵀ * S 0 + S 0 * J + DS) i j -
      ((((B * DS).trace - (2 * N) * (B * (K * B * S 0)).trace) / 2) • H +
        (β 0 / 2) • U) i j
  rw [← hR, hβ0]
  have hθ : (B * S 0).trace = -2 * θ := hβ0
  rw [hθ]
  simp only [U, hS, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end QG.Scalar.Geometry.ADM
