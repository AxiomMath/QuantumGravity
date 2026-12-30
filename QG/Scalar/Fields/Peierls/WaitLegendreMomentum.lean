import QG.Scalar.Fields.Peierls.WaitEulerParameterJets
import QG.Scalar.Geometry.Spacetime.ADMLegendre

/-! Invert the Legendre relation on smooth ADM parameter families. -/

noncomputable section

open Filter Matrix Set
open scoped Classical ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

open QG.ScalarModel QG.Geometry

/-- The momentum density obtained from the second fundamental form. -/
def legendreMomentum (γ : ℝ) (h K : Mat3) : Mat3 :=
  (Real.sqrt h.det / γ) • (h⁻¹ * K * h⁻¹ - ((h⁻¹ * K).trace) • h⁻¹)

theorem legendreMomentum_canonicalSecondForm (γ : ℝ) (h P : Mat3)
    (hγ : γ ≠ 0) (hh : h.PosDef) :
    legendreMomentum γ h (canonicalSecondForm γ h P) = P := by
  let B := h⁻¹
  let v := Real.sqrt h.det
  have hv : v ≠ 0 := (Real.sqrt_pos.mpr hh.det_pos).ne'
  have hu : IsUnit h.det := isUnit_iff_ne_zero.mpr hh.det_pos.ne'
  have hIB : h * B = 1 := Matrix.mul_nonsing_inv _ hu
  have htr : dot3 h P = (P * h).trace := by
    rw [dot3_trace, (isHermitian_iff_isSymm.mp hh.1).eq, Matrix.trace_mul_comm]
  have hhalf : (P * h - (dot3 h P / 2) • (1 : Mat3)).trace = -(dot3 h P / 2) := by
    simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul]
    rw [← htr]
    ring
  unfold legendreMomentum
  rw [canonicalSecondForm_mixed γ hh]
  change (v / γ) • (((γ / v) • (P * h - (dot3 h P / 2) • (1 : Mat3))) * B -
    ((((γ / v) • (P * h - (dot3 h P / 2) • (1 : Mat3))).trace)) • B) = P
  rw [Matrix.trace_smul, hhalf, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_assoc P h B, hIB, Matrix.mul_one, smul_eq_mul, ← smul_smul (γ / v), ← smul_sub,
    smul_smul, show v / γ * (γ / v) = 1 by field_simp, one_smul, neg_smul]
  abel

theorem canonicalSecondForm_legendreMomentum (γ : ℝ) (h K : Mat3)
    (hγ : γ ≠ 0) (hh : h.PosDef) :
    canonicalSecondForm γ h (legendreMomentum γ h K) = K := by
  let B := h⁻¹
  let θ := (B * K).trace
  let v := Real.sqrt h.det
  have hv : v ≠ 0 := (Real.sqrt_pos.mpr hh.det_pos).ne'
  have hu : IsUnit h.det := isUnit_iff_ne_zero.mpr hh.det_pos.ne'
  have hIB : h * B = 1 := Matrix.mul_nonsing_inv _ hu
  have hBI : B * h = 1 := Matrix.nonsing_inv_mul _ hu
  have hMul : h * (B * K * B - θ • B) = K * B - θ • (1 : Mat3) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, hIB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hIB, one_mul]
  have hTrace : dot3 h (legendreMomentum γ h K) = (v / γ) * (-2 * θ) := by
    rw [dot3_trace, (isHermitian_iff_isSymm.mp hh.1).eq]
    change (h * ((v / γ) • (B * K * B - θ • B))).trace = _
    rw [Matrix.mul_smul, hMul, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm K B]
    simp only [Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, θ]
    ring
  unfold canonicalSecondForm
  rw [hTrace]
  change (γ / v) • (h * ((v / γ) • (B * K * B - θ • B)) * h -
    ((v / γ) * (-2 * θ) / 2) • h) = K
  rw [Matrix.mul_smul, hMul, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_assoc K B h,
    hBI, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
  rw [show (v / γ) * (-2 * θ) / 2 = (v / γ) * (-θ) by ring, ← smul_smul, ← smul_sub,
    smul_smul, show γ / v * (v / γ) = 1 by field_simp, one_smul, neg_smul]
  abel

end QG.Scalar.Geometry.ADM

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Scalar.Geometry.ADM
open private det coordinate mul sum sub div_const from QG.Scalar.Fields.Peierls.WaitEulerParameterJets

private theorem sameTangent_congr {O : Set (ℝ × ScalarModel.Four)} (hO : IsOpen O)
    {F G F' G' : ℝ × ScalarModel.Four → ℝ} (h : SameParameterTangent O F G)
    (hF : EqOn F' F O) (hG : EqOn G' G O) : SameParameterTangent O F' G' := by
  refine ⟨h.left.congr hF, h.right.congr hG, fun q hq => ?_, fun q hq => ?_⟩
  · rw [hF hq, hG hq, h.base q hq]
  · obtain ⟨d, hL, hR⟩ := h.rate q hq
    have he : ∀ᶠ s : ℝ in 𝓝 0, (s,q) ∈ O :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually (hO.mem_nhds hq)
    exact ⟨d, hL.congr_of_eventuallyEq (he.mono fun s hs => hF hs),
      hR.congr_of_eventuallyEq (he.mono fun s hs => hG hs)⟩

/-- The metric is shared by the two families, so every coefficient of
the inverse Legendre map is the same smooth function of the parameter. -/
private theorem sameTangent_legendreMomentum {O : Set (ℝ × ScalarModel.Four)} (hO : IsOpen O)
    (γ : ℝ) {h K L : ℝ × ScalarModel.Four → Mat3}
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun z => h z i j) O)
    (hp : ∀ z ∈ O, (h z).PosDef)
    (hKL : ∀ i j, SameParameterTangent O (fun z => K z i j) (fun z => L z i j))
    (i j : Axis) :
    SameParameterTangent O (fun z => legendreMomentum γ (h z) (K z) i j)
      (fun z => legendreMomentum γ (h z) (L z) i j) := by
  have hd : ∀ z ∈ O, (h z).det ≠ 0 := fun z hz => (hp z hz).det_pos.ne'
  have hdet := (det fun i j => SameParameterTangent.refl hO (hh i j)).left
  have hf := SameParameterTangent.refl hO ((hdet.sqrt hd).div_const γ)
  have hInv (i j : Axis) : ContDiffOn ℝ ∞ (fun z => (h z)⁻¹ i j) O := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_fin_succ_eq_det_submatrix]
    exact (hdet.inv hd).mul (contDiffOn_const.mul
      (det fun a b => SameParameterTangent.refl hO (hh (j.succAbove a) (i.succAbove b))).left)
  have hB (i j : Axis) := SameParameterTangent.refl hO (hInv i j)
  have hBK (i j : Axis) :
      SameParameterTangent O (fun z => ((h z)⁻¹ * K z) i j) (fun z => ((h z)⁻¹ * L z) i j) := by
    simp only [Matrix.mul_apply]
    exact sum fun k _ => mul (hB i k) (hKL k j)
  have hBKB : SameParameterTangent O (fun z => ((h z)⁻¹ * K z * (h z)⁻¹) i j)
      (fun z => ((h z)⁻¹ * L z * (h z)⁻¹) i j) := by
    change SameParameterTangent O
      (fun z => ∑ k : Axis, ((h z)⁻¹ * K z) i k * (h z)⁻¹ k j)
      (fun z => ∑ k : Axis, ((h z)⁻¹ * L z) i k * (h z)⁻¹ k j)
    exact sum fun k _ => mul (hBK i k) (hB k j)
  simp only [legendreMomentum, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.trace, Matrix.diag_apply]
  exact mul hf (sub hBKB (mul (sum fun k _ => hBK k k) (hB i j)))

/-- On a smooth parameter ray satisfying the Legendre relation to first
order, the momentum read from the geometric velocity has the same initial
data and parameter derivative as the canonical momentum. Their time and
space derivatives agree to first order as well. -/
theorem sameTangent_momentum_of_secondForm {O : Set (ℝ × ScalarModel.Four)} (hO : IsOpen O)
    {γ : ℝ} (hγ : γ ≠ 0) {h P K : ℝ × ScalarModel.Four → Mat3}
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun z => h z i j) O)
    (hp : ∀ z ∈ O, (h z).PosDef)
    (hK : ∀ i j, SameParameterTangent O (fun z => K z i j)
      (fun z => canonicalSecondForm γ (h z) (P z) i j)) (i j : Axis) :
    let F := fun z => legendreMomentum γ (h z) (K z) i j
    let G := fun z => P z i j
    SameParameterTangent O F G ∧
      ∀ a, SameParameterTangent O (fun z => d4 (fun q => F (z.1,q)) a z.2)
        (fun z => d4 (fun q => G (z.1,q)) a z.2) := by
  have h := sameTangent_congr hO (sameTangent_legendreMomentum hO γ hh hp hK i j)
    (fun _ _ => rfl) (fun z hz => congrArg (fun M : Mat3 => M i j)
      (legendreMomentum_canonicalSecondForm γ (h z) (P z) hγ (hp z hz)).symm)
  exact ⟨h, fun a => coordinate hO h a⟩

/-- The scalar momentum read from the normal velocity has the same first
variation as the chart momentum when the scalar velocity equation holds
to first order. -/
theorem sameTangent_scalarMomentum_of_normalRate {O : Set (ℝ × ScalarModel.Four)} (hO : IsOpen O)
    {N v b π : ℝ × ScalarModel.Four → ℝ}
    (hN : ContDiffOn ℝ ∞ N O) (hv : ContDiffOn ℝ ∞ v O)
    (hN₀ : ∀ z ∈ O, N z ≠ 0) (hv₀ : ∀ z ∈ O, v z ≠ 0)
    (hb : SameParameterTangent O b (fun z => N z * (π z / v z))) :
    let F := fun z => (v z / N z) * b z
    SameParameterTangent O F π ∧
      ∀ a, SameParameterTangent O (fun z => d4 (fun q => F (z.1,q)) a z.2)
        (fun z => d4 (fun q => π (z.1,q)) a z.2) := by
  have hEq : EqOn π (fun z => (v z / N z) * (N z * (π z / v z))) O := by
    intro z hz
    field_simp [hN₀ z hz, hv₀ z hz]
  have h := sameTangent_congr hO (mul (SameParameterTangent.refl hO (hv.div hN hN₀)) hb)
    (fun _ _ => rfl) hEq
  exact ⟨h, fun a => coordinate hO h a⟩

end QG.Scalar.Fields
