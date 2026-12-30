import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingRawAngular

/-! The literal raw angular estimates at the reciprocal field scalings. -/

noncomputable section

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Boson.Labels Canonical.StationSources
open QG.Scalar.Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 2500000

private theorem grazingRawAngularPrice_eq {d K ε η B : ℝ} (hd : 0 < d) (hK : 0 < K)
    (hε : 0 < ε) (hη : 0 < η) (hB : 0 ≤ B) (m : ℕ) :
    let C := |(d * Real.sqrt d)⁻¹ * (ε^4)⁻¹ * (K^3)⁻¹| * (3/η) /
      (η * (K*ε^2)^2)^m
    let J := B*d^3 * ((K^2*ε^6)^(m+1))^2
    let D := 3/η * (η⁻¹)^m * Real.sqrt B * ε^(2*m+2)
    Real.sqrt (C^2 * (K^3 * J)) = D * Real.sqrt K ∧
      Real.sqrt (C^2 * (K * J)) = D * (Real.sqrt K)⁻¹ := by
  intro C J D
  let E := (K^2*ε^6)^(m+1)
  let R := (3/η) * (η⁻¹)^m * ε^(2*m+2)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hRatio : (K^2*ε^6) / (η*(K*ε^2)^2) = ε^2/η := by
    field_simp
  have hResidual : E / (η*(K*ε^2)^2)^m = (η⁻¹)^m * ε^(2*m) * (K^2*ε^6) := by
    change (K^2*ε^6)^(m+1) / (η*(K*ε^2)^2)^m = _
    rw [pow_succ, mul_div_right_comm, ← div_pow, hRatio, div_eq_mul_inv, mul_pow, ← pow_mul]
    ring
  have hPrefactor : C * E = (d*Real.sqrt d)⁻¹ * K⁻¹ * R := by
    dsimp only [C, R]
    rw [abs_of_nonneg (by positivity)]
    calc
      _ = ((d*Real.sqrt d)⁻¹ * (ε^4)⁻¹ * (K^3)⁻¹ * (3/η)) *
          (E / (η*(K*ε^2)^2)^m) := by ring
      _ = _ := by
        rw [hResidual, pow_add ε (2*m) 2]
        field_simp
  have hD : D = Real.sqrt B * R := by dsimp only [D, R]; ring
  have hDSq : (d * Real.sqrt d)^2 = d^3 := by
    rw [mul_pow, Real.sq_sqrt hd.le]
    ring
  have hCore : C^2 * J * K^2 = D^2 := by
    calc
      _ = B*d^3 * (C*E)^2 * K^2 := by dsimp only [J,E]; ring
      _ = _ := by
        rw [hPrefactor, hD, mul_pow (Real.sqrt B) R, Real.sq_sqrt hB, ← hDSq]
        have hdRoot := (Real.sqrt_pos.2 hd).ne'
        field_simp [hd.ne', hdRoot, hK.ne']
  have hNonneg : 0 ≤ D := by rw [hD]; positivity
  constructor
  · have he : C^2 * (K^3 * J) = (D * Real.sqrt K)^2 := by
      rw [mul_pow, Real.sq_sqrt hK.le, ← hCore]
      ring
    rw [he, Real.sqrt_sq (by positivity)]
  · have he : C^2 * (K * J) = (D * (Real.sqrt K)⁻¹)^2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hK.le, ← hCore]
      field_simp
    rw [he, Real.sqrt_sq (by positivity)]

private def reflectGrazingParameter (a : GrazingAngularParameters) : GrazingAngularParameters :=
  (a.1, -a.2.1, -a.2.2.1, a.2.2.2)

private theorem reflectGrazingParameter_continuous : Continuous reflectGrazingParameter := by
  unfold reflectGrazingParameter
  fun_prop

/-- Both raw TT witnesses have the same finite odd band. The only
carrier-envelope premise is membership in the original compact family. -/
theorem grazingLiteralRawAngularTail_rate
    (χ : ContDiffBump (0 : Space3)) (b : Test) {H : Set Space3} (hH : IsCompact H)
    (hb : ∀ y ∉ H, b y = 0) {A : Set GrazingAngularParameters} (hA : IsCompact A)
    {V μ M : ℝ} (hV : 0 ≤ V) (hμ : 0 < μ) (m : ℕ) :
    ∃ D ≥ 0, ∀ (z v q : Space3) {δ ε κ : ℝ},
      (hδ : 0 < δ) → (hε : 0 < ε) → 0 < κ →
      (z, v, q, δ, ε, (κ*δ)⁻¹) ∈ A →
      (∀ a, grazingCross z q a = ε^2 * v a) → ‖q‖ ≤ V → μ ≤ ‖v‖ → ‖v‖ ≤ M →
      let d := δ * ε^4
      let K := κ * (ε^9)⁻¹
      let ξ := K • q
      let Q := K*ε^2
      let hd : 0 < d := by dsimp only [d]; positivity
      1 ≤ K*d →
      (hann : ∀ y ∈ grazingDilatedSupport H z d, χ.rOut < ‖y‖) →
      ∀ sine : Bool,
        let T := grazingLiteralTT χ b hH hb z ξ hd K (ε^4) sine hann
        angularTail modes ((D * ε^(2*m+2)) * Real.sqrt K) (grazingOddAnnulus Q μ M)
          (weightedAmp (fourierSlice ((T, 0) : Slice)) positionWeight) ∧
        angularTail modes ((D * ε^(2*m+2)) * (Real.sqrt K)⁻¹) (grazingOddAnnulus Q μ M)
          (weightedAmp (fourierSlice ((T, 0) : Slice)) momentumWeight) := by
  let A' := A ∪ reflectGrazingParameter '' A
  have hA' : IsCompact A' := hA.union (hA.image reflectGrazingParameter_continuous)
  obtain ⟨B, hB, estimate⟩ := grazingLiteralRawAngularTail χ b hH hb hA' hV hμ m
  let η := min (μ^2) 1 / 4
  have hη : 0 < η := div_pos (lt_min (by positivity) zero_lt_one) (by norm_num)
  refine ⟨3/η * (η⁻¹)^m * Real.sqrt B, by positivity, ?_⟩
  intro z v q δ ε κ hδ hε hκ hz hc hq hlo hhi d K ξ Q hd hKd hann sine T
  have hK : 0 < K := by dsimp only [K]; positivity
  have hp : (z, v, q, δ, ε, (κ*δ)⁻¹) ∈ A' := Or.inl hz
  have hm : (z, -v, -q, δ, ε, (κ*δ)⁻¹) ∈ A' := Or.inr ⟨_, hz, rfl⟩
  have h := estimate z v q hδ hε hκ hp hm hc hq hlo hhi hKd hann sine
  obtain ⟨hqPrice, hpPrice⟩ := grazingRawAngularPrice_eq (η := η) hd hK hε hη hB m
  exact ⟨hqPrice ▸ h.1, hpPrice ▸ h.2⟩

end QG.Scalar.Laboratory.NativePilotAdmission
