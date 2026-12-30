import QG.Scalar.Fields.Newton.Cubic.NewtonCubicNormal
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicPairForm
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicSandwich

/-! Imaginary paired-power cost of the second coefficient of the Newton sandwich. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The given quadratic pairing pays for the quadratic part. The paired
Stone products and the profile derivatives pay for the other terms. -/
theorem newton_cubic_second_form (c : Constants) (p : ℕ) {δ K D : ℝ}
    (hδ : 0 < δ) (hK : 1 ≤ K) (hD : 0 < D) :
    ∃ C ≥ (0 : ℝ), ∀ {L j b cost α : ℝ},
      1 ≤ L → 2 ≤ j → 0 ≤ b → 0 ≤ cost → |α| ≤ K*b →
      ∀ {a g : Amp}, Amplitude a → Amplitude g →
        (∀ k, Amplitude (weightAmp (labelWeight k) a)) →
        (∀ k, Amplitude (weightAmp (labelWeight k) g)) →
        normAmp (weightAmp (labelWeight (p+1)) a) ≤ D →
        normAmp (weightAmp (labelWeight (p+1)) g) ≤ K*b*L →
        ∀ {X Y : Spectrum completedHilbert}, Stone X (fun t => completedSectors.displacement (t • a)) →
        Stone Y (fun t => completedSectors.displacement (t • g)) →
        let J := completedSectors.jointEnergy c.hbar 1
        ∀ (A U R Q : Module.End ℂ (movingEnergyCore J)),
          (∀ v, Graph X.operator v.val (U v).val) →
          (∀ v, Graph Y.operator v.val (R v).val) →
          ∀ (v : movingEnergyCore J) {y u : completedHilbert.E},
            Graph (J.power p) v.val y → Graph (J.power ((p : ℝ)+p)) v.val u →
            (⟪u, (A v).val⟫_ℂ).im = 0 →
            |(⟪u, (Q v).val⟫_ℂ).im| ≤ K*cost*‖y‖^2 →
            ∀ x : ℝ,
              let ψ := newtonColourAffineFactor δ j
              let B := newtonProfileLinearCoefficient ψ x U
              let F := newtonProfileQuadraticCoefficient ψ x A U
              |(⟪u, (newtonCubicSecond (ψ x) α B F (newtonCubicLine c L R) Q v).val⟫_ℂ).im| ≤
                C*(cost+b*j^4)*‖y‖^2 := by
  obtain ⟨P, hP, pairPrice⟩ := newton_cubic_pair_form completedSectors c p
  obtain ⟨M, hM, derivatives⟩ := newtonColourFactor_jet_bound hδ (a := 1) one_pos 2
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hc : 0 ≤ c.hbar := c.quantum.le
  let mixedPrice := M*c.hbar*P*D*K
  let squarePrice := K*(M^2+M)*P*D^2
  have hMixedPrice : 0 ≤ mixedPrice := by dsimp only [mixedPrice]; positivity
  have hSquarePrice : 0 ≤ squarePrice := by dsimp only [squarePrice]; positivity
  refine ⟨K+mixedPrice+squarePrice, by positivity, ?_⟩
  intro L j b cost α hL hj hb hcost hα a g ha hg hwa hwg haNorm hgNorm X Y hX hY
    J A U R Q hU hR v y u hy hu hA hQ x ψ B F
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hj₀ : 0 ≤ j := by linarith
  have hj₂ : 1 ≤ j^2 := one_le_pow₀ (by linarith : 1 ≤ j)
  have hj₄ : j^2 ≤ j^4 := by
    calc
      j^2 = j^2*1 := (mul_one _).symm
      _ ≤ j^2*j^2 := mul_le_mul_of_nonneg_left hj₂ (sq_nonneg _)
      _ = _ := by ring
  let φ := ψ x
  let d := deriv ψ x
  let e := iteratedDeriv 2 ψ x
  let W := newtonCubicLine c L R
  let q := (⟪u, (Q v).val⟫_ℂ).im
  let mixed := (⟪u, ((U*R + R*U) v).val⟫_ℂ).im
  let square := (⟪u, ((U*U) v).val⟫_ℂ).im
  have hφ : |φ| ≤ 1 := newtonColourAffineFactor_abs_le_one δ j x
  have hd : |d| ≤ M*j^2 := by
    simpa only [d, ψ, Real.norm_eq_abs, iteratedDeriv_one] using
      (derivatives j hj 1 (by decide) x).2
  have he : |e| ≤ M*j^2 := by
    simpa only [e, ψ, Real.norm_eq_abs] using (derivatives j hj 2 le_rfl x).2
  have hBmixed : B*W + W*B = ((d*(-c.hbar/L) : ℝ) : ℂ) • (U*R + R*U) := by
    simp only [B, W, newtonProfileLinearCoefficient, newtonCubicLine, smul_mul_assoc,
      mul_smul_comm, smul_smul, ← Complex.ofReal_mul, d]
    rw [mul_comm (-c.hbar/L) (deriv ψ x), smul_add]
  have hBsquare : B*B = ((d^2 : ℝ) : ℂ) • (U*U) := by
    simp only [B, newtonProfileLinearCoefficient, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← Complex.ofReal_mul, d, pow_two]
  have hExpand :
      (⟪u, (newtonCubicSecond φ α B F W Q v).val⟫_ℂ).im =
        φ^2*q + (φ*d*(-c.hbar/L))*mixed + (α*(d^2 + φ*e))*square := by
    rw [newtonCubicSecond, hBmixed, hBsquare]
    simp only [F, newtonProfileQuadraticCoefficient, LinearMap.add_apply, LinearMap.smul_apply,
      Submodule.coe_add, Submodule.coe_smul_of_tower, inner_add_right, inner_smul_right,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      hA, mul_zero, q, mixed, square, d, e]
    ring
  obtain ⟨hMixed, hSquare⟩ := pairPrice ha hg hwa hwg hX hY U R hU hR v hy hu
  have hMixedBound : |mixed| ≤ P*D*(K*b*L)*‖y‖^2 := by
    refine hMixed.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact mul_le_mul (mul_le_mul_of_nonneg_left haNorm hP) hgNorm (Real.sqrt_nonneg _)
      (mul_nonneg hP hD.le)
  have hSquareBound : |square| ≤ P*D^2*‖y‖^2 :=
    hSquare.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) haNorm 2) hP) (sq_nonneg _))
  have hQterm : |φ^2*q| ≤ K*cost*‖y‖^2 := by
    rw [abs_mul, abs_pow]
    simpa only [one_pow, one_mul] using
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hφ 2) hQ (abs_nonneg _) (by positivity)
  have hφd : |φ| * |d| ≤ M*j^2 :=
    (mul_le_mul_of_nonneg_right hφ (abs_nonneg _)).trans (by simpa only [one_mul] using hd)
  have hφe : |φ * e| ≤ M*j^2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hφ (abs_nonneg _)).trans (by simpa only [one_mul] using he)
  have hScale : |-c.hbar/L| = c.hbar/L := by
    rw [abs_div, abs_neg, abs_of_pos c.quantum, abs_of_pos hL₀]
  have hMixTerm : |(φ*d*(-c.hbar/L))*mixed| ≤ mixedPrice*(b*j^4)*‖y‖^2 := by
    rw [abs_mul, abs_mul, abs_mul, hScale]
    calc
      _ ≤ (M*j^2 * (c.hbar/L)) * (P*D*(K*b*L)*‖y‖^2) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hφd (by positivity)) hMixedBound
          (abs_nonneg _) (by positivity)
      _ = mixedPrice*(b*j^2)*‖y‖^2 := by
        dsimp only [mixedPrice]
        field_simp
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hj₄ hb) hMixedPrice) (sq_nonneg _)
  have hSqCoef : |d^2 + φ*e| ≤ (M^2+M)*j^4 := by
    have hd₂ : |d^2| ≤ M^2*j^4 := by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) hd 2).trans_eq (by ring)
    calc
      _ ≤ |d^2| + |φ*e| := abs_add_le _ _
      _ ≤ M^2*j^4 + M*j^2 := add_le_add hd₂ hφe
      _ ≤ M^2*j^4 + M*j^4 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hj₄ hM)
      _ = _ := by ring
  have hSquareTerm : |(α*(d^2 + φ*e))*square| ≤ squarePrice*(b*j^4)*‖y‖^2 := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (K*b*((M^2+M)*j^4)) * (P*D^2*‖y‖^2) :=
        mul_le_mul (mul_le_mul hα hSqCoef (abs_nonneg _) (by positivity)) hSquareBound
          (abs_nonneg _) (by positivity)
      _ = _ := by dsimp only [squarePrice]; ring
  have hCostCap : cost ≤ cost+b*j^4 := le_add_of_nonneg_right (by positivity)
  have hStageCap : b*j^4 ≤ cost+b*j^4 := le_add_of_nonneg_left hcost
  change |(⟪u, (newtonCubicSecond φ α B F W Q v).val⟫_ℂ).im| ≤
    (K+mixedPrice+squarePrice)*(cost+b*j^4)*‖y‖^2
  rw [hExpand]
  calc
    _ ≤ |φ^2*q| + |(φ*d*(-c.hbar/L))*mixed| + |(α*(d^2 + φ*e))*square| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ K*cost*‖y‖^2 + mixedPrice*(b*j^4)*‖y‖^2 + squarePrice*(b*j^4)*‖y‖^2 :=
      add_le_add (add_le_add hQterm hMixTerm) hSquareTerm
    _ ≤ K*(cost+b*j^4)*‖y‖^2 + mixedPrice*(cost+b*j^4)*‖y‖^2 +
        squarePrice*(cost+b*j^4)*‖y‖^2 := by
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCostCap hK₀) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hStageCap hMixedPrice) (sq_nonneg _)))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hStageCap hSquarePrice) (sq_nonneg _))
    _ = _ := by ring

end QG.Scalar.Fields
