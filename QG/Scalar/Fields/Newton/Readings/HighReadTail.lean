import QG.Scalar.Fields.Newton.Readings.HighReadWord
import QG.Scalar.Fields.Newton.Readings.NewtonReadJet

/-! The terms beyond the quadratic reading jet on a common incident ball. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {H : Hilbert} {J G : Spectrum H}

/-- After subtraction of the quadratic jet, the mixed products and all
higher reading layers cost three powers of the scaled displacement. The
testing spectrum and the radius are preserved throughout. -/
theorem high_read_tail {d N : ℕ} (hN : 2 ≤ N) {P M : ℝ} (hP : 1 ≤ P) (hM : 1 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
      (∀ i ≤ N, ‖iteratedFDeriv ℝ i g x‖ ≤ M) →
      ∀ (B A : Fin d → Module.End ℂ (movingEnergyCore J)) (m : ℕ) {R ρ ε : ℝ},
        1 ≤ R → 0 ≤ ρ → 0 ≤ ε → ε*ρ ≤ 1 →
        (∀ j k, k < m+N → ∀ {D : ℝ} (v : movingEnergyCore J),
          HighBall G (k+1) R D v.val → HighBall G k R (P*ρ*D) (B j v).val) →
        (∀ j k, k < m+N → ∀ {D : ℝ} (v : movingEnergyCore J),
          HighBall G (k+1) R D v.val → HighBall G k R (P*ρ^2*D) (A j v).val) →
        ∀ (v : movingEnergyCore J) {D : ℝ}, HighBall G (m+N) R D v.val →
        HighBall G m R (C*(ε*ρ)^3*D)
          ((newtonReadPolynomial g x (fun j => (ε:ℂ) • B j + (ε:ℂ)^2 • A j) N -
            newtonReadJet g x ε B A) v).val := by
  let I := Finset.Ico 3 (N+1)
  let K₂ := (d:ℝ)^2 * (M*P^2)
  let K (i : ℕ) := (d:ℝ)^i * (M*(2*P)^i)
  have hP₀ := zero_le_one.trans hP
  have hM₀ := zero_le_one.trans hM
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  have hK (i : ℕ) : 0 ≤ K i := by dsimp only [K]; positivity
  refine ⟨3*K₂ + ∑ i ∈ I, K i, add_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hK i),?_⟩
  intro g x hDeriv B A m R ρ ε hR hρ hε hq₁ hB hA v D hv
  let e : ℂ := ε
  let q := ε*ρ
  let T (j : Fin d) := e • B j + e^2 • A j
  have hR₀ := zero_le_one.trans hR
  have hq₀ : 0 ≤ q := mul_nonneg hε hρ
  have hD := (norm_nonneg _).trans hv.norm
  have he : ‖e‖ = ε := Complex.norm_real ε |>.trans (Real.norm_of_nonneg hε)
  have hm : m < m+N := by omega
  have hm₁ : m+1 < m+N := by omega
  have hMixed (F U : Fin d → Module.End ℂ (movingEnergyCore J)) {X Y : ℝ}
      (hX : 0 ≤ X) (hY : 0 ≤ Y)
      (hF : ∀ j k, k < m+N → ∀ {D' : ℝ} (u : movingEnergyCore J),
        HighBall G (k+1) R D' u.val → HighBall G k R (X*D') (F j u).val)
      (hU : ∀ j k, k < m+N → ∀ {D' : ℝ} (u : movingEnergyCore J),
        HighBall G (k+1) R D' u.val → HighBall G k R (Y*D') (U j u).val) :
      HighBall G m R ((d:ℝ)^2 * (M*(X*(Y*D)))) (newtonReadBilinear g x F U v).val := by
    have hInput : HighBall G (m+1+1) R D v.val := hv.lower (by omega)
    have hTerm (a : Fin 2 → Fin d) : HighBall G m R (M*(X*(Y*D)))
        ((newtonReadCoefficient g x 2 a : ℂ) • (F (a 0) (U (a 1) v)).val) := by
      have hProduct := hF (a 0) m hm (U (a 1) v) (hU (a 1) (m+1) hm₁ v hInput)
      refine (hProduct.smul (newtonReadCoefficient g x 2 a : ℂ)).mono hR₀
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_newtonReadCoefficient_le g x 2 a).trans (hDeriv 2 hN)
    have hSum := HighBall.sum Finset.univ (fun a _ => hTerm a)
    rw [show (d:ℝ)^2 * (M*(X*(Y*D))) = ∑ _ : Fin 2 → Fin d, M*(X*(Y*D)) by simp,
      newtonReadBilinear, LinearMap.sum_apply, Submodule.coe_sum]
    simpa only [LinearMap.smul_apply, Submodule.coe_smul, Module.End.mul_apply] using hSum
  have hPρ : 0 ≤ P*ρ := mul_nonneg hP₀ hρ
  have hPρ₂ : 0 ≤ P*ρ^2 := by positivity
  have hCross : HighBall G m R (2*K₂*q^3*D)
      ((e^3 • (newtonReadBilinear g x B A + newtonReadBilinear g x A B)) v).val := by
    have h := ((hMixed B A hPρ hPρ₂ hB hA).add (hMixed A B hPρ₂ hPρ hA hB)).smul (e^3)
    rw [norm_pow, he] at h
    have hScale : ε^3 * ((d:ℝ)^2 * (M*(P*ρ*(P*ρ^2*D))) +
        (d:ℝ)^2 * (M*(P*ρ^2*(P*ρ*D)))) = 2*K₂*q^3*D := by
      dsimp only [K₂,q]
      ring
    simpa only [hScale, LinearMap.smul_apply, Submodule.coe_smul, LinearMap.add_apply,
      Submodule.coe_add] using h
  have hSquare : HighBall G m R (K₂*q^4*D) ((e^4 • newtonReadLayer g x A 2) v).val := by
    have h := (hMixed A A hPρ₂ hPρ₂ hA hA).smul (e^4)
    rw [norm_pow, he] at h
    have hScale : ε^4 * ((d:ℝ)^2 * (M*(P*ρ^2*(P*ρ^2*D)))) = K₂*q^4*D := by
      dsimp only [K₂,q]
      ring
    simpa only [hScale, newton_read_layer_two, LinearMap.smul_apply, Submodule.coe_smul] using h
  have hT (j : Fin d) (k : ℕ) (hk : k < m+N) {D' : ℝ} (u : movingEnergyCore J)
      (hu : HighBall G (k+1) R D' u.val) :
      HighBall G k R (2*P*q*D') (T j u).val := by
    have hD' := (norm_nonneg _).trans hu.norm
    have h := ((hB j k hk u hu).smul e).add ((hA j k hk u hu).smul (e^2))
    rw [he, norm_pow, he] at h
    have hq₂ : q^2 ≤ q := by simpa only [pow_one] using pow_le_pow_of_le_one hq₀ hq₁ (by decide : 1 ≤ 2)
    have hPrice : ε*(P*ρ*D') + ε^2*(P*ρ^2*D') ≤ 2*P*q*D' := calc
      _ = (P*q + P*q^2)*D' := by dsimp only [q]; ring
      _ ≤ (P*q + P*q)*D' := mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq₂ hP₀)) hD'
      _ = _ := by ring
    simpa only [T, LinearMap.add_apply, Submodule.coe_add, LinearMap.smul_apply, Submodule.coe_smul]
      using h.mono hR₀ hPrice
  have hLayer (i : ℕ) (hi : i ∈ I) : HighBall G m R (K i*(q^3*D))
      (newtonReadLayer g x T i v).val := by
    obtain ⟨hi₀,hi₁⟩ := Finset.mem_Ico.mp hi
    have hiN : i ≤ N := Nat.le_of_lt_succ hi₁
    have hOrders := Nat.add_le_add_left hiN m
    have h := high_read_layer T hR (by positivity : 0 ≤ 2*P*q) hT g x hOrders v (hv.lower hOrders)
    have hPow : (2*P*q)^i ≤ (2*P)^i * q^3 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq₀ hq₁ hi₀) (by positivity)
    refine h.mono hR₀ ?_
    calc
      _ ≤ (d:ℝ)^i * (M * (((2*P)^i * q^3)*D)) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hDeriv i hiN) (mul_le_mul_of_nonneg_right hPow hD) (by positivity) hM₀)
        (by positivity)
      _ = _ := by dsimp only [K]; ring
  have hHigher : HighBall G m R ((∑ i ∈ I, K i)*q^3*D)
      ((∑ i ∈ I, newtonReadLayer g x T i) v).val := by
    have hSum := HighBall.sum I hLayer
    simpa only [LinearMap.sum_apply, Submodule.coe_sum, mul_assoc, Finset.sum_mul] using hSum
  have hTail : newtonReadPolynomial g x T N - newtonReadJet g x ε B A =
      e^3 • (newtonReadBilinear g x B A + newtonReadBilinear g x A B) +
        e^4 • newtonReadLayer g x A 2 + ∑ i ∈ I, newtonReadLayer g x T i := by
    rw [newtonReadPolynomial, ← Finset.sum_range_add_sum_Ico _ (by omega : 3 ≤ N+1)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      newtonReadJet, newton_read_layer_zero, I]
    dsimp only [T]
    rw [newton_read_layer_one_expand, newton_read_layer_two_expand]
    simp only [smul_add, e]
    abel
  change HighBall G m R _ ((newtonReadPolynomial g x T N - newtonReadJet g x ε B A) v).val
  rw [hTail, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, Submodule.coe_add]
  refine ((hCross.add hSquare).add hHigher).mono hR₀ ?_
  calc
    _ ≤ 2*K₂*q^3*D + K₂*q^3*D + (∑ i ∈ I, K i)*q^3*D :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq₀ hq₁ (by decide : 3 ≤ 4)) hK₂) hD)) le_rfl
    _ = _ := by change _ = (3*K₂ + ∑ i ∈ I, K i)*q^3*D; ring

end QG.Scalar.Fields
