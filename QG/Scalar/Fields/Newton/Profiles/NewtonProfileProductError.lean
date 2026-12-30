import QG.Scalar.Fields.Newton.Profiles.NewtonProfilePolynomial

/-! Expand the right multiplier first. Its polynomial output stays on the common free
energy domain, so the left spectral comparison can use that output without a second
projection. `sp:II:dy:pure-cost`. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {H : Hilbert} {E : Spectrum H}

/-- Error of the ordered pair of bounded spectral multipliers.
The input order is the loss of the right polynomial plus that of
the left remainder. No commutation of spectral resolutions is used. -/
theorem newton_profile_product_error (hE : E.nonnegative)
    (A B : Spectral H ℝ) (U : Unitary H H) (χ ψ : ℝ → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ)
    (hX : ∀ q, |χ q| ≤ 1) (hY : ∀ q, |ψ q| ≤ 1)
    (a b : ℝ) (n : ℕ) {M price : ℝ} (hM : 0 ≤ M) (hp : price ∈ Set.Icc (0 : ℝ) 1)
    (hDer : ∀ i ≤ n+1, ∀ q,
      ‖iteratedDeriv i χ q‖ ≤ M ∧ ‖iteratedDeriv i ψ q‖ ≤ M)
    (K J : Module.End ℂ (movingEnergyCore E))
    (hK : ∀ i (v : movingEnergyCore E),
      Graph (A.mult ((fun q : ℝ => ((q-a:ℝ):ℂ))^i)) (U v.1) (U ((K^i) v).1))
    (hJ : ∀ i (v : movingEnergyCore E),
      Graph (B.mult ((fun q : ℝ => ((q-b:ℝ):ℂ))^i)) (U v.1) (U ((J^i) v).1))
    (hLeft : movingCoreBound (K^(n+1)) 0 (2*(n+1)) (price^(n+1)))
    (hRight : movingCoreBound (J^(n+1)) 0 (2*(n+1)) (price^(n+1)))
    (hOutput : ∀ i ≤ n, movingCoreBound (J^i) (2*(n+1)) (2*(n+1)+2*i) (price^i))
    (v : movingEnergyCore E) :
    let X := A.bounded (fun q => (χ q : ℂ))
    let Y := B.bounded (fun q => (ψ q : ℂ))
    let P := newtonProfilePolynomial χ a n K
    let Q := newtonProfilePolynomial ψ b n J
    ‖X (Y (U v.1)) - U ((P*Q) v).1‖ ≤
      M * (1 + ((n:ℝ)+1)*M) * price^(n+1) * ‖movingCorePower E (4*n+2) v‖ := by
  intro X Y P Q
  have hx (q : ℝ) : ‖(χ q : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hX q
  have hχb : IsBoundedBorel (fun q => (χ q : ℂ)) :=
    ⟨hχ.continuous.measurable.complex_ofReal, 1, hx⟩
  have hψb : IsBoundedBorel (fun q => (ψ q : ℂ)) :=
    ⟨hψ.continuous.measurable.complex_ofReal, 1, fun q => by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hY q⟩
  have hContract (u w : H.E) : ‖X u - X w‖ ≤ ‖u - w‖ := by
    rw [← map_sub]
    simpa only [one_mul] using X.le_of_opNorm_le (boundedNorm A hχb zero_le_one hx) (u-w)
  have hQ : movingCoreBound Q (2*(n+1)) (4*n+2) (((n:ℝ)+1)*M) := by
    rw [show 4*n+2 = 2*(n+1)+2*n by omega]
    exact newton_profile_polynomial_bound hE b hM hp
      (fun i hi => (hDer i (by omega) b).2) hOutput
  have hMono : ‖movingCorePower E (2*(n+1)) v‖ ≤ ‖movingCorePower E (4*n+2) v‖ := by
    have hOrder : (↑(2*(n+1) : ℕ) : ℝ) ≤ ↑(4*n+2 : ℕ) := by exact_mod_cast (by omega : 2*(n+1) ≤ 4*n+2)
    obtain ⟨z,hz,hN⟩ := powerMono hE hOrder (movingCorePower_graph E (4*n+2) v)
    exact (congrArg norm (graphUnique (movingCorePower_graph E _ v) hz)).trans_le hN
  have hFirst := newton_profile_polynomial_error B U hψ hψb b n hM
    (fun q => (hDer _ le_rfl q).2) hJ hRight v
  have hSecond := newton_profile_polynomial_error A U hχ hχb a n hM
    (fun q => (hDer _ le_rfl q).1) hK hLeft (Q v)
  have hC := mul_nonneg hM (pow_nonneg hp.1 (n+1))
  calc
    _ ≤ ‖X (Y (U v.1)) - X (U (Q v).1)‖ + ‖X (U (Q v).1) - U (P (Q v)).1‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ M * price^(n+1) * ‖movingCorePower E (4*n+2) v‖ +
        M * price^(n+1) * (((n:ℝ)+1)*M * ‖movingCorePower E (4*n+2) v‖) :=
      add_le_add ((hContract _ _).trans (hFirst.trans (mul_le_mul_of_nonneg_left hMono hC)))
        (hSecond.trans (mul_le_mul_of_nonneg_left (hQ v) hC))
    _ = _ := by ring

end QG.Scalar.Fields
