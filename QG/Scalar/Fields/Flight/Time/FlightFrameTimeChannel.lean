import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowGenerator

/-! The generator approximation on one Cartesian input slot. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry

set_option autoImplicit false

local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Slots" => Component → FourierLp
theorem flight_frame_time_channel {l D : ℝ} (hl : 1 ≤ l) (hD : 0 ≤ D)
    {m n : ℕ} {F : Symbol} {G : Component → Component → Fin (n+1) → Symbol}
    (a : Component) {z u : FourierLp} {ω : ℂ}
    {v : Component → Fin (n+1) → FourierLp}
    (hf : ‖flightFrameWindowOp F l z - (ω • z + ((l⁻¹:ℝ):ℂ) • u)‖ ≤ D * (l⁻¹)^(m+2))
    (hg : ∀ i r, ‖flightFrameWindowOp (G i a r) l z - v i r‖ ≤ D * (l⁻¹)^(m+2)) :
    let w : Slots := Pi.single a u + ((l⁻¹:ℝ):ℂ) •
      (fun i => ∑ r : Fin (n+1), ((l⁻¹:ℝ):ℂ)^(2*r.val) • v i r)
    let x : Slots := Pi.single a z
    ‖flightFrameGeneratorOp l F G x - (((l:ℂ)^2 * ω) • x + (l:ℂ) • w)‖ ≤
      ((n:ℝ)+2) * D * (l⁻¹)^m := by
  intro w x
  have hlPos : 0 < l := zero_lt_one.trans_le hl
  have hInvNonneg : 0 ≤ l⁻¹ := inv_nonneg.mpr hlPos.le
  have hInvLe : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  have hCancel : (l : ℂ) * ((l⁻¹ : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hlPos.ne')]
  have hSquareCancel : (l : ℂ)^2 * ((l⁻¹ : ℝ) : ℂ) = (l : ℂ) := by
    rw [pow_two, mul_assoc, hCancel, mul_one]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hGenerator : flightFrameGeneratorOp l F G x i =
      (l : ℂ)^2 • flightFrameWindowOp F l (x i) +
        ∑ r : Fin (n+1), ((l⁻¹ : ℝ) : ℂ)^(2*r.val) • flightFrameWindowOp (G i a r) l z := by
    rw [flightFrameGeneratorOp, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · simp only [x, Pi.single_eq_same, flightFrameWindowSeriesOp,
        sum_apply, smul_apply, Complex.ofReal_inv]
    · intro j _ hja
      simp only [x, Pi.single_eq_of_ne hja, map_zero]
  have hApprox :
      ((((l : ℂ)^2 * ω) • x + (l : ℂ) • w) i) =
        (l : ℂ)^2 • (ω • x i + ((l⁻¹ : ℝ) : ℂ) • (Pi.single a u : Slots) i) +
          ∑ r : Fin (n+1), ((l⁻¹ : ℝ) : ℂ)^(2*r.val) • v i r := by
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_add, smul_smul,
      hCancel, one_smul, hSquareCancel, add_assoc]
  let diag := flightFrameWindowOp F l (x i) - (ω • x i + ((l⁻¹ : ℝ) : ℂ) • (Pi.single a u : Slots) i)
  have hDiag : ‖diag‖ ≤ D * (l⁻¹)^(m+2) := by
    by_cases hi : i = a
    · subst i
      simpa only [diag, x, Pi.single_eq_same] using hf
    · simpa only [diag, x, Pi.single_eq_of_ne hi, map_zero, smul_zero, add_zero,
        sub_zero, norm_zero] using (show 0 ≤ D * (l⁻¹)^(m+2) by positivity)
  have hScale : l^2 * (D * (l⁻¹)^(m+2)) = D * (l⁻¹)^m := by
    rw [pow_add]
    calc
      l^2 * (D * ((l⁻¹)^m * (l⁻¹)^2)) = (l^2 * (l⁻¹)^2) * (D * (l⁻¹)^m) := by ring
      _ = _ := by rw [← mul_pow, mul_inv_cancel₀ hlPos.ne', one_pow, one_mul]
  have hDiagScaled : ‖(l : ℂ)^2 • diag‖ ≤ D * (l⁻¹)^m := by
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hlPos.le, ← hScale]
    exact mul_le_mul_of_nonneg_left hDiag (sq_nonneg l)
  let err (r : Fin (n+1)) := flightFrameWindowOp (G i a r) l z - v i r
  have hSeries :
      ‖∑ r : Fin (n+1), ((l⁻¹ : ℝ) : ℂ)^(2*r.val) • err r‖ ≤
        ((n : ℝ)+1) * (D * (l⁻¹)^m) := by
    calc
      _ ≤ ∑ _r : Fin (n+1), D * (l⁻¹)^(m+2) := by
        refine norm_sum_le_of_le _ fun r _ => ?_
        rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hInvNonneg]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hInvNonneg hInvLe)).trans (hg i r)
      _ = ((n : ℝ)+1) * (D * (l⁻¹)^(m+2)) := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [pow_add, ← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hInvNonneg hInvLe)
  have hError :
      (flightFrameGeneratorOp l F G x - (((l : ℂ)^2 * ω) • x + (l : ℂ) • w)) i =
        (l : ℂ)^2 • diag + ∑ r : Fin (n+1), ((l⁻¹ : ℝ) : ℂ)^(2*r.val) • err r := by
    rw [Pi.sub_apply, hGenerator, hApprox, add_sub_add_comm, ← smul_sub, ← Finset.sum_sub_distrib]
    simp only [diag, err, smul_sub]
  rw [hError]
  calc
    _ ≤ ‖(l : ℂ)^2 • diag‖ + ‖∑ r : Fin (n+1), ((l⁻¹ : ℝ) : ℂ)^(2*r.val) • err r‖ :=
      norm_add_le _ _
    _ ≤ D * (l⁻¹)^m + ((n : ℝ)+1) * (D * (l⁻¹)^m) := add_le_add hDiagScaled hSeries
    _ = _ := by ring

end QG.Scalar.Fields
