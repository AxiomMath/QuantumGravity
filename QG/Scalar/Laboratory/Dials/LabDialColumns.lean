import QG.Scalar.Laboratory.Dials.DialCircleDrive

/-! Exact finite sums in the addressed clock band. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Laboratory
open ScalarModel Canonical.Timing ContinuousLinearMap
open ScalarModel.Lab (Ordinary Means Step Frequency)

variable {c : Constants} {x : Realized c} {r : ℕ} (B : DialBank x r)

theorem labDialColumn_project (s : Preset) (k : Frequency r) (v : x.H.E) :
    B.V s k (B.Q v) = B.V s k v := by
  have e : B.Q (B.Q v - v) = 0 := by
    rw [map_sub, show B.Q (B.Q v) = B.Q v from DFunLike.congr_fun B.finite.2.1 v, sub_self]
  have hv : ‖B.V s k (B.Q v - v)‖ ^ 2 = 0 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), ← adjoint_inner_right]
    change (⟪B.Q v-v, ((B.V s k).adjoint * B.V s k) (B.Q v - v)⟫_ℂ).re = 0
    rw [B.orthogonal, ite_eq_left ⟨rfl,rfl⟩, e, inner_zero_right]
    rfl
  rwa [map_sub, pow_eq_zero_iff (by decide : 2 ≠ 0), norm_eq_zero, sub_eq_zero] at hv

/-- The coefficients are measured in the orthogonal stock norm with the
bank's original projection on each coefficient. -/
theorem labDialColumns_norm_sq (s : Preset) (v : Frequency r → x.H.E) :
    ‖∑ k, B.V s k (v k)‖ ^ 2 = ∑ k, ‖B.Q (v k)‖ ^ 2 := by
  classical
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [sum_inner, inner_sum]
  change (∑ k, ∑ l, ⟪B.V s l (v l), B.V s k (v k)⟫_ℂ).re = _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [← adjoint_inner_right]
  have h (l : Frequency r) :
      (B.V s l).adjoint (B.V s k (v k)) = if l = k then B.Q (v k) else 0 := by
    change ((B.V s l).adjoint * B.V s k) (v k) = _
    rw [B.orthogonal]
    split <;> simp_all
  simp only [h]
  rw [Finset.sum_eq_single k]
  · rw [ite_eq_left rfl, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    have hQ : B.Q (B.Q (v k)) = B.Q (v k) := DFunLike.congr_fun B.finite.2.1 (v k)
    rw [← adjoint_inner_right B.Q, B.finite.1.adjoint_eq, hQ]
    rfl
  · intro l _ hl
    simp only [ite_eq_right hl, inner_zero_right]
  · simp

variable {w : Field x} {ι : Type} [Fintype ι] {A : OscFrame w ι} {D : Ordinary A}
  {S ε : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)}

/-- The actual drive on a finite Fourier column has exactly the
compressed matrix coefficients, with no leakage into other presets. -/
theorem labDialColumns_apply {C : Circle D S ε y g t} {d : Op x.H} {s : Preset}
    (hd : blockClock B C d s) (v : Frequency r → x.H.E) :
    d (∑ k, B.V s k (v k)) =
      ∑ l, B.V s l (∑ k, C.entry l k (B.Q (v k))) := by
  simp_rw [map_sum, hd.2.2]
  exact Finset.sum_comm

/-- On the zero-clock stock, normalizing by the actual Fourier weight
makes the clock preparation preserve the stock norm exactly. -/
theorem labDial_startClock_norm (C : Circle D S ε y g t)
    (hWeight : 0 < C.weight r) (s : Preset) (v : x.H.E) :
    ‖startClock B C s v‖ = ‖B.Q v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  unfold startClock
  simp_rw [← map_smul]
  rw [labDialColumns_norm_sq]
  simp_rw [map_smul, norm_smul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hWeight, mul_pow, div_pow, div_eq_mul_inv]
  rw [show (∑ k : Frequency r, ‖C.initial k‖ ^ 2 * ((C.weight r) ^ 2)⁻¹ * ‖B.Q v‖ ^ 2) =
      (∑ k : Frequency r, ‖C.initial k‖ ^ 2) * ((C.weight r) ^ 2)⁻¹ * ‖B.Q v‖ ^ 2 by
    simp only [Finset.sum_mul]]
  have hSq : (C.weight r) ^ 2 = ∑ k : Frequency r, ‖C.initial k‖ ^ 2 := by
    exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [← hSq, mul_inv_cancel₀ (pow_ne_zero _ hWeight.ne'), one_mul]

end QG.Scalar.Laboratory
