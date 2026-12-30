import QG.Scalar.Laboratory.Communication.Offers.PilotLift
import QG.Scalar.Laboratory.Communication.Offers.PilotConstant

/-! The reflected pulse estimate retains the norm of the lifted column on
the left, where it can be compared with the total outgoing mass. -/

noncomputable section

open Set ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Canonical.Timing Canonical.InstalledSupply
open ScalarModel.Lab (Means Ordinary Step)
open private liftPacket_sub from QG.Scalar.Laboratory.Communication.Offers.PilotLift

set_option autoImplicit false

private theorem norm_add_sq_le {H : Hilbert} (u v : H.E) :
    ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans
    (by nlinarith only [sq_nonneg (‖u‖ - ‖v‖)])

private theorem dialProjection_deficit {c : Constants} {x : Realized c} {r : ℕ}
    (B : DialBank x r) (v : x.H.E) : ‖v - B.Q v‖ ^ 2 + ‖B.Q v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hIdem : B.Q (B.Q v) = B.Q v := DFunLike.congr_fun B.finite.2.1 v
  have hOrth : ⟪B.Q v, v - B.Q v⟫_ℂ = 0 := by
    rw [← adjoint_inner_right, B.finite.1.adjoint_eq, map_sub, hIdem, sub_self, inner_zero_right]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hOrth
  rw [add_sub_cancel] at h
  linarith only [h]

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {slots : List (ℝ × ℝ)} {C : Circle D S ε y g slots} {r : ℕ}
  {w₀ : Field x} {ι₀ : Type} {A₀ : OscFrame w₀ ι₀} {O : Ordinary A₀}
  {m : ℕ} {F : Canonical.Spares.Frame O m}
  {M : QG.Scalar.Laboratory.InstalledDialModes F r} {T : Columns x.H (Clock r → ℕ)} {d R₀ : ℝ} {B : DialBank x r}

/-- The squared deficit on the original column and four times the lifted
mass are bounded uniformly over the date interval. The pointwise norms
of the trajectory and its difference are tested on the pulse support. -/
theorem liftPacket_reflected_deficit (P : Trajectory C) (hS : 0 < S)
    (hSharp : SignedBank.SharpStock M T d R₀ B) (hw : 0 < C.weight r)
    (s : Preset) (a : Icc (-S) (4 * S)) (v : x.H.E) {f : ℝ → x.H.E} (hf : Continuous f)
    {R : ℝ} (hR : 0 ≤ R)
    (hBound : ∀ θ, |θ| ≤ C.Δ → ‖f θ - v‖ ≤ R ∧ ‖f θ‖ ^ 2 ≤ ‖v‖ ^ 2 + R ^ 2) :
    ‖uncompressedClockSum C T s a v - liftPacket B C s a f‖ ^ 2 +
        4 * ‖liftPacket B C s a f‖ ^ 2 ≤
      (2 + 2 / (C.weight r)^2) * ‖v‖ ^ 2 + 10 * R ^ 2 / (C.weight r)^2 := by
  let Lf := liftPacket B C s a f
  let Lv := liftPacket B C s a (fun _ => v)
  let Wv := uncompressedClockSum C T s a v
  let reflect (θ : ℝ) := f θ + (f θ - v)
  have hReflect : Continuous reflect := hf.add (hf.sub continuous_const)
  have hReflectBound (θ : ℝ) (hθ : |θ| ≤ C.Δ) :
      ‖reflect θ‖ ^ 2 ≤ ‖v‖ ^ 2 + 4 * R ^ 2 := by
    have h := parallelogram_law_with_norm ℂ (f θ) (f θ - v)
    rw [sub_sub_cancel] at h
    exact le_of_eq_of_le (show ‖reflect θ‖ ^ 2 =
        2 * (‖f θ‖ ^ 2 + ‖f θ - v‖ ^ 2) - ‖v‖ ^ 2 by linarith only [h])
      (by linarith only [(hBound θ hθ).2,
        pow_le_pow_left₀ (norm_nonneg _) (hBound θ hθ).1 2])
  have hZero : liftPacket B C s a (fun _ => (0 : x.H.E)) = 0 := by
    rw [liftPacket_const]
    simp
  have hSq : 0 ≤ ‖v‖ ^ 2 + 4 * R ^ 2 := by positivity
  have hLiftReflect : ‖liftPacket B C s a reflect‖ ^ 2 ≤
      (‖v‖ ^ 2 + 4 * R ^ 2) / (C.weight r)^2 := by
    have h := liftPacket_sub_norm_le P hS a B s hw hReflect continuous_const
      (Real.sqrt_nonneg _) (fun θ hθ => show ‖reflect θ - 0‖ ≤ _ by
        rw [sub_zero, ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hSq]
        exact hReflectBound θ hθ)
    rw [hZero, sub_zero] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by rw [div_pow, Real.sq_sqrt hSq])
  have hDouble : Lf + Lf = Lv + liftPacket B C s a reflect := by
    have h₁ := liftPacket_sub (C := C) B s a hReflect hf
    have h₂ := liftPacket_sub (C := C) B s a hf (continuous_const (y := v))
    change liftPacket B C s a (fun θ => reflect θ - f θ) = liftPacket B C s a reflect - Lf at h₁
    rw [show (fun θ => reflect θ - f θ) = (fun θ => f θ - v) from
      funext fun θ => add_sub_cancel_left _ _] at h₁
    change liftPacket B C s a (fun θ => f θ - v) = Lf - Lv at h₂
    rw [h₂] at h₁
    calc
      Lf + Lf = Lv + ((Lf - Lv) + Lf) := by abel
      _ = Lv + liftPacket B C s a reflect := by rw [h₁, sub_add_cancel]
  have hMass : 4 * ‖Lf‖ ^ 2 ≤ 2 * (‖Lv‖ ^ 2 + ‖liftPacket B C s a reflect‖ ^ 2) := by
    have h := norm_add_sq_le Lv (liftPacket B C s a reflect)
    rw [← hDouble, ← two_smul ℂ Lf, norm_smul, Complex.norm_two, mul_pow] at h
    linarith only [h]
  have hConst : ‖Wv - Lv‖ ^ 2 ≤ ‖v‖ ^ 2 - ‖Lv‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (liftPacket_const_error C hSharp hw s a v) 2
    have hNorm : ‖Lv‖ = ‖B.Q v‖ := by
      change ‖liftPacket B C s a (fun _ => v)‖ = _
      rw [liftPacket_const_eq_uncompressed C hSharp,
        uncompressedClockSum_norm_on_zeroClock C T hw s a (hSharp.zeroClock v)]
    change ‖Wv - Lv‖ ^ 2 ≤ _
    rw [hNorm]
    linarith only [h, dialProjection_deficit B v]
  have hDiff : ‖Lv - Lf‖ ^ 2 ≤ R ^ 2 / (C.weight r)^2 := by
    have h : ‖Lf - Lv‖ ≤ R / C.weight r :=
      liftPacket_sub_norm_le P hS a B s hw hf continuous_const hR (fun θ hθ => (hBound θ hθ).1)
    rw [norm_sub_rev Lv Lf, ← div_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hErr := norm_add_sq_le (Wv - Lv) (Lv - Lf)
  rw [sub_add_sub_cancel] at hErr
  change ‖Wv - Lf‖ ^ 2 + 4 * ‖Lf‖ ^ 2 ≤ _
  calc
    _ ≤ 2 * ‖v‖ ^ 2 + 2 * (R ^ 2 / (C.weight r)^2) +
          2 * ((‖v‖ ^ 2 + 4 * R ^ 2) / (C.weight r)^2) := by
      linarith only [hErr, hDiff, hConst, hMass, hLiftReflect]
    _ = _ := by ring

end QG.Scalar.Measurements.Laboratory
