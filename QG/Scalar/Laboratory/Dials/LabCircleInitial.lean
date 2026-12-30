import QG.Scalar.Laboratory.Dials.LabCircleTrajectory

/-! At the first date the translated-pulse lift is the actual stock column. -/

noncomputable section
open MeasureTheory Set
namespace QG.Scalar.Laboratory
open ScalarModel Canonical.Timing
open ScalarModel.Lab (Ordinary Means Step Frequency ω)

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {t : List (ℝ × ℝ)}

/-- The physical initial lift agrees exactly with the prepared Fourier
column on every addressed bank, using the same normalization. -/
theorem labCircle_liftPacket_initial {C : Circle D S ε y g t} (P : Trajectory C)
    (hS : 0 < S) {r : ℕ} (B : DialBank x r) (s : Preset) (v : x.H.E) :
    liftPacket B C s (-S) (fun θ => P.U θ (-S) v) = startClock B C s v := by
  have hΔ := C.narrow.1
  have hΔ₁ := C.narrow.2.1
  unfold liftPacket startClock
  apply Finset.sum_congr rfl
  intro k _
  let f (u : ℝ) := cis (-ω k * u) * C.ψ u
  have hin : -C.Δ ≤ C.Δ := by linarith
  have he :
      (∫ θ in (-C.Δ)..C.Δ, (cis (-ω k * ((-S)/S + θ)) * C.ψ (-1+θ)) • P.U θ (-S) v) =
      ∫ θ in (-C.Δ)..C.Δ, f (-1+θ) • v := by
    rw [neg_div, div_self hS.ne']
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le hin] at hθ
    change f (-1+θ) • P.U θ (-S) v = f (-1+θ) • v
    rw [P.initial θ (abs_le.mpr hθ)]
  have hf (u : ℝ) (hu : u ∉ Ioc (-1-C.Δ) (-1+C.Δ)) : f u = 0 := by
    have hz : C.ψ u = 0 := by
      by_contra h
      have hm := C.pulse.2.1 (subset_closure h)
      exact hu (Ioo_subset_Ioc_self hm)
    simp [f, hz]
  have hi : (∫ θ in (-C.Δ)..C.Δ, f (-1+θ)) = ∫ u in (-8 : ℝ)..8, f u := by
    rw [intervalIntegral.integral_comp_add_left,
      show -1 + -C.Δ = -1-C.Δ by ring,
      intervalIntegral.integral_of_le (by linarith : -1-C.Δ ≤ -1+C.Δ),
      intervalIntegral.integral_of_le (by norm_num : (-8 : ℝ) ≤ 8),
      setIntegral_eq_integral_of_forall_compl_eq_zero hf]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    apply hf
    intro hm
    exact hu ⟨by linarith [hm.1], by linarith [hm.2]⟩
  rw [he, intervalIntegral.integral_smul_const, hi, ← map_smul]
  congr 1
  rw [← Complex.coe_smul, smul_smul, Circle.initial]
  congr 1
  simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, div_eq_mul_inv]
  rw [mul_inv_rev]
  ring

end QG.Scalar.Laboratory
