import QG.Scalar.Measurements.Area.Synthesis.SlotGeometry
import QG.Scalar.Measurements.Area.Synthesis.SlotKernelAlgebra
import QG.Scalar.Measurements.Area.LowBlock.Small

/-! Wick forms and Hilbert–Schmidt bounds for the geometric slot supplier. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Scalar.Measurements.Area.LowBlock
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 768

variable {c : Constants} {L : ℝ}

private def quadraticWick (B : WhiteBilinear) (hSymm : ∀ x y, B x y = B y x)
    (hBound : ∀ b : WhiteBasis, ∃ C, SquareBound b B C) : WickForm where
  B := B
  L := 0
  r := 0
  symm := hSymm
  hs b := by obtain ⟨_, h⟩ := hBound b; exact h.summable

private theorem kernelComp_apply (K : WhiteBilinear) (U V : realFrameSpace →L[ℝ] realFrameSpace)
    (x y : realFrameSpace) : K.bilinearComp U V x y = K (U x) (V y) := rfl

private theorem kernel_flip_apply (K : WhiteBilinear) (x y : realFrameSpace) :
    K.flip x y = K y x := rfl

private theorem kernelSymm (A : Shear c) (hL : 0 < L) (u x y : realFrameSpace) :
    scaledKernel A hL u x y = scaledKernel A hL u y x := slot_scaledShear_swap₂ A hL u x y

private theorem kernel_left_sub (A : Shear c) (hL : 0 < L) (u v x y : realFrameSpace) :
    scaledKernel A hL (u-v) x y = scaledKernel A hL u x y - scaledKernel A hL v x y := by
  simp only [scaledKernel_apply, scaledShear_apply, map_sub, sub_apply, mul_sub]

def slotKernelQ (A : Shear c) (hL : 0 < L) (U : realFrameSpace →L[ℝ] realFrameSpace)
    (u : realFrameSpace) : WickForm :=
  quadraticWick (slotBilinearScale (-1/(2*c.hbar))
    ((scaledKernel A hL u).bilinearComp U.adjoint U.adjoint))
    (fun x y => by
      simp only [slotBilinearScale_apply, kernelComp_apply, kernelSymm A hL u (U.adjoint x) (U.adjoint y)])
    (fun b => ⟨_, (((scaledKernel_full A hL b u).comp
      (le_refl ‖U.adjoint‖) (le_refl ‖U.adjoint‖)).smul _)⟩)

def slotKernelW (A : Shear c) (hL : 0 < L) (U V : realFrameSpace →L[ℝ] realFrameSpace)
    (u : realFrameSpace) : WickForm :=
  quadraticWick (slotBilinearScale (1/(2*c.hbar)) (slotBilinearSub
    ((scaledKernel A hL u).bilinearComp U.adjoint U.adjoint) (scaledKernel A hL (V u))))
    (fun x y => by
      simp only [slotBilinearScale_apply, slotBilinearSub_apply, kernelComp_apply,
        kernelSymm A hL u (U.adjoint x) (U.adjoint y), kernelSymm A hL (V u) x y])
    (fun b => ⟨_, ((((scaledKernel_full A hL b u).comp
      (le_refl ‖U.adjoint‖) (le_refl ‖U.adjoint‖)).sub (scaledKernel_full A hL b (V u))).smul _)⟩)

private def slotKernelCross (A : Shear c) (hL : 0 < L) (U P e : realFrameSpace →L[ℝ] realFrameSpace)
    (u : realFrameSpace) : WhiteBilinear :=
  (scaledKernel A hL u).bilinearComp P (e.comp U.adjoint)

def slotKernelResidual (A : Shear c) (hL : 0 < L) (U V P e : realFrameSpace →L[ℝ] realFrameSpace)
    (u : realFrameSpace) : WickForm :=
  quadraticWick (slotBilinearAdd (slotKernelW A hL U V u).B
    (slotBilinearScale (1/(2*c.hbar)) (slotBilinearAdd
      (slotKernelCross A hL U P e u) (slotKernelCross A hL U P e u).flip)))
    (fun x y => by
      simp only [slotBilinearAdd_apply, slotBilinearScale_apply, kernel_flip_apply,
        (slotKernelW A hL U V u).symm x y, add_comm (slotKernelCross A hL U P e u x y)])
    (fun b => by
      let W := slotKernelW A hL U V u
      have hW : SquareBound b W.B (Real.sqrt (∑' z : ℕ × ℕ, W.B (b z.1) (b z.2)^2)) :=
        ⟨Real.sqrt_nonneg _, W.hs b, (Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)).ge⟩
      have hC := (scaledKernel_full A hL b u).comp (le_refl ‖P‖) (le_refl ‖e.comp U.adjoint‖)
      exact ⟨_, hW.add ((hC.add hC.flip).smul _)⟩)

theorem slotKernelQ_apply (A : Shear c) (hL : 0 < L) (U : realFrameSpace →L[ℝ] realFrameSpace)
    (u x y : realFrameSpace) :
    (slotKernelQ A hL U u).B x y = -(scaledShear A hL u (U.adjoint x) (U.adjoint y))/(2*c.hbar) := by
  change (-1/(2*c.hbar))*scaledKernel A hL u (U.adjoint x) (U.adjoint y) = _
  rw [scaledKernel_apply]
  ring

theorem slotKernelW_apply (A : Shear c) (hL : 0 < L) (U V : realFrameSpace →L[ℝ] realFrameSpace)
    (u x y : realFrameSpace) :
    (slotKernelW A hL U V u).B x y =
      -(scaledShear A hL (V u) x y)/(2*c.hbar) - (slotKernelQ A hL U u).B x y := by
  rw [slotKernelQ_apply]
  change (1/(2*c.hbar))*(scaledKernel A hL u (U.adjoint x) (U.adjoint y) -
    scaledKernel A hL (V u) x y) = _
  simp only [scaledKernel_apply]
  ring

theorem slotKernelResidual_apply (A : Shear c) (hL : 0 < L)
    (U V P e : realFrameSpace →L[ℝ] realFrameSpace) (u x y : realFrameSpace) :
    (slotKernelResidual A hL U V P e u).B x y = (slotKernelW A hL U V u).B x y +
      (scaledShear A hL u (e (U.adjoint x)) (P y) +
       scaledShear A hL u (P x) (e (U.adjoint y)))/(2*c.hbar) := by
  let w := (slotKernelW A hL U V u).B x y
  change w + (1/(2*c.hbar))*(scaledKernel A hL u (P x) (e (U.adjoint y)) +
    scaledKernel A hL u (P y) (e (U.adjoint x))) = w + _
  refine congrArg (w + ·) ?_
  simp only [scaledKernel_apply]
  linear_combination (1/(2*c.hbar)) * slot_scaledShear_swap₂ A hL u (P y) (e (U.adjoint x))

private theorem slot_kernel_input_difference (A : Shear c) (hL : 0 < L)
    (b : WhiteBasis) (G : ℝ)
    (hG : ∀ u, SquareBound b (scaledKernel A hL u) (G*‖u‖))
    (u : realFrameSpace) (V : realFrameSpace →L[ℝ] realFrameSpace)
    (δ : ℝ) (hV : ‖V u-u‖ ≤ δ) :
    SquareBound b (slotBilinearSub (scaledKernel A hL (V u)) (scaledKernel A hL u)) (G*δ) := by
  have hG₀ : 0 ≤ G := by
    have h := (hG (b 0)).nonneg
    rw [b.orthonormal.norm_eq_one, mul_one] at h
    exact h
  refine ((hG (V u-u)).mono (mul_le_mul_of_nonneg_left hV hG₀)).congr ?_
  intro x y
  exact (kernel_left_sub A hL (V u) u x y).trans (slotBilinearSub_apply _ _ x y).symm

set_option maxHeartbeats 3400000 in
theorem slotKernelW_square (A : Shear c) (hL : 0 < L)
    (b : WhiteBasis) (G S δ : ℝ)
    (hG : ∀ u, SquareBound b (scaledKernel A hL u) (G*‖u‖))
    (u : realFrameSpace) (hSmall : SquareBound b (scaledKernel A hL u) S)
    (U V : realFrameSpace →L[ℝ] realFrameSpace) (hU : ‖U‖ ≤ 1) (hV : ‖V u-u‖ ≤ δ) :
    SquareBound b (slotKernelW A hL U V u).B (|1/(2*c.hbar)| *(2*S+G*δ)) := by
  have hAdj : ‖U.adjoint‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map U).trans_le hU
  have h := (((hSmall.comp hAdj hAdj).sub hSmall).sub
    (slot_kernel_input_difference A hL b G hG u V δ hV)).smul (1/(2*c.hbar))
  refine (h.congr (C := (slotKernelW A hL U V u).B) ?_).mono ?_
  · intro x y
    change (1/(2*c.hbar)) * ((scaledKernel A hL u (U.adjoint x) (U.adjoint y) -
      scaledKernel A hL u x y) - (scaledKernel A hL (V u) x y - scaledKernel A hL u x y)) =
        (1/(2*c.hbar)) * (scaledKernel A hL u (U.adjoint x) (U.adjoint y)-scaledKernel A hL (V u) x y)
    ring
  · exact le_of_eq (congrArg (|1/(2*c.hbar)| * ·) (by ring))

theorem slotKernelResidual_square (a : Shear c) (hL : 0 < L)
    (b : WhiteBasis) (G S δ ε : ℝ)
    (hG : ∀ u, SquareBound b (scaledKernel a hL u) (G*‖u‖))
    (u : realFrameSpace) (hSmall : SquareBound b (scaledKernel a hL u) S)
    (D P A e U V : realFrameSpace →L[ℝ] realFrameSpace)
    (hD : ∀ x, D x = A x + P x) (heA : ∀ x, e (A x) = e x)
    (hSupp : ∀ x y, scaledKernel a hL u (D x) (D y) = scaledKernel a hL u x y)
    (hPP : ∀ x y, scaledKernel a hL u (P x) (P y) = 0)
    (hCross : SquareBound b ((scaledKernel a hL u).bilinearComp P (A-e)) ε)
    (hU : ‖U.adjoint‖ ≤ 1) (hA : ‖A‖ ≤ 1) (hP : ‖P‖ ≤ 1) (he : ‖e‖ ≤ 1)
    (hUd : ‖U.adjoint-A‖ ≤ δ) (hV : ‖V u-u‖ ≤ δ) :
    SquareBound b (slotKernelResidual a hL U V P e u).B (|1/(2*c.hbar)| *(4*S*δ+2*ε+G*δ)) := by
  have hCore := slot_square_residual_core hSmall (kernelSymm a hL u) D P A e U.adjoint
    hD heA hSupp hPP hCross hU hA hP he hUd
  have h := (hCore.sub (slot_kernel_input_difference a hL b G hG u V δ hV)).smul (1/(2*c.hbar))
  apply h.congr
  intro x y
  change (1/(2*c.hbar)) * ((scaledKernel a hL u (U.adjoint x) (U.adjoint y) -
    scaledKernel a hL u x y + (scaledKernel a hL u (P x) (e (U.adjoint y)) +
      scaledKernel a hL u (P y) (e (U.adjoint x)))) -
    (scaledKernel a hL (V u) x y - scaledKernel a hL u x y)) =
      (1/(2*c.hbar)) * (scaledKernel a hL u (U.adjoint x) (U.adjoint y)-scaledKernel a hL (V u) x y) +
      (1/(2*c.hbar)) * (scaledKernel a hL u (P x) (e (U.adjoint y)) +
        scaledKernel a hL u (P y) (e (U.adjoint x)))
  ring

end QG.Scalar.Measurements.Area.Synthesis
