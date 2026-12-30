import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelDilation
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelLinear
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelPair

/-! `sp:II:dy:fit-theorem`. At a bounded positive dilation the raw edge tests retain the
inverse reserve factor. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open Scattering QG.Scalar.Laboratory Geometry.Dirichlet

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- Here the outside scalar is still in the mass profile. Undo the
reciprocal in the gradient rule before combining the ordered readings. -/
theorem orbit_higher_dilation {R : ℝ} (hR : 1 ≤ R) (k : ℕ) :
    ∃ K > (0:ℝ), ∀ {s : ℝ} (hs : 1 ≤ s), s ≤ R → ∀ {z : E} {f : E → ℝ} {D : ℝ},
      let T := newtonPhaseDilation (zero_lt_one.trans_le hs)
      NewtonKernelPair f → NewtonKernelJets k (T z) f D D D →
      NewtonKernelJets k z (f ∘ T) (K*D) (K*D) (K*D) := by
  obtain ⟨B,hB,dilate⟩ := newton_kernel_dilation R k
  have hr := zero_lt_one.trans_le hR
  refine ⟨R * max 1 B,by positivity,?_⟩
  intro s hs hUp z f D T hp hj
  have hPos := zero_lt_one.trans_le hs
  have h := (dilate hs hUp (x := z) hp hj).const_mul s
  have he : (fun y => s * (s⁻¹ * f (T y))) = f ∘ T :=
    funext fun _ => mul_inv_cancel_left₀ hPos.ne' _
  rw [he,abs_of_pos hPos] at h
  have hD := hj.nonneg
  have price {b : ℝ} (hb : b ≤ max 1 B) : s * (b * D) ≤ R * max 1 B * D := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hb hPos.le).trans
      (mul_le_mul_of_nonneg_right hUp (zero_le_one.trans (le_max_left _ _)))) hD
  refine h.mono (price (le_max_right _ _)) (price (le_max_right _ _)) (price ?_)
  split
  · exact le_max_left _ _
  · exact le_max_right _ _

end QG.Scalar.Dynamics.Einstein
