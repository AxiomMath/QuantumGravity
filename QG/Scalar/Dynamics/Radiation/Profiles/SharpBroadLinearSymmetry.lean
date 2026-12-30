import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadParts

/-! Symmetry of the quadratic remainder and its vanishing real work. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

set_option quotPrecheck false in
local notation "EnergyCore[" c "]" => movingEnergyCore (completedSectors.fock (Constants.hbar c)).energy

/-- Subtracting the real scalar and the common Stone generator preserves
symmetry on the common energy core. -/
theorem BroadLinearPart.symmetric {c : Constants} {P Q : Module.End ℂ EnergyCore[c]}
    {α : ℝ} {g : Amp} (h : BroadLinearPart c P Q α g) (hP : LinearMap.IsSymmetric P) :
    LinearMap.IsSymmetric Q := by
  intro u v
  obtain ⟨G, x, hG, hx, hu⟩ := h.2 u
  obtain ⟨G', y, hG', hy, hv⟩ := h.2 v
  have hyG : Graph G.operator v.1 y := (hG.2 _ _).mp ((hG'.2 _ _).mpr hy)
  have hPair := symmetricPair (symmetricOfSelfAdjoint (G.real id measurable_id)) hx hyG
  have hPu : ⟪(P u).1, v.1⟫_ℂ = ⟪u.1, (P v).1⟫_ℂ := hP u v
  have hLeft := congrArg (fun z : completedHilbert.E => ⟪z, v.1⟫_ℂ) hu
  have hRight := congrArg (fun z : completedHilbert.E => ⟪u.1, z⟫_ℂ) hv
  simp only [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, inner_sub_left,
    inner_add_left] at hLeft
  simp only [← Complex.coe_smul, inner_smul_right, inner_sub_right, inner_add_right] at hRight
  rw [hPu, hPair] at hLeft
  have hScalar : ((-1 / c.hbar : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero (by norm_num) c.quantum.ne')
  exact sub_right_inj.mp (mul_left_cancel₀ hScalar (hLeft.trans hRight.symm))

local instance (H : Hilbert) : InnerProductSpace ℝ H.E :=
  InnerProductSpace.rclikeToReal ℂ H.E

/-- Both the pulled-back Stone column and the symmetric quadratic term
have zero real work after multiplication by the imaginary clock. -/
theorem broad_local_work {H : Hilbert} (S : Unitary H H) (F : Spectrum H)
    {E : Spectrum H} {Q : Module.End ℂ (movingEnergyCore E)} (hQ : LinearMap.IsSymmetric Q)
    {v : movingEnergyCore E} {z : H.E} (h : Graph F.operator (S v.1) z) (κ : ℝ) :
    ⟪v.1, (Complex.I * (κ : ℂ)) • (S.symm z + (Q v).1)⟫_ℝ = 0 := by
  have hStone : (⟪v.1, S.symm z⟫_ℂ).im = 0 := by
    rw [← S.inner_map_map v.1 (S.symm z), S.apply_symm_apply]
    have hSym := symmetricPair (symmetricOfSelfAdjoint (F.real id measurable_id)) h h
    exact RCLike.conj_eq_iff_im.mp ((inner_conj_symm (𝕜 := ℂ) z (S v.1)).trans hSym)
  have hQuad : (⟪v.1, (Q v).1⟫_ℂ).im = 0 := hQ.im_inner_self_apply v
  rw [real_inner_eq_re_inner ℂ, inner_smul_right, mul_assoc]
  change (Complex.I * ((κ : ℂ) * ⟪v.1, S.symm z + (Q v).1⟫_ℂ)).re = 0
  simp [Complex.mul_re, Complex.mul_im, hStone, hQuad]

end QG.Scalar.Dynamics.Radiation
