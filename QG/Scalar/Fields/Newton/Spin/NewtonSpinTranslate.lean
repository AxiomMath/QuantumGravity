import QG.Scalar.Fields.Newton.Spin.NewtonSpinSeries
import QG.Scalar.Fields.Newton.Spin.NewtonSpinShift
import QG.Scalar.Fields.Newton.Spin.NewtonShellDilation

/-! The exact displaced, dilated coherent pairing of the spin series. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering

set_option autoImplicit false
set_option synthInstance.maxSize 4096

set_option maxHeartbeats 1600000 in
/-- On the displaced and dilated coherent column, normalization of the spin
series and its adjoint rescales the two indicated labels exactly. -/
theorem newton_spin_translate {H : Hilbert} (S : Sectors H) (h : ℝ) {t : ℝ} (ht : 0 < t)
    {V : Set Space3} (hV : MeasurableSet V) {m n : ℕ} (B : NewtonSpin n →L[ℂ] NewtonSpin m)
    {u r : ℝ} (hu : 0 < u) (hr : 0 < r) {f g k : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (hk : Amplitude k)
    (v : movingEnergyCore (S.jointEnergy t 1))
    (hv : v.val = S.displacement (r • f) (S.scaling u (S.expVec k))) :
    let D := S.displacement (r • f)
    let β := ((r : ℂ)⁻¹) ^ (m + n)
    let X := fun (i : ℕ) {p : Amp} (hp : Amplitude p) =>
      newtonSpinProduct i (newton_indicator_amp hV
        (amplitude_add hf (line_valid (dilate_valid hu hp) r⁻¹)))
    ⟪D (S.scaling u (S.expVec g)),
      β • (newtonSpinSeries S h ht hV B v + newtonSpinSeries S h ht hV B.adjoint v)⟫_ℂ =
      (⟪X m hg, B (X n hk)⟫_ℂ + conj (⟪X m hk, B (X n hg)⟫_ℂ)) *
        Complex.exp (pairAmp g k) := by
  intro D β X
  let a (p : Amp) := r • f + dilate u p
  let c (p : Amp) := shiftCoeff (r • f) (dilate u p)
  have ha {p : Amp} (hp : Amplitude p) : Amplitude (a p) :=
    amplitude_add (line_valid hf r) (dilate_valid hu hp)
  have hExp {p : Amp} (hp : Amplitude p) :
      D (S.scaling u (S.expVec p)) = c p • S.expVec (a p) := by
    rw [S.scalingLaw u hu p hp]
    exact S.ordinary (line_valid hf r) (dilate_valid hu hp)
  have hc : c k ≠ 0 := Complex.exp_ne_zero _
  let w : movingEnergyCore (S.jointEnergy t 1) := (c k)⁻¹ • v
  have hw : w.val = S.expVec (a k) := by
    change (c k)⁻¹ • v.val = _
    rw [hv, hExp hk, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hvw : v = c k • w := by
    rw [show w = (c k)⁻¹ • v from rfl, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hUnit : conj (c g) * (c k * ⟪S.expVec (a g), S.expVec (a k)⟫_ℂ) =
      ⟪S.expVec g, S.expVec k⟫_ℂ := by
    rw [← inner_smul_right, ← inner_smul_left, ← hExp hg, ← hExp hk,
      D.inner_map_map, (S.scaling u).inner_map_map]
  let P (i : ℕ) {p : Amp} (hp : Amplitude p) :=
    newtonSpinProduct i (newton_indicator_amp hV (ha hp))
  have hEntry {i j : ℕ} (A : NewtonSpin j →L[ℂ] NewtonSpin i) :
      ⟪D (S.scaling u (S.expVec g)), newtonSpinSeries S h ht hV A v⟫_ℂ =
        ⟪P i hg, A (P j hk)⟫_ℂ * ⟪S.expVec g, S.expVec k⟫_ℂ := by
    rw [hExp hg, hvw, map_smul, inner_smul_left, inner_smul_right,
      newtonSpinSeries_coherent S h ht hV A (ha hg) (ha hk) w hw]
    change conj (c g) *
      (c k * (⟪P i hg, A (P j hk)⟫_ℂ * ⟪S.expVec (a g), S.expVec (a k)⟫_ℂ)) = _
    rw [← hUnit]
    ring
  let α : ℂ := (r : ℂ)⁻¹
  have hα : conj α = α := by
    change conj ((r : ℂ)⁻¹) = (r : ℂ)⁻¹
    rw [map_inv₀, Complex.conj_ofReal]
  have hScale (i : ℕ) {p : Amp} (hp : Amplitude p) : α ^ i • P i hp = X i hp := by
    change ((r : ℂ)⁻¹) ^ i • P i hp = X i hp
    rw [inv_pow]
    exact newton_spin_rescale hV i hf (dilate_valid hu hp) hr
  have hRescale {i j : ℕ} (A : NewtonSpin j →L[ℂ] NewtonSpin i) :
      α ^ (i + j) * ⟪P i hg, A (P j hk)⟫_ℂ = ⟪X i hg, A (X j hk)⟫_ℂ := by
    rw [← hScale i hg, ← hScale j hk, map_smul, inner_smul_left,
      inner_smul_right, map_pow, hα, pow_add, mul_assoc]
  calc
    _ = (α ^ (m + n) * ⟪P m hg, B (P n hk)⟫_ℂ +
        α ^ (n + m) * ⟪P n hg, B.adjoint (P m hk)⟫_ℂ) * ⟪S.expVec g, S.expVec k⟫_ℂ := by
      rw [inner_smul_right, inner_add_right, hEntry B, hEntry B.adjoint, add_comm n m]
      change α ^ (m + n) * _ = _
      ring
    _ = _ := by
      rw [hRescale B, hRescale B.adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_conj_symm (B (X n hg)) (X m hk), S.coherent_pair hg hk]

end QG.Scalar.Fields
