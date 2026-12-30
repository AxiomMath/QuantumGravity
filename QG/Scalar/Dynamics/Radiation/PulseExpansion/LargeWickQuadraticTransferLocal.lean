import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickQuadraticTransfer
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourLocalContact

/-! Energy transfer at the literal radial indicator used for each quadratic shell. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Removal Scattering Fields

set_option autoImplicit false

/-- The centre cut to the physical annulus of shell `n` adds at most its
upper one-mode energy to the transfer of the uncompressed shell action. -/
theorem idealColourQuadratic_localCenter_energy_transfer
    {H : Hilbert} {c : Constants} {N : ℕ} (S : Sectors H)
    (w : SplittingWindows N c) (n : ℕ)
    {T : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E}
    {R : Op H} (hT : IdealColourGraphBound S c T) (hSymbol : IdealColourCoherentSymbol S T R)
    (hSym : ∀ u v : (idealColourEnergyPower S c).domain,
      ⟪T u, (v : H.E)⟫_ℂ = ⟪(u : H.E), T v⟫_ℂ)
    {a : ℝ} (hTransfer : ∀ (D : ℝ) (v : (idealColourEnergyPower S c).domain),
      (S.fock c.hbar).energy.P (Iic D) (v : H.E) = (v : H.E) →
      (S.fock c.hbar).energy.P (Iic (D+a)) (T v) = T v)
    {X : Amp} (hX : Amplitude X) {D : ℝ} (v : (idealColourEnergyPower S c).domain)
    (hv : (S.fock c.hbar).energy.P (Iic D) (v : H.E) = (v : H.E)) :
    let hLocal := idealColourLocalCenter_amplitude w n hX
    let Q := idealColourQuadratic S c T hLocal.1 hLocal.2
    (S.fock c.hbar).energy.P (Iic (D+a+c.hbar*(6/idealColourCutRadius w n))) (Q v) = Q v := by
  intro hLocal Q
  let r := idealColourCutRadius w n
  let l := wickVertexDyadicStageLength (w.J n)
  have hr : 0 < r := zero_lt_one.trans_le (idealColourCut_radius_one w n)
  have hl : 0 < l := zero_lt_one.trans_le (idealColourCut_stage w n).1
  have hSupp (k : Space3) (hk : idealColourLocalCenter w n X k ≠ 0) :
      ‖k‖ ∈ Icc (1/(24*r*l)) (6/r) := by
    by_contra h
    apply hk
    exact indicator_of_notMem (show k ∉ idealColourLocalRegion w n from h) _
  refine idealColourQuadratic_energy_transfer hLocal.1 hLocal.2 hT hSymbol hSym hTransfer
    (by positivity : 0 < 1/(24*r*l)) hSupp ?_ v hv
  exact ae_of_all _ fun k hk => mul_le_mul_of_nonneg_left (hSupp k hk).2 c.quantum.le

end QG.Scalar.Dynamics.Radiation
