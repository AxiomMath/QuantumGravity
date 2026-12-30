import QG.Scalar.Scattering.DatedPackets.DatedTensorLab
import QG.Scalar.Scattering.DatedPackets.DatedTensorPullback

/-! The comoving TT join on an arbitrary fixed annulus. The threshold
is independent of the amplitudes, both marks and the free flight. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition QG.Scalar.Integration.RegisteredSplitting

variable {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {Z : Unitary x.H x.H}
    {U : Fin 2 → ℕ → Op x.H} {Γ : Fin 2 → Spectrum x.H}

variable {T B : Op x.H} {b : ℕ} {E r R L : ℝ}

/-- Transport a Cartesian annulus in the almost-everywhere sense. -/
theorem datedBand_dilation {f : Amp} (hL : 0 < L) (hf : inBand r R f) :
    inBand (r/L) (R/L) (dilate L f) := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hf]
    with k hk hout
  have hs : ‖L • k‖ ∉ Icc r R := by
    intro hk'
    rw [mem_Icc, norm_smul, Real.norm_of_nonneg hL.le, mul_comm] at hk'
    exact hout ⟨(div_le_iff₀ hL).mpr hk'.1,(le_div_iff₀ hL).mpr hk'.2⟩
  funext i
  simp [dilate, hk hs]

theorem datedBand_flight {f : Amp} (t : ℝ) (hf : inBand r R f) :
    inBand r R (freeFlight t f) := by
  filter_upwards [hf] with k hk hout
  funext i
  simp [freeFlight, hk hout]

theorem datedTensor_flight {f : Amp} (t : ℝ) (hf : TensorOnly f) :
    TensorOnly (freeFlight t f) := by
  filter_upwards [hf] with k hk
  simp [freeFlight, hk]

theorem datedTensor_dilate {f : Amp} (hL : 0 < L) (hf : TensorOnly f) :
    TensorOnly (dilate L f) := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hf]
    with k hk
  simp [dilate, hk]

/-- At any fixed annulus the full ordered join is the scaled kernel
with the two independent shear coefficients and the common adjoint. -/
theorem DatedGapSum.join (p : Packets x) (hB : DatedGapSum x S Γ b E B)
    (hE : 0 < E) (hd : 25 ≤ w.d) (h : Scheduled W j₀ w)
    (hF : x.F = S.fock c.hbar)
    (hU : ∀ i, w.DatedWindow C (ramp c) (profile c) S (U i))
    (hLimit : ∀ i, w.DatedLimit x S i (U i) (Γ i))
    (hT : OrderedVertex S (lateShear c) T) (white : WhiteBasis)
    (hr : 0 < r) :
    ∀ᶠ L : ℝ in atTop, ∀ f g, Amplitude f → Amplitude g → TensorOnly f → TensorOnly g →
      inBand r R f → inBand r R g → ∀ l m δ : ℂ,
        DatedTensorWave x (lateShear c).cut (datedGapCut c W j₀ w.d)
          L (l*(6/c.hbar)) (m*(6/c.hbar)) (δ*(c.hbar : ℂ)⁻¹) f g
          ((L : ℂ) • (S.scaling L).symm
            (datedTensorVector p S T B l m δ (dilate L f) (dilate L g))) := by
  obtain ⟨e, he, hLab⟩ := hB.lab p hE hd h hF hU hLimit hT white
  filter_upwards [eventually_ge_atTop (R/e), eventually_gt_atTop (0 : ℝ)]
    with L hlarge hL f g hf hg tf tg hbf hbg l m δ
  have hR : R / L ≤ e := (div_le_iff₀ hL).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ he).mp hlarge)
  exact DatedTensorWave.pullback hF hL
    (hLab (div_pos hr hL) hR (dilate_valid hL hf) (dilate_valid hL hg)
      (datedTensor_dilate hL tf) (datedTensor_dilate hL tg)
      (datedBand_dilation hL hbf) (datedBand_dilation hL hbg) l m δ)

end QG.Scalar.Scattering
