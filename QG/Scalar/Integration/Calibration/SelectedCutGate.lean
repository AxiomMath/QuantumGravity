import QG.Scalar.Integration.Calibration.SelectedGaussianGateColumns
import QG.Scalar.Integration.Calibration.CutWeylEnergyPolynomial

/-! The ordinary mass gate uses the full coherent drift of the selected
cut Weyl. The quadratic Wick action remains on the original columns. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson QG.Scalar.Fields QG.Spectral

/-- The normalized ordinary center includes the configuration drift
from the linear coefficient of the original cut Wick multiplier. -/
def selectedCutCenter {c : Constants} (E : Shear c) (L : ℝ) (g : Amp) : Amp :=
  L⁻¹ • dilate L⁻¹ (cutWeylOrdinaryLabel E g)

/-- After the original recentering, keep the quadratic Wick action and
undo the physical dilation on that exact column. -/
def selectedCutResidual {c : Constants} (E : Shear c) {H : Hilbert}
    (S : Sectors H) (B : WhiteBasis) (L : ℝ) (g s : Amp) : Unitary H H :=
  (((S.fock c.hbar).D s).trans
    ((E.form (shift g)).quadraticPart.action S B (-1 / c.hbar))).trans (S.scaling L).symm

/-- The original cut-Weyl word equals its full coherent displacement
acting on the same centered column, with one phase common to all
columns. The statement is before the registered field and energy maps. -/
theorem selectedCut_centeredWord {c : Constants} (E : Shear c) {H : Hilbert}
    (S : Sectors H) (B : WhiteBasis) {L : ℝ} (hL : 0 < L)
    {g : Amp} (hg : Amplitude g) (s : Amp) :
    ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ u : H.E,
      E.W S B g ((S.fock c.hbar).D s u) =
        γ • S.scaling L (S.displacement (L • selectedCutCenter E L g)
          (selectedCutResidual E S B L g s u)) := by
  let P := E.form (shift g)
  let τ : ℝ := -1 / c.hbar
  let a := configuration (P.drift τ)
  have hCenter : L • selectedCutCenter E L g =
      dilate L⁻¹ (cutWeylOrdinaryLabel E g) := by
    rw [selectedCutCenter, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  refine ⟨Recognition.wave τ P.r * ordinaryPhase g a, ?_, fun u => ?_⟩
  · simp [Recognition.waveNorm, ordinaryPhase, Complex.norm_exp, Complex.mul_re]
  · have hLabel : Amplitude (cutWeylOrdinaryLabel E g) := amplitude_add hg (config_valid _)
    rw [hCenter, S.scaling_displacement hL (dilate_valid (inv_pos.mpr hL) hLabel),
      dilate_inverse hL]
    change E.W S B g ((S.fock c.hbar).D s u) =
      (Recognition.wave τ P.r * ordinaryPhase g a) •
        S.displacement (cutWeylOrdinaryLabel E g)
          (S.scaling L ((S.scaling L).symm
            (P.quadraticPart.action S B τ ((S.fock c.hbar).D s u))))
    rw [LinearIsometryEquiv.apply_symm_apply, E.W_apply, Shear.twist,
      WickForm.action_split, map_smul]
    change Recognition.wave τ P.r • S.displacement g
      (S.displacement a (P.quadraticPart.action S B τ ((S.fock c.hbar).D s u))) = _
    rw [S.displacement_mul hg (config_valid _), smul_smul]
    rfl

/-- The fitted row sandwiched by the selected ordinary gate can be
evaluated on the exact centered columns. The common cut-Weyl phase
cancels in every matrix entry, including distinct bra and ket columns. -/
theorem selectedCut_gated_pair {c : Constants} {x : Realized c} (E : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) {g : Amp} (hg : Amplitude g) (s : Amp)
    (χ : ℝ → ℝ) (K : Op x.H)
    (T : Module.End ℂ (movingEnergyCore (S.fock c.hbar).energy))
    (hT : ∀ v,
      (T v).1 = (S.displacement (L • selectedCutCenter E L g)).symm
        ((S.scaling L).symm (freeWindow x χ
          (S.scaling L (S.displacement (L • selectedCutCenter E L g) v.1)))))
    {u v : x.H.E} (hu : selectedCutResidual E S B L g s u ∈
      movingEnergyCore (S.fock c.hbar).energy)
    (hv : selectedCutResidual E S B L g s v ∈
      movingEnergyCore (S.fock c.hbar).energy) :
    let U := (S.displacement (L • selectedCutCenter E L g)).trans (S.scaling L)
    let A := freeWindow x χ
    ⟪A (E.W S B g (x.F.D s u)), K (A (E.W S B g (x.F.D s v)))⟫_ℂ =
      ⟪U (T ⟨_, hu⟩).1, K (U (T ⟨_, hv⟩).1)⟫_ℂ := by
  intro U A
  obtain ⟨γ, hγ, hWord⟩ := selectedCut_centeredWord E S B hL hg s
  have hGate {w : x.H.E} (hw : selectedCutResidual E S B L g s w ∈
      movingEnergyCore (S.fock c.hbar).energy) :
      A (E.W S B g (x.F.D s w)) = γ • U (T ⟨_, hw⟩).1 := by
    change freeWindow x χ (E.W S B g (x.F.D s w)) = _
    rw [show x.F.D s w = (S.fock c.hbar).D s w by rw [hF], hWord w, map_smul, hT]
    simp only [U, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [hGate hu, hGate hv, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
  have hγ' : starRingEnd ℂ γ * γ = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hγ]
    norm_num
  rw [hγ', one_mul]

/-- Transfer the ordered two-sided expansion to the original cut-Weyl
pairing. The middle insertion is realized on the same moving domain.
The graph loss is measured on the right input before either gate. -/
theorem selectedCut_gated_pair_error {c : Constants} {x : Realized c} (E : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) {g : Amp} (hg : Amplitude g) (s : Amp)
    (χ : ℝ → ℝ) (K : Op x.H) (hχ : IsSelfAdjoint (freeWindow x χ))
    (T V P : Module.End ℂ (movingEnergyCore (S.fock c.hbar).energy))
    (hT : ∀ v,
      (T v).1 = (S.displacement (L • selectedCutCenter E L g)).symm
        ((S.scaling L).symm (freeWindow x χ
          (S.scaling L (S.displacement (L • selectedCutCenter E L g) v.1)))))
    (hV : ∀ v, S.scaling L (S.displacement (L • selectedCutCenter E L g) (V v).1) =
      K (S.scaling L (S.displacement (L • selectedCutCenter E L g) v.1)))
    {q : ℕ} {e : ℝ} (hR : movingCoreBound (T * V * T - P) 0 q e)
    {u v : x.H.E} (hu : selectedCutResidual E S B L g s u ∈
      movingEnergyCore (S.fock c.hbar).energy)
    (hv : selectedCutResidual E S B L g s v ∈
      movingEnergyCore (S.fock c.hbar).energy) :
    let A := freeWindow x χ
    let u' : movingEnergyCore (S.fock c.hbar).energy := ⟨_, hu⟩
    let v' : movingEnergyCore (S.fock c.hbar).energy := ⟨_, hv⟩
    ‖⟪A (E.W S B g (x.F.D s u)), K (A (E.W S B g (x.F.D s v)))⟫_ℂ -
      ⟪u'.1, (P v').1⟫_ℂ‖ ≤ ‖u‖ * (e * ‖movingCorePower (S.fock c.hbar).energy q v'‖) := by
  intro A u' v'
  let U := (S.displacement (L • selectedCutCenter E L g)).trans (S.scaling L)
  have hA (w : movingEnergyCore (S.fock c.hbar).energy) : U (T w).1 = A (U w.1) := by
    rw [hT]
    simp only [U, A, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  have hK (w : movingEnergyCore (S.fock c.hbar).energy) : U (V w).1 = K (U w.1) := hV w
  have hPair : ⟪U (T u').1, K (U (T v').1)⟫_ℂ = ⟪u'.1, ((T * V * T) v').1⟫_ℂ := by
    rw [← U.inner_map_map u'.1, Module.End.mul_apply, Module.End.mul_apply, hA (V (T v')), hK,
      hA u', ← ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hχ]
  have hDiff : ‖((T * V * T - P) v').1‖ ≤ e * ‖movingCorePower
      (S.fock c.hbar).energy q v'‖ := by
    have h0 (w : movingEnergyCore (S.fock c.hbar).energy) :
        movingCorePower (S.fock c.hbar).energy 0 w = w.1 := by
      apply graphUnique (movingCorePower_graph _ 0 w)
      simpa only [Nat.cast_zero] using (powerZero (S.fock c.hbar).energy w.1 w.1).mpr rfl
    simpa only [h0] using hR v'
  rw [selectedCut_gated_pair E S B hF hL hg s χ K T hT hu hv, hPair, ← inner_sub_right]
  exact (norm_inner_le_norm (𝕜 := ℂ) u'.1 (((T * V * T - P) v').1)).trans
    (by simpa only [u', LinearIsometryEquiv.norm_map] using
      mul_le_mul_of_nonneg_left hDiff (norm_nonneg u'.1))

end QG.Scalar.Integration
