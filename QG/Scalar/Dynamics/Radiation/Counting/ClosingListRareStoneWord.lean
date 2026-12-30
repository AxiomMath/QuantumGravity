import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
import QG.Scalar.Fields.Returns.Closing.RareReturnStoneTaylor

/-! Finite-word Taylor remainders from the actual signed kick rows. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private stone_zero from QG.Scalar.Fields.Returns.Closing.RareReturnStoneTaylor

variable {c : Constants} {x : Realized c}

/-- A fixed physical kick amplitude before multiplying by the strength. -/
def closingListStoneAmplitude (c : Constants) (L : ℝ) (z : Label) : Amp :=
  L • dilate L (amplitude c.hbar z)

/-- At each kick retain exactly the second vacuum column and the generator
on the already reached first variation. The latter includes the signed
waits of the prefix. -/
inductive ClosingListStoneRows (w : Field x) (L : ℝ) : History → x.H.E → ℝ → Prop
  | nil : ClosingListStoneRows w L [] 0 0
  | snoc {d : History} {v y z₀ z₁ : x.H.E} {K : ℝ} (z : Label) (T : ℝ)
      (prev : ClosingListStoneRows w L d v K)
      (vac : Graph (w.Φ (closingListStoneAmplitude c L z)).operator x.o y)
      (second : Graph (w.Φ (closingListStoneAmplitude c L z)).operator y z₀)
      (cross : Graph (w.Φ (closingListStoneAmplitude c L z)).operator v z₁) :
      ClosingListStoneRows w L (d ++ [(z, T)])
        (x.wait (L*T) (v+Complex.I • y)) (K+‖z₀‖/2+‖z₁‖)

private theorem closingList_stone_singleton (w : Field x) (L b : ℝ) (z : Label) (T : ℝ) (v : x.H.E) :
    exitRun w [(z,T)] L b v = x.wait (L*T) (w.W (b • closingListStoneAmplitude c L z) v) := by
  change x.wait (L*T) (w.W (L • dilate L (amplitude c.hbar (b • z))) v) = _
  congr 3
  funext k i
  simp only [closingListStoneAmplitude, amplitude_smul_label, dilate, Pi.smul_apply, Complex.real_smul]
  ring

/-- The original physical word has a signed quadratic remainder. The
prefix remainders pass through the actual unitary kicks and waits. -/
theorem closingList_stoneWord_taylor (w : Field x) {L : ℝ} (hL : 0 < L)
    {d : History} {v : x.H.E} {K : ℝ} (h : ClosingListStoneRows w L d v K) (b : ℝ) :
    ‖exitRun w d L b x.o-x.o-(b : ℂ) • v‖ ≤ K*b^2 := by
  induction h with
  | nil =>
    rw [closingList_exit_nil]
    simp only [sub_self, smul_zero, norm_zero, zero_mul, le_rfl]
  | @snoc d v y z₀ z₁ K z T hPrev hVac hSecond hCross ih =>
    let g := closingListStoneAmplitude c L z
    let U := fun t : ℝ => w.W (t • g)
    let P := x.wait (L*T)
    let e := exitRun w d L b x.o-x.o-(b : ℂ) • v
    have hg : Amplitude g := line_valid (dilate_valid hL (amplitude_valid c.quantum z)) L
    have hStone := w.physical g hg
    have hZero : P x.o = x.o := x.D.S.stationary _
    rw [closingList_exit_append, closingList_stone_singleton]
    change ‖P (U b (exitRun w d L b x.o))-x.o-(b : ℂ) • P (v+Complex.I • y)‖ ≤ _
    have hCarry : P (U b (exitRun w d L b x.o)-x.o-(b : ℂ) • (v+Complex.I • y)) =
        P (U b (exitRun w d L b x.o))-x.o-(b : ℂ) • P (v+Complex.I • y) := by
      rw [map_sub, map_sub, map_smul, hZero]
    rw [← hCarry, P.norm_map]
    have he :
        U b (exitRun w d L b x.o)-x.o-(b : ℂ) • (v+Complex.I • y) =
        U b e + (U b x.o-x.o-((b : ℂ)*Complex.I) • y) + (b : ℂ) • (U b v-v) := by
      simp only [e, map_sub, map_smul, smul_sub, smul_add, smul_smul]
      abel
    rw [he]
    have hVacT := rareReturn_stone_taylor hStone hVac hSecond b
    have hCrossT := rareReturn_stone_move hStone hCross 0 b
    rw [stone_zero hStone, sub_zero] at hCrossT
    calc
      _ ≤ ‖e‖+‖U b x.o-x.o-((b : ℂ)*Complex.I) • y‖+|b| *‖U b v-v‖ := by
        simpa only [LinearIsometryEquiv.norm_map, norm_smul, Complex.norm_real, Real.norm_eq_abs]
          using (norm_add_le (U b e+(U b x.o-x.o-((b : ℂ)*Complex.I) • y))
            ((b : ℂ) • (U b v-v))).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ K*b^2 + b^2/2*‖z₀‖ + |b| *(|b| *‖z₁‖) := by
        exact add_le_add (add_le_add ih hVacT) (mul_le_mul_of_nonneg_left hCrossT (abs_nonneg _))
      _ = _ := by rw [← sq_abs b]; ring

/-- Polynomial prices on these literal rows imply the uniform relative
Hilbert Taylor premise used by the signed doubling argument. -/
theorem closingList_stoneWord_spectral_taylor (w : Field x) {L : ℝ} (hL : 0 < L)
    (hVac : x.energyMap x.o = x.F.o) {d : History} {v : x.H.E} {K : ℝ}
    (h : ClosingListStoneRows w L d v K) :
    ∃ u : x.H.E, ∀ b : ℝ, ‖closingSpectralRun w d L b x.F.o-x.F.o-(b : ℂ) • u‖ ≤ K*b^2 := by
  let V := x.energyMap.trans (x.F.scaling L).symm
  have hv : V x.o = x.F.o := by
    change (x.F.scaling L).symm (x.energyMap x.o) = x.F.o
    rw [hVac, LinearIsometryEquiv.symm_apply_eq, ← x.Q.vacuum, scaling_vacuum x hL]
  refine ⟨V v, fun b => ?_⟩
  rw [closingSpectralRun_vacuum w d hVac hL b]
  change ‖V (exitRun w d L b x.o)-x.F.o-(b : ℂ) • V v‖ ≤ _
  have hCarry : V (exitRun w d L b x.o-x.o-(b : ℂ) • v) =
      V (exitRun w d L b x.o)-x.F.o-(b : ℂ) • V v := by
    rw [map_sub, map_sub, map_smul, hv]
  rw [← hCarry, V.norm_map]
  exact closingList_stoneWord_taylor w hL h b

end QG.Scalar.Dynamics.Radiation
