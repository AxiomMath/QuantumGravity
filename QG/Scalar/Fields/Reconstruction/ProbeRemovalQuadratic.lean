import QG.Scalar.Fields.Reconstruction.ProbeRemovalPair
import QG.Scalar.Fields.Reconstruction.ProbeRemovalLinear
import QG.Boson.Removal.Quadratic

/-! The exact Cut field symbol at the canonical infrared weight. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Removal
open private spinDifference spinDifference_sum from QG.Boson.Removal.Quadratic

variable {H : Hilbert} {c : Constants} (a : Shear c) (S : Sectors H)
  {s : ℝ} (hs : 0 ≤ s) (G : ℕ → Op H) (hG : ∀ m, IsSelfAdjoint (G m))
  (hw : InverseWaves S (leg c.hbar s) G)

include hs hG hw in
private theorem probeRemoval_realizes_spin (m : ℕ) :
    ∃ C > 0, ∀ f : Amp, Amplitude f → Amplitude (weightAmp (removalWeight) f) →
      ∀ i, Realizes S G m (spinDifference a f i)
        (C * normAmp (weightAmp (removalWeight) f)) := by
  obtain ⟨C,hC,hk⟩ := realizes_kernel S c.quantum hs G hG hw m
  obtain ⟨D,hD,hd⟩ := probeRemoval_spin_pair_symbols (m+1) a.C a.pos
  refine ⟨4 * C * Real.sqrt D, by positivity, ?_⟩
  intro f hf hfw i
  obtain ⟨K20,K11,K02,⟨h20, hc20, hn20⟩,⟨h11, hc11, hn11⟩,⟨h02, hc02, hn02⟩, he⟩ :=
    hd a.cut.first _ (a.measurable i) (fun k j => a.bound k i j) f hf hfw (i 0) (i 1) (i 2)
  let B := Real.sqrt D * normAmp (weightAmp (removalWeight) f)
  have hb : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have heq : B ^ 2 = D * normAmp (weightAmp (removalWeight) f) ^ 2 := by
    dsimp only [B]
    rw [mul_pow, Real.sq_sqrt hD.le]
  have r20 := hk (by decide : 2 + 0 ≤ 2) K20 hb h20 hc20 (hn20.trans_eq heq.symm)
  have r11 := hk (by decide : 1 + 1 ≤ 2) K11 hb h11 hc11 (hn11.trans_eq heq.symm)
  have r02 := hk (by decide : 0 + 2 ≤ 2) K02 hb h02 hc02 (hn02.trans_eq heq.symm)
  convert (r20.add (r11.smul (-2))).add r02 using 1
  · funext u v
    obtain ⟨hm,hn,hl⟩ := he u v
    rw [hm,hn,hl]
    rfl
  · simp only [norm_neg, Complex.norm_ofNat, B]
    ring

set_option maxHeartbeats 600000 in
include hs hG hw in
theorem probeRemoval_realizes_quadratic (m : ℕ) :
    ∃ C > 0, ∀ f : Amp, Amplitude f → Amplitude (weightAmp (removalWeight) f) →
      Realizes S G m (fun u v => (3 / (c.hbar : ℂ)) * a.A (shift f) (v-u) (v-u))
        (C * normAmp (weightAmp (removalWeight) f)) := by
  obtain ⟨C,hC,hr⟩ := probeRemoval_realizes_spin a S hs G hG hw m
  let p : ℂ := 3 / c.hbar
  have hp : p ≠ 0 := div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr c.quantum.ne')
  have hn : 0 < (Fintype.card (Spins 3) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨‖p‖ * (Fintype.card (Spins 3) * C), mul_pos (norm_pos_iff.mpr hp) (mul_pos hn hC), ?_⟩
  intro f hf hfw
  have hsum := realizes_sum (F := spinDifference a f) (B := fun _ => C * normAmp (weightAmp (removalWeight) f)) (hr f hf hfw)
  simp only [spinDifference_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [mul_assoc ‖p‖, mul_assoc (Fintype.card (Spins 3) : ℝ)]
  exact hsum.smul p

include hs hG hw in
theorem probeRemoval_realizes_symbol (m : ℕ) :
    ∃ C > 0, ∃ D > 0, ∀ f : Amp, Amplitude f → Amplitude (weightAmp (probeRemovalWeight (m+1)) f) →
      Amplitude (weightAmp (removalWeight) f) →
      Realizes S G m (a.symbol f) (C * normAmp (weightAmp (probeRemovalWeight (m+1)) f) +
        D * normAmp (weightAmp (removalWeight) f)) := by
  obtain ⟨C,hC,hl⟩ := probeRemoval_realizes_linear S c.quantum hs G hG hw m
  obtain ⟨D,hD,hq⟩ := probeRemoval_realizes_quadratic a S hs G hG hw m
  exact ⟨C, hC, D, hD, fun f hf hfm hf₀ => (hl f hf hfm).add (hq f hf hf₀)⟩

end QG.Scalar.Fields
