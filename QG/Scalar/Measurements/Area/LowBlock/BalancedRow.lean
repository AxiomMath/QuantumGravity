import QG.Scalar.Measurements.Area.LowBlock.ShellRow
import QG.Scalar.Measurements.Area.LowBlock.PacketSum

/-! One angular row synthesized on disjoint bands, with both legs in
the infrared residual and the exact two-moment annihilation identity. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.LowBlock

open ScalarModel ScalarModel.BH ScalarModel.Null Boson Barriers QG.Scalar.Laboratory Exterior Synthesis
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 768

variable {c : Constants}

/-- All rows use the same number of shells. The coefficients for a row
can depend on the target, but both legs use the same balancing vector. -/
theorem exists_balanced_row (shear : Shear c) :
    ∃ A : ℝ, ∀ a ≥ A, ∀ {L R : ℝ}, a^400 ≤ R → ∀ hL : 0 < L,
      ∀ {ι : Type} [Fintype ι] {t : ι → ℝ} (b : ∀ p, BandScale shear.cut L R (t p)),
      (∀ p q, p ≠ q → ∀ x, bandBox R (t p) x → ¬bandCore (t q) x) →
      ∀ j : ModeIndex, (j.degree : ℝ) ≤ a → ∀ y : realFrameSpace, ‖y‖ ≤ 1 →
      let m := ⌈a^8⌉₊
      let M := ⌈a^16⌉₊
      let d := jointDegree m
      Fintype.card (RestrictionIndex d M) < Fintype.card ι →
      ∃ (v : ι → ℝ) (w : ι → PairTerm d → ℝ),
        (∀ p, |v p| ≤ 1) ∧
        (∀ p e, |v p * w p e| ≤ Real.exp (((m : ℝ)+2+1/64)*R)) ∧
        (∀ e : PairTerm d,
          let A := whiteInfraredResidual (lowRadius R) M
          let r := packetSum b v none e.2.1
          let u := packetSum b (fun p => v p * w p e) (some e.1) e.2.2
          A r = r ∧ A u = u) ∧
        (∀ e : PairTerm d, ∀ x z, scaledKernel shear hL (packetSum b v none e.2.1)
          (whiteMomentProjection (lowRadius R) M x) (whiteMomentProjection (lowRadius R) M z) = 0) ∧
        (∀ (l : ModeIndex) (s : ℕ), (l ≠ j ∨ s ≤ m) →
          (∑ e : PairTerm d, scaledShear shear hL (packetSum b v none e.2.1)
            (packetSum b (fun p => v p * w p e) (some e.1) e.2.2)
            (whiteMomentGenerator (lowRadius R) l s)) =
          if l = j then ⟪radialMoment a s, whiteRadialEquiv y j⟫_ℝ else 0) := by
  obtain ⟨A,hA⟩ := exists_shellRow shear
  refine ⟨A,?_⟩
  intro a ha L R hR hL ι inst t b hsep j hj y hy m M d hcard
  choose w hw hfit using fun p => hA a ha hR (b p) j hj y hy
  obtain ⟨v,hn,hv₁,hv₂,hv₃⟩ := exists_balanced_weights shear hL b w hcard
  refine ⟨v,w,balanced_abs hn,?_,fun e => ⟨hv₁ e.2.1,hv₂ e⟩,fun e => hv₃ e.2.1,?_⟩
  · intro p e
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (balanced_abs hn p)).trans (hw p e)
  · intro l s hs
    simp_rw [fun e : PairTerm d => packetSum_diagonal shear hL b hsep v
      (fun p => w p e) e.2.1 (some e.1) e.2.2]
    rw [Finset.sum_comm]
    calc
      _ = ∑ p, (v p)^2 * (if l = j then ⟪radialMoment a s, whiteRadialEquiv y j⟫_ℝ else 0) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.mul_sum]
        exact congrArg ((v p)^2 * ·) (hfit p l s hs)
      _ = _ := by rw [← Finset.sum_mul, hn, one_mul]

end QG.Scalar.Measurements.Area.LowBlock
