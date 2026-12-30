import QG.Scalar.Laboratory.Communication.Probes.ListLimit
import QG.Scalar.Laboratory.Communication.Probes.ListLinear
import QG.Scalar.Laboratory.Communication.Probes.ListWick

/-! The open Wick products meet the ordinary momentum test before
applying the common time and spatial multipliers. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {cut : ShearCut} {K : Shell 3 → Spins 3 → ℂ} {C : ℝ}
    (hC : 0 < C) (hK : ∀ s, Measurable fun k => K k s)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0)

include hC hK hlog hzero

theorem cubicList_control (R : Smoothing) (j : Index) (a : Bool) (s : Spins 3) (e b : Bool) :
    ListControl ![a,e,b] (cubicList c K R j a s e b) := by
  obtain ⟨hm,hl⟩ := cubicList_limit (c := c) hK R j a s e b
  obtain ⟨A,hA,hLinear⟩ := listLinear c R
  obtain ⟨B,hB,hPair⟩ := listWick (c := c) hC hlog hzero R
  refine ⟨hm,hl,A * B, by positivity, ?_⟩
  intro n q
  let z := labSplitWickMode c K 1 0 s (labSplitProbeProfile R n) e b (q 1,q 2)
  rw [cubicList, norm_mul, Fin.prod_univ_three]
  by_cases hz : z = 0
  · unfold z at hz
    rw [hz, norm_zero, mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg
      (mul_nonneg (logTail_pos _).le (logTail_pos _).le) (logTail_pos _).le)
  obtain ⟨hp,hs⟩ := hPair s e b n (q 1) (q 2)
  have h := hLinear j a n q ![a,e,b] (hs hz).1 (hs hz).2
  exact (mul_le_mul h hp (norm_nonneg _) ((norm_nonneg _).trans h)).trans_eq (by ring)

theorem quarticList_control (R : Smoothing) (s : Spins 3) (e b : Bool) (t : Spins 3) (d a : Bool) :
    ListControl ![e,b,d,a] (quarticList c K R s e b t d a) := by
  obtain ⟨hm,hl⟩ := quarticList_limit (c := c) hK R s e b t d a
  obtain ⟨B,hB,hPair⟩ := listWick (c := c) hC hlog hzero R
  refine ⟨hm,hl,B * B, by positivity, ?_⟩
  intro n q
  have hp := (hPair s e b n (q 0) (q 1)).1
  have ht := (hPair t d a n (q 2) (q 3)).1
  rw [quarticList, norm_mul]
  refine (mul_le_mul hp ht (norm_nonneg _) ((norm_nonneg _).trans hp)).trans ?_
  have hn : 0 ≤ ∏ i, logTail (q i) :=
    Finset.prod_nonneg (fun _ _ => (logTail_pos _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (mul_nonneg hB hB)
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))) hn)
  rw [Fin.prod_univ_four]
  exact le_of_eq (by ring)

end QG.Scalar.Measurements.Laboratory
