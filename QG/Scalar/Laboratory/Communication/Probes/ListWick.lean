import QG.Scalar.Laboratory.Communication.Probes.ListControl

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

theorem edge_one {k : Space3} (hk : ‖k‖ ≤ 2) : 1 ≤ 81 * logTail k := by
  refine le_trans ?_ (edge_le hk)
  exact le_add_of_nonneg_right (Real.log_nonneg
    (by linarith [show 0 ≤ 2 / ‖k‖ by positivity]))

theorem edge_pair {k l : Space3} (hk : ‖k‖ ≤ 2) (hl : ‖l‖ ≤ 2) :
    Real.log (2 + 2 / ‖k‖) ≤ (81:ℝ)^2 * (logTail k * logTail l) := by
  have hu : Real.log (2 + 2 / ‖k‖) ≤ 81 * logTail k := by linarith [edge_le hk]
  calc
    _ ≤ 81 * logTail k * 1 := by rwa [mul_one]
    _ ≤ 81 * logTail k * (81 * logTail l) :=
      mul_le_mul_of_nonneg_left (edge_one hl) (mul_nonneg (by norm_num) (logTail_pos _).le)
    _ = _ := by ring

variable {c : Constants} {cut : ShearCut} {K : Shell 3 → Spins 3 → ℂ} {C : ℝ}
    (hC : 0 < C) (hK : ∀ s, Measurable fun k => K k s)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0)

include hC hlog hzero in
theorem listWick (R : Smoothing) :
    ∃ D ≥ (0 : ℝ), ∀ s e b n k l,
      let z := labSplitWickMode c K 1 0 s (labSplitProbeProfile R n) e b (k,l)
      ‖z‖ ≤ D * (logTail k * logTail l) ∧ (z ≠ 0 → ‖k‖ ≤ 2 ∧ ‖l‖ ≤ 2) := by
  obtain ⟨A,hA,price⟩ := labSplitWickMode_price (c := c) hC hlog hzero
  refine ⟨A * 81^2, by positivity, ?_⟩
  intro s e b n k l z
  by_cases hz : z = 0
  · rw [hz, norm_zero]
    exact ⟨mul_nonneg (by positivity) (mul_nonneg (logTail_pos _).le (logTail_pos _).le),
      fun h => (h rfl).elim⟩
  obtain ⟨⟨_,hk,_,hn⟩,⟨_,hl,_,_⟩⟩ :=
    price 1 Matrix.PosDef.one (by intros; norm_num) 0 s (labSplitProbeProfile R n)
      (fun _ => labSplitFourierProfile_norm_le R _) e b k l hz
  exact ⟨hn.trans ((mul_le_mul_of_nonneg_left (edge_pair hk hl) hA).trans_eq
    (mul_assoc _ _ _).symm), fun _ => ⟨hk,hl⟩⟩

end QG.Scalar.Measurements.Laboratory
