import QG.Scalar.Dynamics.Einstein.MarkedWords.FrameWait
import QG.Scalar.Dynamics.Einstein.MarkedWords.PlacedKick

/-! Domain and Hilbert price of a first generator in the physical
experiment. This also supplies the power gain for the small dyads
when propagating the resulting column to the next insertion. -/

noncomputable section
open Set
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Witness QG.Approximation
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants}

private theorem first_kick_norm {x : Realized c} (f : Factors x)
    (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (hV : PowerOrderOn x.F.energy f.placement.symm univ (23/15) 1) (z : Label) :
    ∃ C ≥ (1:ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ t : ℝ, |t| = L → ∀ {u : x.H.E} {P : ℝ},
      x.F.energy.graphBound (23/15) u P →
      ∃ d, Graph (w.Φ (t • dilate L (amplitude c.hbar z))).operator (priceFrame f u) d ∧
        ‖d‖ ≤ C*L^(3/2:ℝ)*P := by
  obtain ⟨D,hD,undo⟩ := hV
  obtain ⟨M,hM,gen⟩ := mid_kick_generator w A S B hx hF z 0
  refine ⟨max 1 (M*D),le_max_left ..,?_⟩
  rintro L hL t ht u P ⟨b,hb,hbN⟩
  obtain ⟨a,ha,haN⟩ := undo u (mem_univ _) b hb
  have hIn : Graph (x.F.energy.power ((0+1:ℕ):ℝ)) (x.J.symm (priceFrame f u)) a := by
    change Graph _ (x.J.symm (x.J (f.placement.symm u))) a
    rw [x.J.symm_apply_apply,Nat.cast_one]
    exact ha
  obtain ⟨d,hd,y,hy,hyN⟩ := gen hL t ht hIn
  rw [Nat.cast_zero] at hy
  have he := (powerZero _ _ _).mp hy
  have hP := (norm_nonneg _).trans hbN
  refine ⟨d,hd,?_⟩
  calc
    _ = ‖y‖ := by rw [← he,x.J.symm.norm_map]
    _ ≤ M*L^(3/2:ℝ)*(D*P) := hyN.trans
      (mul_le_mul_of_nonneg_left (haN.trans (mul_le_mul_of_nonneg_left hbN hD)) (by positivity))
    _ = M*D*L^(3/2:ℝ)*P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) hP

namespace ShiftRows

variable {R : ShiftRows c} {ι : Type} {s : WordScale ι} {η : ℝ}
    {v : ι → completedHilbert.E}

def WordScale.afterKick (s : WordScale ι) : WordScale ι where
  L := s.L
  P i := s.L i^(23/15:ℝ)*s.P i
  hL := s.hL
  hP i := mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (s.hL i)) _) (s.hP i)

theorem Ready.first_kick (h : R.Ready s (46/15) η v)
    (F : FactorFamily (elementaryBoundary c)) {axes : WeightedAxes} {m : ℕ → ℕ}
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    (w : Field (finalCut F p o))
    (hV : PowerOrderOn (base c).F.energy F.placement.map.symm univ (23/15) 1)
    (z : Label) :
    ∃ C ≥ (1:ℝ), ∀ i, ∀ t : ℝ, |t| = s.L i →
      ∃ d, Graph (w.Φ (t • dilate (s.L i) (amplitude c.hbar z))).operator
          (priceFrame (registeredFactors F p o) (v i)) d ∧
        ‖d‖ ≤ s.L i^(-(1/30):ℝ)*(C*s.afterKick.P i) := by
  obtain ⟨D,hD,price⟩ := h.first_graph
  obtain ⟨M,hM,kick⟩ := first_kick_norm (registeredFactors F p o) w (lateShear c)
    completedSectors whiteBasis rfl rfl hV z
  refine ⟨M*D,one_le_mul_of_one_le_of_one_le hM hD,fun i t ht => ?_⟩
  obtain ⟨d,hd,hdN⟩ := kick (s.hL i) t ht (price i)
  refine ⟨d,hd,hdN.trans_eq ?_⟩
  have hL := zero_lt_one.trans_le (s.hL i)
  have hpow : s.L i^(3/2:ℝ) = s.L i^(-(1/30):ℝ)*s.L i^(23/15:ℝ) := by
    rw [← Real.rpow_add hL]
    norm_num
  dsimp only [WordScale.afterKick]
  rw [hpow]
  ring

end ShiftRows
end QG.Scalar.Dynamics.Radiation
