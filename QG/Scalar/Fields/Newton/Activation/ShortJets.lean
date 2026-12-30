import QG.Scalar.Fields.Newton.Activation.ShortJet
import QG.Boson.JointFlight

/-! Simultaneous one-step estimates for polynomials of the physical
rows. Derivatives of the scalar substitutions are handled separately
by NewtonSignedJet. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false

variable {H : Hilbert}

/-- The same price up to a requested order. A centred power in
the slack gate uses one estimate at each intervening order. -/
def ShortJets (q : ℕ) (S : Sectors H) (c : Constants) (L : ℝ) (f : Amp)
    (T : Op H) (t : Amp → ℝ) (C : ℝ) : Prop :=
  1 ≤ L ∧ ∀ m ≤ q, ShortJet (S.jointEnergy c.hbar 1)
    ((S.displacement (L • f)).trans (S.scaling L)) T L (t f) m C

theorem shortWeight_nonneg {J : Spectrum H} {L : ℝ} (hL : 1 ≤ L)
    (m : ℕ) (v : movingEnergyCore J) : 0 ≤ shortWeight J L m v := by
  unfold shortWeight
  positivity

theorem ShortJet.mono {J : Spectrum H} {L C B t : ℝ} {m : ℕ} {T : Op H}
    {V : Unitary H H} (h : ShortJet J V T L t m C) (hL : 1 ≤ L) (hCB : C ≤ B) :
    ShortJet J V T L t m B := by
  refine ⟨h.op.trans hCB,h.scalar.trans hCB,?_⟩
  intro v
  obtain ⟨w,hw,hW⟩ := h.step v
  have hb := mul_le_mul_of_nonneg_right hCB (shortWeight_nonneg hL (m+1) v)
  exact ⟨w,hw.trans hb,hW.trans hb⟩

namespace ShortJets

variable {q : ℕ} {S : Sectors H} {c : Constants} {L C B : ℝ} {f : Amp}
    {T : Op H} {t : Amp → ℝ}

theorem nonneg (h : ShortJets q S c L f T t C) : 0 ≤ C :=
  (norm_nonneg _).trans (h.2 q le_rfl).op

theorem mono (h : ShortJets q S c L f T t C) (hCB : C ≤ B) :
    ShortJets q S c L f T t B :=
  ⟨h.1,fun m hm => (h.2 m hm).mono h.1 hCB⟩

end ShortJets

end QG.Scalar.Fields
