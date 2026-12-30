import QG.Scalar.Fields.Newton.Evolution.HighMassMiss
import QG.Scalar.Fields.Newton.Evolution.HighFlatShell
import QG.Scalar.Fields.Newton.Evolution.HighNearScale

/-! A single list of at most two dyads for a segment of the signed
trajectory. The two wider collars separate the mass support from the
compression edge even after the energy moves. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base before)
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Laboratory (newtonSignedValue)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- The dyads to keep at the incident energy d₀. -/
def HighLive (a d₀ : ℝ) (B : Finset ℕ) : Prop :=
  ∀ i, i ∈ B ↔ 17/32*a*scale i < d₀ ∧ d₀ < 31/16*a*scale i

variable {a d₀ d : ℝ} {B : Finset ℕ}

/-- The narrower list stays inside the energy margin of every raw
operator. Every discarded dyad misses both strong exteriors. -/
theorem HighLive.move (h : HighLive a d₀ B) (hd₀ : 0 < d₀)
    (hd : d ∈ Icc (31/32*d₀) (33/32*d₀)) :
    (∀ i ∈ B, d/2 ≤ a*scale i ∧ a*scale i ≤ 2*d) ∧
    ∀ i ∉ B, d ≤ 9/16*a*scale i ∨ 15/8*a*scale i ≤ d := by
  constructor
  · intro i hi
    obtain ⟨h₁,h₂⟩ := (h i).mp hi
    constructor <;> linarith only [hd₀,hd.1,hd.2,h₁,h₂]
  · intro i hi
    rw [h i,not_and_or,not_lt,not_lt] at hi
    rcases hi with hi | hi
    · left
      linarith only [hd₀,hi,hd.2]
    · right
      linarith only [hd₀,hi,hd.1]

theorem HighLive.card (h : HighLive a d₀ B) (ha : 0 < a) : B.card ≤ 2 := by
  by_cases hb : B.Nonempty
  · let k := B.min' hb
    have hk := (h k).mp (B.min'_mem hb)
    have hsub : B ⊆ Finset.Icc k (k+1) := by
      intro i hi
      refine Finset.mem_Icc.mpr ⟨B.min'_le _ hi,?_⟩
      by_contra! ht
      have hFour : 4*scale k ≤ scale i := by
        unfold scale
        rw [show (4:ℝ) = 2^2 by norm_num,← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h₀ : 0 < a * scale k := mul_pos ha (by unfold scale; positivity)
      linarith only [(h i).mp hi |>.1, hk.2, mul_le_mul_of_nonneg_left hFour ha.le, h₀]
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hb]

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀)

include trial in
theorem high_live_exists (hd₀ : 0 < d₀) : ∃ B, HighLive (c.mass*S.blocks.a) d₀ B := by
  obtain ⟨I,_,hI,_⟩ := newton_far_shell trial.bounds hd₀
  let a := c.mass*S.blocks.a
  refine ⟨I.filter (fun i => 17/32*a*scale i < d₀ ∧ d₀ < 31/16*a*scale i),?_⟩
  intro i
  rw [Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨(hI i).mpr ?_,h⟩⟩
  change d₀/4 ≤ a*scale i ∧ a*scale i ≤ 4*d₀
  change 17/32*a*scale i < d₀ ∧ d₀ < 31/16*a*scale i at h
  constructor <;> linarith only [h.1,h.2,hd₀]

include trial in
/-- Equality of the scalar sums on the original and reduced lists.
In particular this applies on a whole neighbourhood of a moving date. -/
theorem high_live_value {L : ℝ} (hL : 0 ≤ L) {y : Amp}
    (h : HighLive (c.mass*S.blocks.a) d₀ B) (hd₀ : 0 < d₀)
    (hd : L*xNorm 0 y^2 ∈ Icc (31/32*d₀) (33/32*d₀))
    {I : Finset ℕ}
    (hI : ∀ i, i ∈ I ↔ L*xNorm 0 y^2/4 ≤ c.mass*S.blocks.a*scale i ∧
      c.mass*S.blocks.a*scale i ≤ 4*(L*xNorm 0 y^2)) :
    ∑ i ∈ B, newtonSignedValue S.design trial.stages (toAmp c y) L i =
      ∑ i ∈ I, newtonSignedValue S.design trial.stages (toAmp c y) L i := by
  obtain ⟨inside,outside⟩ := h.move hd₀ hd
  apply Finset.sum_subset
  · intro i hi
    exact (hI i).mpr (by constructor <;> linarith only [hd₀,hd.1,(inside i hi).1,(inside i hi).2])
  · exact fun i _ hi => high_mass_miss_value S.design trial.stages L hL y i (outside i hi)

end QG.Scalar.Fields
