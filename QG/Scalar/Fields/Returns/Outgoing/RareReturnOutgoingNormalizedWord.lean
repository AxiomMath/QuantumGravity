import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingIdealWord
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingLowPlacement
import QG.Scalar.Fields.Returns.Closing.RareReturnFreeWait

/-! The realized pre-placement norm estimate reduced to the reached signed
clock and the registration of its transported comparison. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private subpower_zero_add from QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn

variable {c : Constants} {x : Realized c}

/-- The first-kicked column in the cut coordinates of the installed wait. -/
def rareReturnOutgoingClosingInput (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (f : Amp) (L b : ℝ) (v : x.H.E) : x.H.E :=
  A.W S B ((L*b) • dilate L f) (x.J.symm (x.F.scaling L v))

/-- The exact closing kick on the cut coordinates of the installed wait. -/
def rareReturnOutgoingClosingLast (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (T : ℝ) (f : Amp) (L b : ℝ) : Unitary x.H x.H :=
  A.W S B (-freeFlight (L*T) ((L*b) • dilate L f))

/-- The free wait model recovers the ideal laboratory word on the actual
entry pulled back to the cut carrier. -/
theorem rareReturn_outgoing_closing_free_model (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (T : ℝ) (f : Amp) (L b : ℝ) (v : x.H.E) :
    let input := rareReturnOutgoingClosingInput A S B f L b v
    let last := rareReturnOutgoingClosingLast A S B T f L b
    last ((S.fock c.hbar).free (L*T) input) =
      rareReturnOutgoingIdealLab A S B T f L b (x.J.symm (x.F.scaling L v)) := by
  have hLabel : (L*b) • dilate L f = (b : ℂ) • (L • dilate L f) := by
    change ((↑(L*b) : ℂ) • dilate L f) = (b : ℂ) • ((L : ℂ) • dilate L f)
    rw [Complex.ofReal_mul, smul_smul, mul_comm (L : ℂ) (b : ℂ)]
  simp only [rareReturnOutgoingClosingInput, rareReturnOutgoingClosingLast,
    rareReturnOutgoingIdealLab, hLabel]

/-- The signed installed wait, acting on the cut carrier. -/
def rareReturnOutgoingClosingWait (S : Sectors x.H) (T L : ℝ) (u : x.H.E) : x.H.E :=
  let U := x.J.trans x.energyMap
  U.symm ((S.fock c.hbar).free (L*T) (U u))

/-- Restore the cut coordinate, remove the registered phase, then undo the
registered laboratory placement and comoving output displacement. -/
def rareReturnOutgoingNormalizeCut (S : Sectors x.H) (P : Unitary x.H x.H) (g : Amp)
    (L γ : ℝ) (y : x.H.E) : x.H.E :=
  (S.displacement g).symm ((x.F.scaling L).symm (P.symm (cis (-γ) • x.J y)))

private theorem outgoing_normalize_cut_distance (S : Sectors x.H) (P : Unitary x.H x.H)
    (g : Amp) (L γ : ℝ) (y z : x.H.E) :
    ‖rareReturnOutgoingNormalizeCut S P g L γ y - rareReturnOutgoingNormalizeCut S P g L γ z‖ =
      ‖y-z‖ := by
  simp only [rareReturnOutgoingNormalizeCut, ← map_sub, ← smul_sub, LinearIsometryEquiv.norm_map,
    norm_smul, show ‖cis (-γ)‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul]

private theorem outgoing_normalize_placement (w : Field x) (d : History)
    (S : Sectors x.H) (P : ℕ → Unitary x.H x.H) (g : ℕ → Amp)
    (L b γ : ℕ → ℝ) (n : ℕ) (v y : x.H.E)
    (he : exitRun w d (L n) (b n) (x.F.scaling (L n) v) = x.J y) :
    (S.displacement (g n)).symm ((rareReturnOutgoingPlacement (P n) (L n)).symm
      (rareReturnOutgoingActual w d L b γ n v)) =
      rareReturnOutgoingNormalizeCut S (P n) (g n) (L n) (γ n) y := by
  let V := x.F.scaling (L n)
  change (S.displacement (g n)).symm
    ((((V.trans (P n)).trans V.symm).symm)
      (cis (-γ n) • V.symm (exitRun w d (L n) (b n) (V v)))) = _
  rw [he]
  apply congrArg (fun u : x.H.E => (S.displacement (g n)).symm u)
  change V.symm ((P n).symm (V (cis (-γ n) • V.symm (x.J y)))) =
    V.symm ((P n).symm (cis (-γ n) • x.J y))
  rw [map_smul, V.apply_symm_apply]

/-- Against any model of the wait on the reached first-kicked column, the
pre-placement normalized output has exactly the corresponding wait error
in the Hilbert norm. The entry of the cut word is the actual scaled input
pulled back by `x.J.symm`. -/
theorem rareReturn_outgoing_closing_wait_norm_identity (w : Field x) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    (P : ℕ → Unitary x.H x.H) (g : ℕ → Amp) (L b γ : ℕ → ℝ)
    {n : ℕ} (hLn : 0 < L n) (v u : x.H.E) :
    let f := amplitude c.hbar z
    let d := closingPulse c T z hz
    let input := rareReturnOutgoingClosingInput A S B f (L n) (b n) v
    let last := rareReturnOutgoingClosingLast A S B T f (L n) (b n)
    ‖(S.displacement (g n)).symm ((rareReturnOutgoingPlacement (P n) (L n)).symm
      (rareReturnOutgoingActual w d L b γ n v)) -
        rareReturnOutgoingNormalizeCut S (P n) (g n) (L n) (γ n) (last u)‖ =
      ‖rareReturnOutgoingClosingWait S T (L n) input - u‖ := by
  intro f d input last
  let V := x.F.scaling (L n)
  let entry := x.J.symm (V v)
  let a := (L n*b n) • dilate (L n) f
  let t := L n*T
  let q := freeFlight t a
  let F := (S.fock c.hbar).free t
  let uActual := rareReturnOutgoingClosingWait S T (L n) input
  have ha : Amplitude a := line_valid (dilate_valid hLn hz.1) _
  have he := rareReturn_closing_installed_wait_defect w A S B hx z hz T hLn (b n) entry
  change exitRun w d (L n) (b n) (x.J entry) =
    x.J ((A.twist S B (shift q)).symm (F (A.twist S B (shift a) entry)) +
      last (uActual - F input)) at he
  have hEntry : x.J entry = V v := x.J.apply_symm_apply _
  have hFree := A.closing_free_wait S B t ha entry
  change last (F input) =
    (A.twist S B (shift q)).symm (F (A.twist S B (shift a) entry)) at hFree
  rw [hEntry, ← hFree, ← map_add, add_sub_cancel] at he
  rw [outgoing_normalize_placement w d S P g L b γ n v (last uActual) he,
    outgoing_normalize_cut_distance, ← map_sub, last.norm_map]

/-- A reached clock comparison at price `L^{-2+o(1)} R^3`, together with
registration of its modeled output, supplies the literal normalized
estimate used by the low-dyad consumer.
The comparison wait can include the transported drift and action before
its modeled output is registered. -/
theorem rareReturn_outgoing_normalized_word_of_reached_wait (w : Field x) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    (P : ℕ → Unitary x.H x.H) (g : ℕ → Amp) (L b γ : ℕ → ℝ)
    (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b)
    (waitModel : ℕ → x.H.E → x.H.E) {K J : ℕ → ℝ}
    (hK : subpower atTop L K 0) (hJ : subpower atTop L J 0)
    (hWait : ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
      let input := rareReturnOutgoingClosingInput A S B (amplitude c.hbar z) (L n) (b n) v
      ‖rareReturnOutgoingClosingWait S T (L n) input - waitModel n input‖ ≤
        |K n| * ((L n)^(-(2 : ℝ))*((2 : ℝ)^j)^3) * ‖v‖)
    (hRegistration : ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
      let f := amplitude c.hbar z
      let input := rareReturnOutgoingClosingInput A S B f (L n) (b n) v
      let last := rareReturnOutgoingClosingLast A S B T f (L n) (b n)
      ‖rareReturnOutgoingNormalizeCut S (P n) (g n) (L n) (γ n) (last (waitModel n input)) -
          rareReturnOutgoingIdealNormalized A S B T f (L n) (b n) v‖ ≤
        |J n| * (|b n| * (2 : ℝ)^j + (L n)^(-(2 : ℝ))*((2 : ℝ)^j)^3) * ‖v‖) :
    let d := closingPulse c T z hz
    ∃ G : ℕ → ℝ, subpower atTop L G 0 ∧
      ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
        rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
        ‖(S.displacement (g n)).symm ((rareReturnOutgoingPlacement (P n) (L n)).symm
          (rareReturnOutgoingActual w d L b γ n v)) - x.F.free (duration d) v‖ ≤
          |G n| * (|b n| * (2 : ℝ)^j + (L n)^(-(2 : ℝ))*((2 : ℝ)^j)^3) * ‖v‖ := by
  have hF : x.F = S.fock c.hbar := by
    rw [show x.F = x.θ.boundary.fock from rfl, hx]
    rfl
  obtain ⟨I, hI, hIdeal⟩ := rareReturn_outgoing_ideal_word_dyad A S hF B T hz hL hb
  intro d
  let G n := abs (abs (K n) + abs (J n)) + abs (I n)
  refine ⟨G, subpower_zero_add hL (subpower_zero_add hL hK hJ) hI, ?_⟩
  filter_upwards [hL.eventually (eventually_gt_atTop (0 : ℝ)), hIdeal, hWait, hRegistration]
    with n hLn hIdeal hWait hRegistration
  intro j hj v hv
  let R : ℝ := (2 : ℝ)^j
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  let f := amplitude c.hbar z
  let input := rareReturnOutgoingClosingInput A S B f (L n) (b n) v
  let last := rareReturnOutgoingClosingLast A S B T f (L n) (b n)
  let y := rareReturnOutgoingNormalizeCut S (P n) (g n) (L n) (γ n) (last (waitModel n input))
  let i := rareReturnOutgoingIdealNormalized A S B T f (L n) (b n) v
  let a := (S.displacement (g n)).symm ((rareReturnOutgoingPlacement (P n) (L n)).symm
    (rareReturnOutgoingActual w d L b γ n v))
  let F := x.F.free T v
  have hPhysical : ‖a-y‖ ≤ |K n| * ((L n)^(-(2 : ℝ))*R^3) * ‖v‖ := by
    rw [rareReturn_outgoing_closing_wait_norm_identity w A S B hx T z hz P g L b γ hLn v
      (waitModel n input)]
    exact hWait j hj v hv
  have hRead : ‖y-i‖ ≤ |J n| * (|b n| * R + (L n)^(-(2 : ℝ))*R^3) * ‖v‖ :=
    hRegistration j hj v hv
  have hWord : ‖i-F‖ ≤ |I n| * (|b n| * R) * ‖v‖ :=
    hIdeal R _ hR v hv
  have hDate : duration d = T := closingPulse_duration c T z hz
  rw [hDate]
  change ‖a-F‖ ≤ _
  rw [show a-F = (a-y) + ((y-i) + (i-F)) by abel]
  refine ((norm_add_le _ _).trans (add_le_add hPhysical
    ((norm_add_le _ _).trans (add_le_add hRead hWord)))).trans ?_
  simp only [G, abs_of_nonneg (add_nonneg (abs_nonneg (K n)) (abs_nonneg (J n))),
    abs_of_nonneg (add_nonneg (add_nonneg (abs_nonneg (K n)) (abs_nonneg (J n))) (abs_nonneg (I n)))]
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  change _ ≤ (|K n| + |J n| + |I n|) * (|b n| * R + (L n)^(-(2 : ℝ))*R^3) * ‖v‖
  have hClock : 0 ≤ (L n)^(-(2 : ℝ))*R^3 := by positivity
  have hStrength : 0 ≤ |b n| * R := by positivity
  nlinarith only [mul_nonneg (abs_nonneg (K n)) (mul_nonneg hStrength (norm_nonneg v)),
    mul_nonneg (abs_nonneg (I n)) (mul_nonneg hClock (norm_nonneg v))]

end QG.Scalar.Fields
