import QG.Scalar.Fields.Transfers.MovingDistinguishedTrial

/-! Original Fock wave numbers and the physical Weyl midpoint. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

variable {H : Hilbert} {d e : ℕ}

/-- Dilation of the pre-dilation soft arguments, keeping all spin
indices and the distinguished hard spin fixed. -/
def movingDistinguishedScaleSoft (r : ℝ) (a : MovingDistinguishedActive d) :
    MovingDistinguishedActive d :=
  (a.1,(fun i => r • a.2.1 i,a.2.2))

private theorem movingDistinguishedScaleSoft_measurable (r : ℝ) :
    Measurable (movingDistinguishedScaleSoft (d := d) r) :=
  measurable_fst.prodMk ((Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_snd.fst).const_smul r).prodMk measurable_snd.snd)

/-- In the original Fock wave-number coordinate the transfer has unit
coefficient. Dilation of the soft arguments and conversion of the hard
wave number to momentum recover the physical `ħ/r` transfer exactly. -/
theorem movingDistinguishedPhysicalTransfer_dilation (h r : ℝ) (hr : r ≠ 0)
    (p : MovingDistinguishedActive d × MovingDistinguishedActive e) :
    h • movingDistinguishedPhysicalTransfer 1 1 p =
      movingDistinguishedPhysicalTransfer h r
        (movingDistinguishedScaleSoft r p.1,movingDistinguishedScaleSoft r p.2) := by
  simp only [movingDistinguishedPhysicalTransfer,movingDistinguishedScaleSoft,div_one,one_smul,
    ← Finset.smul_sum,← smul_sub,smul_smul,div_mul_cancel₀ _ hr]

/-- Arguments of a physical Weyl coefficient embedded in the original
Fock wave-number variables. -/
def movingDistinguishedTrialArgument (h r : ℝ)
    (p : (MovingDistinguishedActive d × MovingDistinguishedActive e) × Space3) :
    (MovingDistinguishedActive d × MovingDistinguishedActive e) × Space3 :=
  ((movingDistinguishedScaleSoft r p.1.1,movingDistinguishedScaleSoft r p.1.2),h • p.2)

private theorem movingDistinguishedTrialArgument_measurable (h r : ℝ) :
    Measurable (movingDistinguishedTrialArgument (d := d) (e := e) h r) := by
  exact (((movingDistinguishedScaleSoft_measurable r).comp measurable_fst.fst).prodMk
    ((movingDistinguishedScaleSoft_measurable r).comp measurable_fst.snd)).prodMk
    (measurable_snd.const_smul h)

/-- The physical momentum conversion commutes with evaluation at the
midpoint of the two original Cartesian hard coordinates. -/
theorem movingDistinguishedTrialArgument_midpoint (h r : ℝ) (hr : r ≠ 0)
    (p : MovingDistinguishedActive d × MovingDistinguishedActive e) (k : Space3) :
    let q := movingDistinguishedPhysicalTransfer 1 1 p
    let z := movingDistinguishedTrialArgument h r (p,k)
    movingDistinguishedTrialArgument h r (p,k + (1/2 : ℝ) • q) =
      (z.1,z.2 + (1/2 : ℝ) • movingDistinguishedPhysicalTransfer h r z.1) := by
  intro q z
  change (z.1,h • (k + (1/2 : ℝ) • q)) = _
  rw [smul_add,smul_comm h (1/2 : ℝ) q,
    movingDistinguishedPhysicalTransfer_dilation h r hr p]
  rfl

/-- Realize the physical midpoint row on the original Fock measure.
The endpoint and midpoint coefficients are written in physical hard
momentum and scaled soft arguments, and the wave functions in the
operator are the original Fock waves. -/
theorem movingDistinguished_trial_original (S : Sectors H)
    (G₁ G₂ : MovingDistinguishedGuard) (h r : ℝ)
    {a l b : (MovingDistinguishedActive d × MovingDistinguishedActive e) × Space3 → ℂ}
    (ha : Measurable a) (hl : Measurable l) (hb : Measurable b)
    {D : MovingDistinguishedActive d × MovingDistinguishedActive e → ℂ}
    (hD : MemLp D 2 ((movingDistinguishedActiveMeasure d).prod (movingDistinguishedActiveMeasure e)))
    (hMajor : ∀ p k, ‖a (movingDistinguishedTrialArgument h r (p,k))‖ ≤ ‖D p‖)
    (hLeft : ∀ p k, ‖l (p,k)‖ ≤ 1) (hRight : ∀ p k, ‖b (p,k)‖ ≤ 1) :
    let q := movingDistinguishedPhysicalTransfer (d := d) (e := e) 1 1
    let F := movingDistinguishedTrialArgument h r
    let K := movingDistinguishedMidpointKernel q (a ∘ F) (l ∘ F) (b ∘ F)
    let C := Real.sqrt (∫ p, ‖D p‖^2
      ∂(movingDistinguishedActiveMeasure d).prod (movingDistinguishedActiveMeasure e))
    ∃ T : Op H, ‖T‖ ≤ C * G₁.price S d * G₂.price S e ∧
      ∀ u v, ⟪u,T v⟫_ℂ = movingDistinguishedDividedForm S
        (G₁.prepare S u) (G₂.prepare S v) G₁.hard G₂.hard G₁.soft G₂.soft q K := by
  intro q F K C
  exact movingDistinguished_trial_operator S G₁ G₂ 1 1
    (ha.comp (movingDistinguishedTrialArgument_measurable h r))
    (hl.comp (movingDistinguishedTrialArgument_measurable h r))
    (hb.comp (movingDistinguishedTrialArgument_measurable h r)) hD hMajor
    (fun p k => hLeft (F (p,k)).1 (F (p,k)).2)
    (fun p k => hRight (F (p,k)).1 (F (p,k)).2)

end QG.Scalar.Fields
