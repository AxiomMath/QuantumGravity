import QG.Scalar.Laboratory.Communication.Controllers.RetainCircles

/-! Equal labels and equal gate calendars can be identified while the
evolution and the Fourier column remain literal projections. -/

noncomputable section
namespace QG.Scalar.Measurements.Laboratory.StageCircles

open ScalarModel ScalarModel.Lab Canonical.Timing

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
    {A : OscFrame w ι} {D : Ordinary A} {m n : ℕ} {F : Canonical.Spares.Frame D m}
    {S ε M ρ κ δ : ℝ} {y y' : Means ι} {g g' : List (Step ι)}
    {l l' : List (ℝ × ℝ)} (hy : y' = y) (hg : g' = g) (hl : l' = l)
    (P : Selected (S := S) (ε := ε) (y := y) (g := g) (slots := l) F M ρ κ n δ)

def Selected.reindex :
    Selected (S := S) (ε := ε) (y := y') (g := g') (slots := l') F M ρ κ n δ :=
  let C : Canonical.Timing.Circle D S ε y' g' l' := {
    matched := by rw [hl, hg]; exact P.circle.matched
    K := fun i => P.circle.K (Fin.cast (congrArg List.length hg) i)
    gates := by subst g'; exact P.circle.gates
    rate := fun i => P.circle.rate (Fin.cast (congrArg List.length hg) i)
    smooth := by subst g' l'; exact P.circle.smooth
    cutoff := P.circle.cutoff
    clipped := P.circle.clipped
    B := P.circle.B
    periodic := P.circle.periodic
    regular := P.circle.regular
    step := by subst y' g'; exact P.circle.step
    Δ := P.circle.Δ
    narrow := P.circle.narrow
    ψ := P.circle.ψ
    pulse := P.circle.pulse }
  ⟨C, ⟨P.trajectory.U, P.trajectory.initial, P.trajectory.continuous, P.trajectory.derivative⟩,
    P.clip_eq, P.pulse_radius, P.pulse_window, P.pulse_budget, P.commute_bank⟩

theorem Selected.reindex_uses {L : Drive x.H ι} (h : uses P.circle L) :
    uses (P.reindex hy hg hl).circle L := by
  subst y' g' l'
  exact h

end QG.Scalar.Measurements.Laboratory.StageCircles
