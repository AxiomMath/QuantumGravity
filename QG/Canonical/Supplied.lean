import QG.Canonical.CommonAdmission

/-! An ancillary input and the current field stock are both fixed when the common
prescription prices an operation. -/

noncomputable section
namespace QG.Canonical.Admission
open ScalarModel Witness
variable {c : Constants} {x : Realized c} {H K : Hilbert}

def ground (x : Realized c) : State x.H :=
  Density.pure x.o (Cutoffs.vacuumNorm x.D)

def fieldRequest (ρ : State x.H) (V : Channel x.H K) (clock : Spectrum K)
    (controls : List (ℝ → Op x.H)) (peak work : ℝ) : Request x.H where
  port := K
  outcome := Unit
  background := 0
  stock := ρ
  history := 0
  clock := clock
  controls := controls
  peak := peak
  work := work
  proposed := channelFamily (fun _ => V) (fun _ _ => measurable_const)

variable (D : Rule x)

/-- The field instrument itself is granted at the reached marginal.
For a supplied drive the control list carries its field compressions. -/
def Rule.call (k : Command) (ρ : State x.H) (Φ : Pull x.H K)
    (peak work : ℝ) (controls : List (ℝ → Op x.H) := []) : Prop :=
  ∃ V : Channel x.H K, (∀ B, V.pull B = Φ B) ∧ ∃ clock : Spectrum K,
    D.grant k (fieldRequest ρ V clock controls peak work)

/-- Read access is fixed with the actual channel, before testing the
output in any event or with any idle. -/
def Rule.reads (k : Command) (A : Algebra K) : Prop :=
  A ⊆ D.visible k 0 0 K

/-- Fix the entire supplied channel before inserting a source. The
installed field instrument on the given stock has exactly the output
of that channel at the actual source, including all retained ports. -/
def Rule.external (k : Command) (stock : State x.H) (input : State H)
    (Φ : Pull H K) (peak work : ℝ) : Prop :=
  ∃ (V : Channel H K) (hc : D.circuit k 0 0 H K = some V),
    let native := D.circuitTable k 0 0 H K V hc
    (∀ B, V.pull B = Φ B) ∧
    let key := Command.supplied k H input.read
    ∃ (F : Channel x.H K) (clock : Spectrum K),
      let req := fieldRequest stock F clock [] peak work
      D.grant key req ∧ (∀ B, stock.read (F.pull B) = input.read (Φ B)) ∧
      (∀ i B, stock.read (((D.family key req i).event 0 Set.univ).pull B) =
        input.read ((native i).pull B)) ∧
      ∀ ε > (0 : ℝ), Native.EventuallyBoth fun i =>
        ErrorLE (native i).pull Φ ε {input}

theorem Rule.external.selected {D : Rule x} {k : Command} {ρ : State x.H} {u : State H}
    {Φ : Pull H K} {p q : ℝ} (h : D.external k ρ u Φ p q) :
    ∃ V : Channel H K, D.circuit k 0 0 H K = some V ∧ ∀ B, V.pull B = Φ B := by
  obtain ⟨V, hc, eq, _⟩ := h
  exact ⟨V, hc, eq⟩

theorem Rule.external_unique {k : Command} {ρ σ : State x.H} {u v : State H}
    {Φ Ψ : Pull H K} {p q r s : ℝ}
    (h : D.external k ρ u Φ p q) (h' : D.external k σ v Ψ r s) : Φ = Ψ := by
  obtain ⟨V, hV, e⟩ := h.selected
  obtain ⟨W, hW, e'⟩ := h'.selected
  cases Option.some.inj (hV.symm.trans hW)
  exact funext fun B => (e B).symm.trans (e' B)

theorem Rule.call_installed {k : Command} {ρ : State x.H} {Φ : Pull x.H K}
    {p q : ℝ} {controls : List (ℝ → Op x.H)} (h : D.call k ρ Φ p q controls) :
    ∃ (V : Channel x.H K) (clock : Spectrum K), (∀ B, V.pull B = Φ B) ∧
      Installed x (fieldRequest ρ V clock controls p q) := by
  obtain ⟨V, eq, clock, grant⟩ := h
  exact ⟨V, clock, eq, D.installed grant⟩

end QG.Canonical.Admission
