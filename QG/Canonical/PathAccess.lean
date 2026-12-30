import QG.Canonical.Supplied
import QG.Canonical.Gate

/-! The prescription grants the reset and the joint path output on the same stock. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology Classical ENNReal InnerProductSpace

namespace QG.Canonical.PathAccess
open ScalarModel ScalarModel.Paths

variable {c : Constants} {x : Realized c} {l : Paths.Layout} {r L : ℝ}
variable {w : Field x} {R : Paths.Reset l r c} {s : Paths.Stored w R L}

def fieldMean {H : Hilbert} (Φ : Pull H x.H) (ρ : State H) : ℝ≥0∞ :=
  ⨆ k : {b : ℝ // 0 < b},
    ENNReal.ofReal (ρ.read (Φ (x.D.energy.bounded (fun e => ↑(max 0 (min e k.val)))))).re

theorem fieldMean_eq {H : Hilbert} {Φ : Pull H x.H} {ρ : State H} {σ : State x.H}
    (h : Reduced Φ ρ σ) : fieldMean Φ ρ = σ.mean x.D.energy := by
  unfold Reduced at h
  simp only [fieldMean, Density.mean, h]

def resetCommand (R : Paths.Reset l r c) (L : ℝ) : Admission.Command :=
  .reset l r L R.packet R.q R.α

def pathCommand (R : Paths.Reset l r c) (L : ℝ) (h : Paths.Path → Test)
    (wait : ℝ) : Admission.Command :=
  .path l r L R.packet R.q R.α h wait

def resetPeak (s : Paths.Stored w R L) (start : State s.H)
    (U : (Paths.Slot → ℝ) → Unitary s.H s.H) : ℝ≥0∞ :=
  ⨆ θ : Gate.resetAngles, fieldMean (pullOp (U θ.val) ∘ s.J.left.pull) start

/-- The endpoint grant prepares the joint blank, including all four memories.
The fresh state and endpoint belong to the charged family of rotations. -/
structure ResetAt (rule : Admission.Rule x) (s : Paths.Stored w R L) (B : ℝ) where
  regular : Gate.RegularMemoryWeyl s
  fresh : State s.memory
  start : State s.H
  prepare : Pull x.H s.H
  rotations : (Paths.Slot → ℝ) → Unitary s.H s.H
  packet : ∀ a b, fresh.read (unitaryOp (s.old a b)) = Paths.resetValue R a b
  freshInput : Fresh s.J fresh prepare
  startLaw : Reduced prepare (Admission.ground x) start
  continuous : ∀ v : s.H.E, ContinuousOn (fun θ => rotations θ v) Gate.resetAngles
  zero : rotations 0 = LinearIsometryEquiv.refl ℂ s.H.E
  commutant : Gate.FixesResetCommutant s rotations
  weyl : Gate.RotatesResetWeyl s rotations
  endpoint : Reduced (pullOp (rotations Gate.resetEndpoint)) start s.blank
  angles : ∀ θ ∈ Gate.resetAngles, ∃ ρ : State x.H,
    Reduced (pullOp (rotations θ) ∘ s.J.left.pull) start ρ ∧ MeanBound ρ x.D.energy (B/L)
  stock : State x.H
  stockLaw : Reduced s.J.left.pull s.blank stock
  grant : rule.call (resetCommand R L) (Admission.ground x)
    (prepare ∘ pullOp (rotations Gate.resetEndpoint)) (resetPeak s start rotations).toReal
    (stateMean stock x.D.energy - stateMean (Admission.ground x) x.D.energy)

variable {rule : Admission.Rule x} {B : ℝ}

theorem ResetAt.toMemoryReset (A : ResetAt rule s B) : Gate.MemoryReset s B := by
  refine ⟨A.regular, A.fresh, A.start, A.rotations, A.packet, ?_, A.continuous, A.zero,
    A.commutant, A.weyl, A.endpoint, A.angles⟩
  intro P Q
  change A.start.read (s.J.left.pull P * s.J.right.pull Q) =
    (Admission.ground x).read P * A.fresh.read Q
  rw [A.startLaw, A.freshInput.2, Recognition.readScale, mul_comm]

theorem ResetAt.grantedBlank (A : ResetAt rule s B) :
    Reduced (A.prepare ∘ pullOp (A.rotations Gate.resetEndpoint)) (Admission.ground x) s.blank :=
  fun P => (A.endpoint P).trans (A.startLaw (pullOp (A.rotations Gate.resetEndpoint) P))

theorem ResetAt.peakBound (A : ResetAt rule s B) :
    resetPeak s A.start A.rotations ≤ ENNReal.ofReal (B/L) := by
  apply iSup_le
  intro θ
  obtain ⟨ρ, hρ, hbound⟩ := A.angles θ.val θ.property
  exact (fieldMean_eq hρ).trans_le hbound.1

/-- Build the full logical matrix of each prefix reading. The off-diagonal
entries keep coherent input, and the output sum includes all flags. -/
def coherentField {ι : Type} [Fintype ι] (s : Paths.Stored w R L)
    (M : Paths.Path → ι → Op s.H) (T : Op x.H) : Op Paths.Input :=
  ∑ i : Paths.Path, ∑ j : Paths.Path,
    (∑ a, s.blank.read ((M i a).adjoint * s.J.left.pull T * M j a)) • mu i j

def partialField (s : Paths.Stored w R L) (h : Paths.Path → Test) (t : Bool → ℝ)
    (e : ℝ) (T : Op x.H) : Op Paths.Input :=
  ∑ i : Paths.Path,
    let a := t false • legLoad l r (false,i.1) + t true • legLoad l r (true,i.2)
    let U := w.W (dilate L (amplitude c.hbar (L • a + e • momentumPulse (h i))))
    s.blank.read (s.J.left.pull (pullOp U T)) • diag i

/-- The peak is the supremum of actual field readings over the reached stock,
coherent encodings, partial displacements, wait, and both export prefixes. -/
def pathPeak (s : Paths.Stored w R L) (h : Paths.Path → Test) (wait : ℝ)
    (stock field : State x.H) (ρ : State Paths.Input) : ℝ≥0∞ :=
  stock.mean x.D.energy ⊔ field.mean x.D.energy ⊔
    (⨆ t : {t // Paths.fractions t}, fieldMean (coherentField s (Paths.encoding s t.val)) ρ) ⊔
    (⨆ t : {t // Paths.fractions t}, ⨆ e : Set.Icc (0 : ℝ) 1,
      fieldMean (partialField s h t.val e.val) ρ) ⊔
    (⨆ u : Set.Icc (0 : ℝ) 1, fieldMean (coherentField s (Paths.reading s h (u.val * wait) 0 0)) ρ) ⊔
    (⨆ a : {a // Paths.fractions a}, ⨆ b : {b // Paths.fractions b},
      fieldMean (coherentField s (Paths.reading s h wait a.val b.val)) ρ)

/-- Use one granted channel for both ports and the retained reset system.
Every input density pays its unconditional field debit on that channel. -/
structure Trial (rule : Admission.Rule x) (s : Paths.Stored w R L) (stock : State x.H)
    (h : Paths.Path → Test) (b τ B δ : ℝ) where
  output : Hilbert
  ports : Split Paths.Out s.H output
  actual : Pull Paths.Input output
  ideal : Pull Paths.Input output
  physical : ∀ A C i j, ⟪ket i, actual (ports.left.pull A * ports.right.pull C) (ket j)⟫_ℂ =
    ∑ a, ∑ d, ⟪ket a,A (ket d)⟫_ℂ *
      s.blank.read ((Paths.flight s h (τ/L+b) i a).adjoint * C * Paths.flight s h (τ/L+b) j d)
  comparison : ∀ A C i j, ⟪ket i, ideal (ports.left.pull A * ports.right.pull C) (ket j)⟫_ℂ =
    ⟪target x l r τ i, A (target x l r τ j)⟫_ℂ * s.blank.read C
  complete : ErrorLE actual ideal δ
  reading : Paths.readingCost s h (τ/L+b) B
  score : τ = Real.pi*c.hbar/|delta x l r| →
    |(ev plus (actual (ports.left.pull (witness x l r τ)))).re + 1| ≤ δ
  supplied : ∀ ρ : State Paths.Input, ∃ σ field,
    Reduced actual ρ σ ∧ Reduced (ports.right.pull ∘ s.J.left.pull) σ field ∧
    MeanBound field x.D.energy (B*L) ∧ pathPeak s h (τ/L+b) stock field ρ ≤ ENNReal.ofReal (B*L) ∧
    rule.external (pathCommand R L h (τ/L+b)) stock ρ actual
      (pathPeak s h (τ/L+b) stock field ρ).toReal
      (stateMean field x.D.energy - stateMean stock x.D.energy)

theorem Trial.toGateAt {stock : State x.H} {h : Paths.Path → Test} {b τ δ : ℝ}
    (A : Trial rule s stock h b τ B δ) : Paths.GateAt s h b τ B δ := by
  refine ⟨A.output, A.ports, A.actual, A.ideal, A.physical, A.comparison, A.complete,
    A.reading, A.score, fun ρ => ?_⟩
  obtain ⟨σ, field, hσ, hfield, hbound, _⟩ := A.supplied ρ
  exact ⟨σ, field, hσ, hfield, hbound⟩

def Limit (rule : Admission.Rule x) (w : Field x) (R : Paths.Reset l r c) : Prop :=
  ∃ S : ∀ L > (8 : ℝ), Paths.Stored w R L,
    ∃ Λ > (8:ℝ), ∃ B₀ > (0:ℝ), ∃ reset : ∀ L p, Λ ≤ L → ResetAt rule (S L p) B₀,
    ∀ L h b, Paths.ErrorClass L h b → ∀ T > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ p,
        let s := S (L n) p
        ∃ large : Λ ≤ L n, Gate.PrefixCost s (h n) B ∧
          ∀ τ : ℝ, |τ| ≤ T →
            Nonempty (Trial rule s (reset (L n) p large).stock (h n) (b n) τ B ε)

theorem Limit.toGateLimit (h : Limit rule w R) : Gate.GateLimit w R := by
  obtain ⟨S, _, _, _, _, _, hS⟩ := h
  refine ⟨S, fun L h b he T hT => ?_⟩
  obtain ⟨B, hB, hcost⟩ := hS L h b he T hT
  refine ⟨B, hB, fun ε hε => ?_⟩
  filter_upwards [hcost ε hε] with n hn
  intro p
  obtain ⟨_, hprefix, htrial⟩ := hn p
  exact ⟨hprefix, fun τ hτ => (htrial τ hτ).some.toGateAt⟩

/-- Calibration and access use the same field and measured Newton
constant. In particular each small-radius reset family implements the
single stored family in the unextended gate statement. -/
def Experiment (rule : Admission.Rule x) (w : Field x) (Gm : ℝ) : Prop :=
  MeasuredG w Gm ∧ signedTensor w ∧ ∃ b > (0 : ℝ), ∀ l : Paths.Layout,
    Paths.cross l = Paths.distanceCombination l ∧ 0 < Paths.cross l ∧
    big (𝓝[>] 0) (fun r => Paths.delta x l r + 7*Real.pi*Gm*r^4*Paths.cross l) (fun r => r^6) ∧
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Paths.SmallLoads x l r b ∧ Paths.delta x l r < 0 ∧
      Nonempty (Paths.Reset l r c) ∧ (∀ R : Paths.Reset l r c, Limit rule w R) ∧
      Paths.NoSeparableGain (Paths.witness x l r (Real.pi*c.hbar/|Paths.delta x l r|))

theorem Experiment.entanglement {Gm : ℝ} (h : Experiment rule w Gm) :
    Entanglement w Gm := by
  obtain ⟨measured, tensor, b, hb, paths⟩ := h
  refine ⟨measured, tensor, b, hb, fun l => ?_⟩
  obtain ⟨cross, positive, approx, reached⟩ := paths l
  refine ⟨cross, positive, approx, ?_⟩
  filter_upwards [reached] with r hr
  obtain ⟨small, negative, reset, trials, score⟩ := hr
  exact ⟨small, negative, reset, fun R => (trials R).toGateLimit, score⟩

end QG.Canonical.PathAccess
