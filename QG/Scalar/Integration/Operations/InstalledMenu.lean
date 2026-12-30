import QG.Scalar.Integration.Operations.ObservableMenu
import QG.Scalar.Integration.Operations.Paid

/-! Operated limits for requests selected by an ordered menu and its installed table. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration

open ScalarModel Witness Recognition Canonical Canonical.Admission
open Canonical.OperatedLimits (FiniteUse Realizes WholeLimit CompleteAt)

variable {c : Constants} {x y : Realized c}

namespace ObservableMenu

variable {M : ObservableMenu x} {X : Rule x}

/-- The row evidence is required only when that row is first at the request's
own stored input, and refers to the existing rule's fixed family. -/
theorem installed_of_rows (hanswer : X.answer = M.answer)
    (rows : ∀ n k (r : Request x.H), M.row n k r.background r.stock r.history = some r →
      (∀ j < n, M.row j k r.background r.stock r.history = none) →
      Realizes (X.family k r)) : OperatedLimits.Installed X := by
  intro k r hg
  have h : Selects M.answer k r := hanswer ▸ hg
  obtain ⟨n, hn, hprior⟩ := M.selects_iff.mp h
  exact rows n k r hn hprior

/-- Independent finite uses and the whole limit of that same table entry
suffice for an operated installation. -/
theorem installed_of_rowLimits (hanswer : X.answer = M.answer)
    (uses : ∀ n k (r : Request x.H), M.row n k r.background r.stock r.history = some r →
      (∀ j < n, M.row j k r.background r.stock r.history = none) →
      ∀ i, Nonempty (FiniteUse x r (X.family k r) i))
    (limits : ∀ n k (r : Request x.H), M.row n k r.background r.stock r.history = some r →
      (∀ j < n, M.row j k r.background r.stock r.history = none) →
      WholeLimit (X.family k r)) : OperatedLimits.Installed X :=
  installed_of_rows hanswer fun n k r hr hp =>
    realizesFromWholeLimit (uses n k r hr hp) (limits n k r hr hp)

/-- The first accepting row gives reached access at the original background,
stock and history. Its limit evidence concerns the installed table entry. -/
theorem reachedAccess_of_row (hanswer : X.answer = M.answer)
    {n : ℕ} {k : Command} {b : Label} {ρ : State x.H} {u : Record} {r : Request x.H}
    (hrow : M.row n k b ρ u = some r)
    (hprior : ∀ j < n, M.row j k b ρ u = none)
    (hrealizes : Realizes (X.family k r)) : ReachedAccess X k r b ρ u :=
  ⟨hanswer.symm ▸ M.answer_some.mpr ⟨n, hrow, hprior⟩, hrealizes⟩

/-- A finite mask of selected requests shares one whole-limit rectangle for
each pair of floors. Its histories and stocks are those in the selected requests. -/
theorem selected_masks (hanswer : X.answer = M.answer) (h : OperatedLimits.Installed X)
    {I : Type} [Finite I] (k : I → Command) (r : I → Request x.H)
    (selected : ∀ j, Selects M.answer (k j) (r j)) {ε : ℝ} (hε : 0 < ε) :
    Native.EventuallyBoth fun i => ∀ j, CompleteAt (X.family (k j) (r j) i) ε := by
  let : Fintype I := Fintype.ofFinite I
  refine h.masks k r (fun j => ?_) ε hε
  change Selects X.answer (k j) (r j)
  rw [hanswer]
  exact selected j

end ObservableMenu

section TwoCuts

variable {Mx : ObservableMenu x} {My : ObservableMenu y}
  {X : Rule x} {Y : Rule y}

/-- Each cut uses its own first accepting row, installed table, reached stock
and continuation. The comparison bridge is on their actual proposed runs. -/
theorem independently_selected_suffix
    (hx : X.answer = Mx.answer) (hy : Y.answer = My.answer)
    {ix iy : ℕ} {k l : Command} {b d : Label} {ρ : State x.H} {σ : State y.H}
    {u v : Record} {r : Request x.H} {s : Request y.H}
    (rowx : Mx.row ix k b ρ u = some r) (rowy : My.row iy l d σ v = some s)
    (priorx : ∀ j < ix, Mx.row j k b ρ u = none)
    (priory : ∀ j < iy, My.row j l d σ v = none)
    (regx : Realizes (X.family k r)) (regy : Realizes (Y.family l s))
    {R : Type} [Countable R] {L : Hilbert} {Z : Type}
    [MeasurableSpace Z] [StandardBorelSpace Z] {m n : ℕ}
    (ω : State (joint x.H R)) (ζ : State (joint y.H R))
    (hω : HasMarginal ω ρ) (hζ : HasMarginal ζ σ)
    (P : Adaptive r.port r.outcome L Z m) (Q : Adaptive s.port s.outcome L Z n)
    {δ η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ)
    (bridge : ReadingBound (afterTrial P ω r.proposed) (afterTrial Q ζ s.proposed) δ) :
    EventuallyBothGrids fun i j =>
      ReadingBound (afterTrial P ω (X.family k r i)) (afterTrial Q ζ (Y.family l s j))
        (η + δ + θ) :=
  independently_registered_suffix
    (ObservableMenu.reachedAccess_of_row hx rowx priorx regx)
    (ObservableMenu.reachedAccess_of_row hy rowy priory regy)
    ω ζ hω hζ P Q hη hθ bridge

/-- Both cuts use the same finite mask, with their own selected requests.
The port tests use the stage maps supplied for the actual native and continuum
instruments. One pair of rectangles controls both whole recordings and port
comparisons for every mask entry and allowed date. -/
theorem independently_selected_grids
    (hx : X.answer = Mx.answer) (hy : Y.answer = My.answer)
    (regx : OperatedLimits.Installed X) (regy : OperatedLimits.Installed Y)
    {Mask : Type} [Finite Mask] (kx ky : Mask → Command)
    (rx : Mask → Request x.H) (ry : Mask → Request y.H)
    (selx : ∀ j, Selects Mx.answer (kx j) (rx j))
    (sely : ∀ j, Selects My.answer (ky j) (ry j))
    {n d m : ℕ} {G : ℕ → Hilbert} {S : Set (Fin n → ℝ)}
    (b : OrthonormalBasis (Fin d) ℂ (G 0).E) (hS : IsCompact S)
    (nativeX : (j : Mask) → Native.Index x → OperatedLimits.Run x (rx j) →
      (Fin n → ℝ) → Stages G)
    (nativeY : (j : Mask) → Native.Index y → OperatedLimits.Run y (ry j) →
      (Fin n → ℝ) → Stages G)
    (continuumX : (j : Mask) → OperatedLimits.Run x (rx j) → (Fin n → ℝ) → Stages G)
    (continuumY : (j : Mask) → OperatedLimits.Run y (ry j) → (Fin n → ℝ) → Stages G)
    (fitx : FullFit x.Q.cutoff x.C x.Q.embed) (fity : FullFit y.Q.cutoff y.C y.Q.embed)
    (gx : ∀ a s, GridTests x b m S
      (fun j i => nativeX j ⟨a, s, i⟩ (X.family (kx j) (rx j) ⟨a, s, i⟩))
      (fun j => continuumX j (rx j).proposed))
    (gy : ∀ a s, GridTests y b m S
      (fun j i => nativeY j ⟨a, s, i⟩ (Y.family (ky j) (ry j) ⟨a, s, i⟩))
      (fun j => continuumY j (ry j).proposed))
    {ε : ℝ} (hε : 0 < ε) :
    EventuallyBothGrids fun i j =>
      ∀ k, CompleteAt (X.family (kx k) (rx k) i) ε ∧
        CompleteAt (Y.family (ky k) (ry k) j) ε ∧
        ∀ t ∈ S,
          PortComparison (nativeX k i (X.family (kx k) (rx k) i) t)
            (continuumX k (rx k).proposed t) m ε ∧
          PortComparison (nativeY k j (Y.family (ky k) (ry k) j) t)
            (continuumY k (ry k).proposed t) m ε := by
  have hwhole := EventuallyBothGrids.ofEach
    (ObservableMenu.selected_masks hx regx kx rx selx hε)
    (ObservableMenu.selected_masks hy regy ky ry sely hε)
  have hports := independently_registered_grids b hS
    (fun k i => nativeX k i (X.family (kx k) (rx k) i))
    (fun k j => nativeY k j (Y.family (ky k) (ry k) j))
    (fun k => continuumX k (rx k).proposed) (fun k => continuumY k (ry k).proposed)
    fitx fity gx gy hε
  intro ax sx ay sy
  obtain ⟨wgx, wsx, wgy, wsy, hw⟩ := hwhole ax sx ay sy
  obtain ⟨pgx, psx, pgy, psy, hp⟩ := hports ax sx ay sy
  refine ⟨max wgx pgx, max wsx psx, max wgy pgy, max wsy psy, fun i j hig his hjg hjs k => ?_⟩
  have hW := hw i j ((le_max_left _ _).trans hig) ((le_max_left _ _).trans his)
    ((le_max_left _ _).trans hjg) ((le_max_left _ _).trans hjs)
  exact ⟨hW.1 k, hW.2 k, hp i j ((le_max_right _ _).trans hig) ((le_max_right _ _).trans his)
    ((le_max_right _ _).trans hjg) ((le_max_right _ _).trans hjs) k⟩

end TwoCuts
end QG.Scalar.Integration
