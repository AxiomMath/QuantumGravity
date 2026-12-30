import QG.Scalar.Integration.LocalTests.RegisteredMiddleExtension
import QG.Scalar.Integration.LocalTests.RegisteredColourPair

/-! Install the actual differences of the count-local rows. The sole
count-independent price is at a fixed dyad between its middle guards.
Both fields retain the literal infinite visible sum on every count. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering Witness
open Scattering.RadialRegistration (base)
open RegisteredSubtraction (middle)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The local generator before subtracting the common colour. -/
structure Raw (c : Constants) (visible first : ℕ) (stage : ℕ → ℕ)
    (K A : ℕ → ℕ → Op completedHilbert) (C : ℝ) : Prop where
  symmetric : ∀ j ≥ first, ∀ n m (u v : completedHilbert.E),
    finiteCount (base c) n u → finiteCount (base c) m v →
      ⟪A n j u, v⟫_ℂ = ⟪u, A m j v⟫_ℂ
  step : ∀ j ≥ first, ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
    finiteCount (base c) (n + 1) (A n j v) ∧ ‖A n j v‖ ≤ C * ((n : ℝ) + 1) * ‖v‖
  motion : ∀ j ≥ first, ∀ n (M : RadialMotion),
    Function.Commute (Complex.I • A n j : Op completedHilbert) (M.act (base c))
  middleBound : ∀ j ≥ first, ∃ L ≥ (0 : ℝ), ∀ n (v : completedHilbert.E),
    finiteCount (base c) n v → ‖middleRow c visible stage K A j n v‖ ≤ L * ‖v‖

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K A A₀ Ag : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {C B : ℝ}

theorem Hidden.double {K : ℕ → ℕ → Op completedHilbert} (h : Hidden c visible K C) (hC : 0 ≤ C) :
    Hidden c visible K (2 * C) := by
  refine ⟨h.symmetric, ?_, h.vacuum, h.motion⟩
  intro j hj n v hv
  obtain ⟨hN, hStep⟩ := h.step j hj n v hv
  exact ⟨hN, hStep.trans (by gcongr; linarith)⟩

/-- Readback for the very two colours installed in the selected factor.
The final clause transports each signed action from the original rows. -/
structure FromRows (c : Constants) (s : Schedule) (visible first : ℕ) (stage : ℕ → ℕ)
    (K A : Bool → ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert)
    (T : Bool → ℕ → Op completedHilbert) (C B : ℝ)
    (U : Unitary completedHilbert completedHilbert) : Prop where
  ordered : Ordered c s visible first stage K near T (2 * C) B U
  read : ∀ i j, first ≤ j → ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
    let M := middle c visible stage j
    difference c visible stage (T i) j v =
      M (A i n j (M v) - ∑' k, if visible ≤ k then commonTerm c visible stage (K i) n k (M v) else 0)
  bands : OuterBands c B 9 U
  joint : JointOrders (base c).F U
  action : ∀ out,
    (∀ i j, visible ≤ j → ∀ n,
      FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (K i n j)) →
    (∀ j ≥ first, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (near j)) →
    (∀ i j, first ≤ j → ∀ n,
      FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (A i n j)) →
    FieldPair (base c) out U

/-- The price, hidden summands, projections, boundaries and position
tests are shared before choosing the field. -/
theorem install_raw (s : Schedule) (hC : 0 ≤ C)
    (hK : ∀ i, Hidden c visible (K i) C) (hNear : Position c first near)
    (h₀ : ∀ i, Raw c visible first stage (K i) (A₀ i) C)
    (hg : ∀ i, Raw c visible first stage (K i) (Ag i) C)
    (hB : B ∈ Ioc 0 (c.mass * r visible)) (hFirst : visible + 7 ≤ first)
    (hSelect : ∀ j ≥ first, ∀ v : completedHilbert.E,
      let w := middle c visible stage j v
      ∑ i ∈ Finset.Icc (j - 7) (j + 4),
        outerVisibleCarrierProjection completedSectors c visible i stage w = w) :
    ∃ (U₀ Ug : FactorMap (elementaryBoundary c)) (T₀ Tg : Bool → ℕ → Op completedHilbert),
      FromRows c s visible first stage K A₀ near T₀ C B U₀.map ∧
      FromRows c s visible first stage K Ag near Tg C B Ug.map := by
  have extend (i : Bool) (D : ℕ → ℕ → Op completedHilbert)
      (hD : Raw c visible first stage (K i) D C) :=
    exists_middleExtension c visible first stage (K i) D hC (hK i) hFirst hSelect
      hD.symmetric hD.step hD.motion hD.middleBound
  choose T₀ hT₀ hRead₀ hAction₀ using fun i => extend i (A₀ i) (h₀ i)
  choose Tg hTg hReadg hActiong using fun i => extend i (Ag i) (hg i)
  obtain ⟨U₀, Ug, hU₀, hUg, hB₀, hBg, hJ₀, hJg⟩ :=
    install_both s (by positivity : 0 ≤ 2 * C) (fun i => (hK i).double hC) hNear hT₀ hTg hB
  refine ⟨U₀, Ug, T₀, Tg, ⟨hU₀, hRead₀, hB₀, hJ₀, ?_⟩, ⟨hUg, hReadg, hBg, hJg, ?_⟩⟩
  · intro out hHidden hPos hRaw
    exact hU₀.fieldPair hB.1 fun i => hAction₀ i out near (hHidden i) hPos (hRaw i)
  · intro out hHidden hPos hRaw
    exact hUg.fieldPair hB.1 fun i => hActiong i out near (hHidden i) hPos (hRaw i)

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
