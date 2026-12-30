import QG.Scalar.Scattering.UpperClock.Operators.FieldTrialActions
import QG.Scalar.Scattering.UpperClock.TrialRows.FieldShellDecision
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalAssembly
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreReserve

/-! The physical coarse and fine rounding act on the selected ordered
Gram sum. All cut decisions use the same relative energy graph. -/

noncomputable section
open Filter Set MeasureTheory QG.Recognition QG.Spectral
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open QG.Scalar.Binding BoundedBlockSpectrum
open private coarseFreeEnergy_selfAdjoint coarseTrialEnergy_selfAdjoint from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial

variable {c : Constants} (x : Realized c) {M : UpperMesh} (d : Design c M)
  {a : ℝ} {m : ℕ} (A : Data x d.windows a m)
  {C₀ b₀ ε : ℝ}
  (b L : ℕ → ℝ) (ps : ℕ → List TrialRealTaylorTerm) {J : ℕ} (hJ : 3 ≤ J)
  (hb : ∀ j ≥ J, 0 < b j) (hbj : ∀ j ≥ J, b j ≤ (j : ℝ)^18) (hL : ∀ j ≥ J, 0 < L j)
  (S : ∀ j : {j : ℕ // J ≤ j},
    TrialOrderedGramStageData x A.profiles A.a_pos C₀ b₀ ε (hJ.trans j.property)
      (hb j j.property) (hbj j j.property) (hL j j.property) (ps j))
  (hpay : ∀ i ≥ m, ∃ hj : J ≤ d.windows.stage (scale i),
    (S ⟨d.windows.stage (scale i), hj⟩).onset ≤ scale i)

variable (ζ : ℕ → ℝ → ℝ) (hζ : ∀ i, Measurable (ζ i))

/-- Both rounding coefficients can be selected for the actual ordered rows
and their compressions. The resulting joint spectrum uses the exact spatial
resolution and restricts to the original free resolution off the active set.
The same coefficients give the first boundary test, the second boundary
tests, the coordinate identity on the active set and the two field actions. -/
theorem exists_trialOrderedGramRounded {ϑ : Canonical.LogMass.Cutoff}
    (V : Canonical.CellReserve.Data x M ϑ) (q : ℕ → ℝ)
    (hq : ∀ i, 16 ≤ q i) (hSep : ∀ i, 2 * q i ≤ q (i+1) / 2)
    (hLim : Tendsto q atTop atTop) (hε : 0 ≤ ε) (hsmall : 24*ε/c.mass ≤ 1/200) :
    let C := fun i => if m ≤ i then trialOrderedGramShell x (hζ i) d A i
      (trialOrderedGramDyadic x d A b L ps hJ hb hbj hL S hpay i) else 0
    let hq₀ : ∀ i, 0 < q i := fun i => by linarith [hq i]
    ∃ (G : TrialShellBounds x.F.energy C (c.mass*a) (24*ε/c.mass))
      (s₀ s₁ : ℕ → ℝ) (F : FixedRowHilbertSum x.H)
      (E : Spectral x.H Four) (R : ∀ i : Option ℕ, Spectral (F.block i) Four),
      IsSelfAdjoint G.operator ∧
      (∀ (out : Bool) (v w : x.H.E), Graph x.F.energy.operator v w →
        Tendsto (fun t => ∑' i, C i (x.F.free t v)) (times out) (𝓝 0)) ∧
      F.fixed = 1 ∧
      F.row = coarseTrialRow
        (fun i => coarseRoundedTrialCut x (hq₀ i) (G.compression_selfAdjoint (32*q i)) (s₀ i)) ∧
      (∀ i, x.F.energy.P (Iio (2 * q i)) * F.row i = F.row i) ∧
      (∀ i, 0 < s₀ i ∧
        ‖(s₀ i : ℂ) • (G.compression (32*q i) * G.compression (32*q i))‖ ≤ Real.exp (-q i) ∧
        (boundedSpectrum (coarseTrialEnergy x (q i) (G.compression (32*q i)) (s₀ i))
          (coarseTrialEnergy_selfAdjoint x (hq₀ i) (G.compression_selfAdjoint (32*q i)) (s₀ i))).P {q i}
          = 0) ∧
      (∀ i, 0 < s₁ i ∧
        ‖(s₁ i : ℂ) • secondTrialGram (F.row i) (coarseFreeEnergy x (q i)) (G.compression (32*q i))‖
          ≤ Real.exp (-q i) ∧
        ∀ j, (R (some i)).P (Prod.fst ⁻¹' {q j}) = 0 ∧
          (R (some i)).P (Prod.fst ⁻¹' {c.mass * M.edge j}) = 0) ∧
      (∀ i U, MeasurableSet U → (R i).P (Prod.fst ⁻¹' U) =
        (boundedSpectrum (shellSecondTrialRow x G F q hq₀ s₁ i)
          (shellSecondTrialRow_selfAdjoint x G F q hq₀ s₁ i)).P U) ∧
      (∀ B : Set Space3, MeasurableSet B →
        E.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B)) ∧
      (∀ B, MeasurableSet B → Commute A.active (E.P B)) ∧
      (∀ B, MeasurableSet B → E.P B * (1 - A.active) = x.F.charge.P B * (1 - A.active)) ∧
      (∀ i : ℕ, ∀ B, MeasurableSet B → ∀ v,
        F.coordinates (E.P B (A.active v)) (some i) =
          (R (some i)).P (coarseRowTrialCharge q i ⁻¹' B) (F.coordinates (A.active v) (some i))) ∧
      (∀ j, Canonical.UpperClock.fittedCell E M j * x.F.number.P {(4 : ℝ)} =
        cellProjection x M j * x.F.number.P {(4 : ℝ)}) ∧
      (∀ j, Canonical.UpperClock.fittedCell E M j * V.R4 j = V.R4 j) ∧
      (∀ i out, FieldAction out (fieldFamilies x) (fieldFamilies x) (F.row i)) ∧
      (∀ i p, p ∈ range (fun j => c.mass * M.edge j) ∪ range q → ∀ out,
        FieldAction out (fieldFamilies x) (fieldFamilies x)
          ((boundedSpectrum
            (secondTrialBlock (F.row i) (coarseFreeEnergy x (q i)) (G.compression (32*q i)) (s₁ i))
            (secondTrialBlock_selfAdjoint (F.rowProjection i) (coarseFreeEnergy_selfAdjoint x (hq₀ i))
              (G.compression_selfAdjoint (32*q i)) (s₁ i))).P (Iio p))) := by
  intro C hq₀
  obtain ⟨G, hG, hrows, _⟩ := trialOrderedGramDyadic_graph x d A b L ps hJ hb hbj hL S hpay
    ζ hζ hε (hsmall.trans_lt (by norm_num))
  have hSpatial (i : ℕ) (B : Set Space3) (hB : MeasurableSet B) :
      Commute (C i) (x.F.charge.P (Prod.snd ⁻¹' B)) := by
    dsimp only [C]
    split_ifs with hi
    · exact trialOrderedGramShell_charge x d A i (hζ i) hB
        ((trialOrderedGramDyadic_spec x d A b L ps hJ hb hbj hL S hpay i hi).2.2.1 B hB)
    · exact Commute.zero_left _
  have hA (i : ℕ) : Commute (C i) A.active :=
    ((hrows i).2.1.trans (hrows i).1.symm : C i * A.active = A.active * C i)
  have hEdge (j : ℕ) : 0 < c.mass * M.edge j :=
    mul_pos (Real.sqrt_pos.2 (div_pos c.quantum c.gravity)) (M.low.trans_le (M.first ▸ M.ordered.monotone (Nat.zero_le j)))
  have hComp (i : ℕ) (out : Bool) :
      FieldAction out (fieldFamilies x) (fieldFamilies x) (G.compression (32*q i)) := by
    obtain ⟨hWick, hGram⟩ := fieldTrialStages x out
    exact fieldTrialOrderedGramCompression x d A b L ps hJ hb hbj hL S hpay hWick hGram ζ hζ G _
  obtain ⟨s₀, s₁, F, E, R, hFixed, hF, hSupport, hCoarse, hFine,
    hEnergy, hSpace, hActive, hOutside, hCoordinates, hRowAct, hCutAct⟩ :=
    exists_fieldShellDecision x A G q (fun j => c.mass * M.edge j)
      hq hEdge hSep hLim hsmall hA hSpatial hComp
  exact ⟨G, s₀, s₁, F, E, R, hG,
    fun out _ _ h => G.interaction_freeEnds x (fun i => (hrows i).2.2.1) out h,
    hFixed, hF, hSupport, hCoarse, hFine, hEnergy, hSpace, hActive, hOutside, hCoordinates,
    fittedCell_fourOccupation_of_outside A E hOutside,
    fittedCell_fourReserve_of_outside A V E hOutside, hRowAct, hCutAct⟩

end QG.Scalar.Scattering
