import QG.ScalarModel.Transport

/-! Volumes I and V · One registered whole output before all masks, at each fixed finite
size, with complete input and integrated record comparisons. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace Transport

variable {hbar : ℝ} (A : Arrays hbar) (C : Continuum hbar)
  (U : ∀ i, Unitary (A.H i) C.H)

/-- Map an arbitrary finite input through its given converging
representatives. The operation includes all flags. Use one registration
before any postprocessing choice, including release of any subset. -/
def allMasks :=
  ∀ (m : ℕ) (v : Iso (Dits m) C.H) (f : ∀ i, Iso (Dits m) (A.H i)),
    (∀ j : Fin m, Tendsto (fun i => U i (f i (ket j))) A.grid.tail (𝓝 (v (ket j)))) →
    ∀ (K : Hilbert) (F : Channel C.H K), ∃ G : ∀ i, Channel (A.H i) K,
      (∀ i B, (G i).pull B = isometry (U i).toLinearIsometry (F.pull B)) ∧
      ∀ (n : ℕ) (L : Finset (Fin n) → Hilbert) (D : ∀ z, Channel K (L z)),
      ∀ ε > (0:ℝ), ∀ᶠ i in A.grid.tail,
        ErrorLE (isometry (f i) ∘ (G i).pull) (isometry v ∘ F.pull) ε ∧
        ∀ z, ErrorLE (isometry (f i) ∘ (G i).pull ∘ (D z).pull)
          (isometry v ∘ F.pull ∘ (D z).pull) ε

/-- The supplied reached columns can depend on the earlier Borel record.
Sum the squared errors over masks' retained slots and the idle basis.
At an event of probability zero no normalized poststate is used. -/
def onFlags :=
  ∀ (n : ℕ) (w : Fin n → List (BoundedLetter n)) (K : Set (Fin n → ℝ)), IsCompact K →
  ∀ (Y R : Type) [MeasurableSpace Y] [StandardBorelSpace Y] [Countable R]
    (μ : Measure Y) [IsFiniteMeasure μ] (v : Fin n → Y → Idle C.H R),
    (∀ j, MemLp (v j) 2 μ) → ∀ ε > (0:ℝ), ∀ᶠ i in A.grid.tail,
      ∀ t ∈ K, ∀ mask : Finset (Fin n),
        (∑ j ∈ mask, ∫⁻ y, ∑' r, ENNReal.ofReal
          (‖wordError A C (fun k => (U k).toLinearIsometry)
            (w j) i t (v j y r)‖ ^ 2) ∂μ) < ENNReal.ofReal (ε^2)

variable {c : Constants}

def registers (x : Realized c) :=
  ∀ bg bs, ∀ d ∈ ([actualLevel, fun _ => none] :
    List (Setting bg bs x.Q.cutoff.series.threshold → Level)),
    let a := x.Q.cutoff.array bg bs d
    let u : ∀ i, Unitary (a.H i) x.H := fun i => x.Q.embed (site i)
    allMasks a x.C u ∧ onFlags a x.C u

theorem twoMasks (h : allMasks A C U) {m : ℕ}
    {v : Iso (Dits m) C.H} {f : ∀ i, Iso (Dits m) (A.H i)}
    (b : ∀ j : Fin m, Tendsto (fun i => U i (f i (ket j))) A.grid.tail (𝓝 (v (ket j))))
    {K : Hilbert} (F : Channel C.H K) {n : ℕ} {L : Finset (Fin n) → Hilbert}
    (D : ∀ z, Channel K (L z)) {ε : ℝ} (he : 0 < ε) (s t : Finset (Fin n)) :
    ∃ G : ∀ i, Channel (A.H i) K, ∀ᶠ i in A.grid.tail,
      ∀ z ∈ ({s,t} : Set (Finset (Fin n))),
        ErrorLE (isometry (f i) ∘ (G i).pull ∘ (D z).pull)
          (isometry v ∘ F.pull ∘ (D z).pull) ε := by
  obtain ⟨G, _, tests⟩ := h m v f b K F
  refine ⟨G, ?_⟩
  filter_upwards [tests n L D ε he] with i hi using fun z _ => hi.2 z

end Transport

end QG.ScalarModel
