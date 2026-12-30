import QG.Recognition.Normal
import QG.Recognition.Amplification

/-! Normal two-outcome instruments, with a spectral pointer on each Borel
event. The identification channel acts on all idle blocks simultaneously. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

open scoped Classical

variable {H K : Hilbert} {R : Type}

def selected (V : Between H K) (b : Bool) (D : Set Bool) :=
  if b ∈ D then V else 0

theorem selectedBound (V : Between H K) (b : Bool) (D : Set Bool) (x : H.E) :
    ‖selected V b D x‖ ^ 2 ≤ ‖V x‖ ^ 2 := by
  by_cases h : b ∈ D <;> simp [selected, h]

theorem selectedAdd (V : Between H K) (b : Bool) {D : ℕ → Set Bool}
    (hd : Pairwise (fun i j => Disjoint (D i) (D j))) (ρ : Density H.E) (T : Op K) :
    HasSum (fun n => ρ.read (sandwich (selected V b (D n)) T))
      (ρ.read (sandwich (selected V b (⋃ n, D n)) T)) := by
  by_cases h : b ∈ ⋃ n, D n
  · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
    have he : selected V b (⋃ n, D n) = selected V b (D m) := by simp [selected, h, hm]
    rw [he]
    refine hasSum_single m fun n hn => ?_
    have hh := Set.disjoint_left.mp (hd hn.symm) hm
    simp [selected, hh, sandwichZero, Density.read]
  have hx (n) : b ∉ D n := fun hn => h (Set.mem_iUnion.mpr ⟨n, hn⟩)
  simp [selected, h, hx, sandwichZero, Density.read]

def binaryInstrument (V W : Between H K) (h : ∀ v, ‖V v‖ ^ 2 + ‖W v‖ ^ 2 = ‖v‖ ^ 2) :
    Instrument H K Unit Bool where
  event _ D := twoBranch (selected V true D) (selected W false D) fun v =>
    (add_le_add (selectedBound _ _ _ v) (selectedBound _ _ _ v)).trans_eq (h v)
  total _ := by
    apply sumUnital
    simpa [selected] using h
  countable _ _ _ hd ρ T := by
    simp only [twoBranch, add_apply, readAdd]
    exact (selectedAdd V true hd ρ T).add (selectedAdd W false hd ρ T)
  settings _ _ _ _ := measurable_const

variable {X : Type} [MeasurableSpace X] (B : Spectral H X) {s : Set X}

theorem splitNorm (hs : MeasurableSet s) (v : H.E) :
    ‖B.P s v‖ ^ 2 + ‖B.P sᶜ v‖ ^ 2 = ‖v‖ ^ 2 := by
  let := B.finite v
  rw [← B.mass _ _ hs, ← B.mass _ _ hs.compl, measureReal_add_measureReal_compl hs, lawMass]

def pointer (hs : MeasurableSet s) : Instrument H H Unit Bool :=
  binaryInstrument (B.P s) (B.P sᶜ) (splitNorm B hs)

theorem pointerEffect (hs : MeasurableSet s) : ((pointer B hs).event () {true}).pull 1 = B.P s := by
  refine operatorDiag fun v => ?_
  simp only [pointer, binaryInstrument, twoBranch, selected, Set.mem_singleton_iff, ite_true,
    Bool.false_eq_true, ite_false, add_apply, sandwichZero, add_zero, sandwichEntry, one_apply_eq_self]
  exact (fromSpectral B).self hs v

def inclusionChannel (J : Iso H K) : Channel H K :=
  let h : ∀ v, ‖J.toContinuousLinearMap v‖ ^ 2 + ‖(0 : Between H K) v‖ ^ 2 = ‖v‖ ^ 2 :=
    fun v => by simp
  ⟨twoBranch J.toContinuousLinearMap 0 (fun v => (h v).le), sumUnital h⟩

theorem appliesIffIncluded (J : Iso H K) (ρ : Density (Idle H R)) (σ : Density (Idle K R)) :
    Applies (inclusionChannel J) ρ σ ↔ Included J ρ σ := by
  have he (T : Op K) : (inclusionChannel J).pull T =
      (J.toContinuousLinearMap.adjoint.comp T).comp J.toContinuousLinearMap := by
    change (sandwich J.toContinuousLinearMap + sandwich (0 : Between H K)) T = _
    rw [add_apply, sandwichZero, add_zero]
    rfl
  simp only [Applies, Included, he]

def includeDensity (J : Iso H K) (ρ : Density (Idle H R)) : Density (Idle K R) where
  vec n := amplify R J.toContinuousLinearMap (ρ.vec n)
  trace_one := by
    have hn (v : Idle H R) : ‖amplify R J.toContinuousLinearMap v‖ = ‖v‖ :=
      le_antisymm (lp.norm_mono (by norm_num) fun j => (J.norm_map (v j)).le)
        (lp.norm_mono (by norm_num) fun j => (J.norm_map (v j)).ge)
    simpa only [hn] using ρ.trace_one

theorem includeBlocks (J : Iso H K) (ρ : Density (Idle H R)) :
    Included J ρ (includeDensity J ρ) := by
  intro i j T
  exact tsum_congr fun n => (sandwichEntry J.toContinuousLinearMap T (ρ.vec n i) (ρ.vec n j)).symm

end QG.Recognition
