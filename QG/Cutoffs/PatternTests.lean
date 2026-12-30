import QG.Cutoffs.Slots
import QG.Cutoffs.StageCosts
import QG.Cutoffs.RadialData

/-! Use only ordinary, undifferentiated tests in the finite comparisons. The same
conversion applies to both prescribed fits. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction

variable {c : Constants} {p : Plan c} {q : Approximation.Degrees}

abbrev PatternValues (H : Hilbert) := ∀ n, Pattern n → Sample n → H.E

def fromPatterns {H : Hilbert} (P : PatternValues H) : Values H :=
  fun n w z => P (n+n+1) (pattern w) (slots z)

def Presented (X : WallValues p) : Prop :=
  ∀ a d, Even d → ∀ t n (w : Mixed n) z,
    X a (d,t) (n+n+1) ((pattern w).map mark) (slots z) = X a (d,t) n w z

theorem Visits.valuesPresented (V : Visits p) : Presented (p := p) V.values :=
  fun a d hd t _ => (V.runs a d hd t).slots

theorem Visits.imagesPresented (V : Visits p) (k : ℕ) :
    Presented (p := p) (V.images k) :=
  fun a _ hd t _ => V.imageSlots a hd t k

def FiniteBlocks.ofPatterns (V : Visits p) {X : WallValues p} (hx : Presented (p := p) X)
    (Y : ∀ a, ℕ → PatternValues (p.H a))
    (test : ∀ g s j, 1 ≤ j → ∀ n (w : Pattern n) K, IsCompact K → ∃ N,
      ∀ a : Site, a.g = g → a.s = s → InBox a j →
        BlockBounds V.schedule (fun d => Y a d n w) (fun m => X a m n (w.map mark)) K N) :
    FiniteBlocks V X where
  bare a d := fromPatterns (Y a d)
  tests g s j hj n w K hK := by
    obtain ⟨N,hN⟩ := test g s j hj _ (pattern w) _ (hK.image continuous_slots)
    refine ⟨N,fun a hg hs ha => ?_⟩
    have h := hN a hg hs ha
    refine ⟨h.even,fun i hi d h₁ h₂ he z hz =>
      h.step i hi d h₁ h₂ he _ (Set.mem_image_of_mem _ hz),?_⟩
    intro i hi d h₁ h₂ he t z hz
    have hb := h.wall i hi d h₁ h₂ he t _ (Set.mem_image_of_mem slots hz)
    rw [hx a d he t] at hb
    exact hb

def RadialData.patternCosts (I : RadialData p) {C : Continuum c.hbar}
    {U : Placement I.regulator C} {Z : PatternValues C.H}
    (hq : p.series.threshold = q.threshold) (m : ℕ → ℕ)
    (L : ∀ n, Pattern n → ℕ → Set (Sample n))
    (nested : ∀ n w, Monotone (L n w))
    (cover : ∀ n w z, ∃ k, L n w k ∈ 𝓝 z)
    (cost : ∀ n w (a : Site), let j := eligible m a.g a.s
      0 < j → m j ≤ min a.g a.s → InBox a j → ∀ z ∈ L n w j, ∃ ε P,
        StageCosts q (Approximation.countIndex a.g a.s) ε (j : ℝ)⁻¹ P
          (fun t => U a (I.visits.values a t n (w.map mark) z)) (Z n w z)) :
    StageTests I.regulator C U I.visits.values (fromPatterns Z) := by
  refine .ofCosts hq m (fun _ w i => slots ⁻¹' L _ (pattern w) i)
    (fun _ w _ _ hi => Set.preimage_mono (nested _ _ hi)) ?_ ?_
  · intro n w z
    obtain ⟨k,hk⟩ := cover _ (pattern w) (slots z)
    exact ⟨k,continuous_slots.continuousAt hk⟩
  · intro n w a j hj hm hb z hz
    obtain ⟨ε,P,hs⟩ := cost _ (pattern w) a hj hm hb (slots z) hz
    refine ⟨ε,P,hs.slack,hs.initial,hs.subsequent,?_⟩
    intro d hd hl t
    have hw := hs.wall d hd hl t
    rw [(I.visits.runs a d hd t).slots] at hw
    exact hw

end QG.Cutoffs
