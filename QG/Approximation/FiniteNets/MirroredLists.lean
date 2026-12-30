import QG.Approximation.FiniteNets.PricedLists

/-! Choose the stage tests closed under both reflections. Four inverse images still contain neighborhoods of each fixed label eventually. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

variable {H : Hilbert} {c : Constants} {D : Dynamics H c.hbar} {L : LabelLists}
    {l : ℕ → ℕ} {j k : ℕ} {v : Fin k → H.E} {ε : ℝ}

def Mirrors (L : LabelLists) : Prop :=
  ∀ n j, ∀ z ∈ L.sets n j, scalarLabel z ∈ L.sets n j ∧ reverseLabel z ∈ L.sets n j

theorem scalar_square (z : Label) : scalarLabel (scalarLabel z) = z := by
  simp [scalarLabel]

theorem reverse_square (z : Label) : reverseLabel (reverseLabel z) = z := by
  simp [reverseLabel]

theorem reverse_scalar (z : Label) :
    reverseLabel (scalarLabel z) = scalarLabel (reverseLabel z) := by
  simp [scalarLabel,reverseLabel]

def LabelLists.reflected (L : LabelLists) : LabelLists where
  sets n j := {z ∈ L.sets n j | scalarLabel z ∈ L.sets n j ∧
    reverseLabel z ∈ L.sets n j ∧ scalarLabel (reverseLabel z) ∈ L.sets n j}
  grows n _ _ h _ hz :=
    ⟨L.grows n h hz.1,L.grows n h hz.2.1,L.grows n h hz.2.2.1,L.grows n h hz.2.2.2⟩
  cover n z := by
    have ev (x : Label) : ∀ᶠ j in atTop, L.sets n j ∈ 𝓝 x := by
      obtain ⟨i,hi⟩ := L.cover n x
      exact (eventually_ge_atTop i).mono fun _ h => mem_of_superset hi (L.grows n h)
    have hs : Continuous scalarLabel := by unfold scalarLabel; fun_prop
    have hr : Continuous reverseLabel := by unfold reverseLabel; fun_prop
    obtain ⟨j,h,h₁,h₂,h₃⟩ :=
      ((ev z).and ((ev (scalarLabel z)).and ((ev (reverseLabel z)).and
        (ev (scalarLabel (reverseLabel z)))))).exists
    refine ⟨j,?_⟩
    filter_upwards [h,(hs.tendsto z).eventually h₁,(hr.tendsto z).eventually h₂,
      ((hs.comp hr).tendsto z).eventually h₃] with x hx h₁ h₂ h₃
    exact ⟨hx,h₁,h₂,h₃⟩

theorem LabelLists.mirrors (L : LabelLists) : Mirrors L.reflected := by
  intro n j z h
  exact ⟨⟨h.2.1,by rw [scalar_square]; exact h.1,
    (reverse_scalar z).symm ▸ h.2.2.2,by rw [reverse_scalar,scalar_square]; exact h.2.2.1⟩,
    ⟨h.2.2.1,h.2.2.2,by rw [reverse_square]; exact h.1,by rw [reverse_square]; exact h.2.1⟩⟩

theorem PricedLists.reflect (a : PricedLists (c := c) D L l) :
    PricedLists (c := c) D L.reflected l :=
  ⟨a.stable,a.words,fun n j => (a.small n j).subset (image_mono fun _ hz => hz.1)⟩

theorem Priced.symmetric_lists (a : Priced D) (hw : Cutoffs.HalfStep D) :
    ∃ L l, PricedLists (c := c) D L l ∧ Mirrors L := by
  obtain ⟨L,l,h⟩ := a.lists (c := c) hw
  exact ⟨L.reflected,l,h.reflect,L.mirrors⟩

end QG.Approximation
