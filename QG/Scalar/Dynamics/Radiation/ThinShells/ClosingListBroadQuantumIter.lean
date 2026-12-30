import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadMenuIndices
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadMenuIter
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadQuantumFlow

/-! Quantum menus closed under cofinal reindexing, impulses and two flow families. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Any fixed sequence of admissible laboratory letters starting from the vacuum
is covered by a totally bounded menu at each meeting index. -/
theorem broad_quantum_iter (c : Constants)
    (U V : Bool → ℕ → ℝ → Unitary completedHilbert completedHilbert)
    (hU : ∀ b j v, Continuous (fun t => U b j t v))
    (hV : ∀ b j v, Continuous (fun t => V b j t v)) :
    ∃ (A : ℕ → Set completedHilbert.E)
        (H : (ℕ → ℝ) → (ℕ → completedHilbert.E) → Prop),
      (∀ j, TotallyBounded (A j)) ∧
      (∀ {L v}, H L v → ∀ᶠ n in atTop,
        ∀ j, (L n)^(99/100 : ℝ)/8 ≤ c.mass*r j → v n ∈ A j) ∧
      (∀ {L}, Tendsto L atTop atTop → H L (fun _ => completedSectors.vac)) ∧
      (∀ {L v φ}, H L v → Tendsto φ atTop atTop → H (L ∘ φ) (v ∘ φ)) ∧
      (∀ {L b}, SmallSignal L b → ∀ {v}, H L v → ∀ z : Label,
        H L (fun n => (lateShear c).W completedSectors whiteBasis
          (dilate (L n) ((L n*b n) • amplitude c.hbar z)) (v n))) ∧
      (∀ {L v}, Tendsto L atTop atTop → H L v → ∀ {j : ℕ → ℕ} {t : ℕ → ℝ},
        (∀ᶠ n in atTop, c.mass*r (j n) ≤ 8*L n ∧ |t n| ≤ (L n)^2) →
        ∀ b : Bool, H L (fun n => U b (j n) (t n) (v n)) ∧
          H L (fun n => V b (j n) (t n) (v n))) := by
  obtain ⟨FI, hFI, hImpulse⟩ := broad_compact_impulses c
  obtain ⟨FU, hFU, hFlowU⟩ := broad_quantum_flow c U hU
  obtain ⟨FV, hFV, hFlowV⟩ := broad_quantum_flow c V hV
  let F (m : ℕ) (S : Set completedHilbert.E) := FI m S ∪ (FU m S ∪ FV m S)
  have hF (m : ℕ) (S : Set completedHilbert.E) (hS : TotallyBounded S) :
      TotallyBounded (F m S) := (hFI m S hS).union ((hFU m S hS).union (hFV m S hS))
  obtain ⟨C, P, hC, hStart, hCover, hReindex, hStep⟩ :=
    broad_menu_iter (fun _ => {completedSectors.vac})
      (fun _ => isCompact_singleton.totallyBounded) F hF
  obtain ⟨N, hN⟩ := broad_menu_limits c
  let A (j : ℕ) : Set completedHilbert.E := ⋃ m ∈ Iic (N j), C m
  let H (L : ℕ → ℝ) (v : ℕ → completedHilbert.E) := Tendsto L atTop atTop ∧ P L v
  have hApply {L : ℕ → ℝ} {v w : ℕ → completedHilbert.E} (hv : H L v)
      (hw : ∀ᶠ n in atTop, ∀ S : Set completedHilbert.E, v n ∈ S → w n ∈ F ⌈L n⌉₊ S) :
      H L w :=
    ⟨hv.1, hStep hv.2 hv.2 (hw.mono fun _ hn S hMem _ => hn S hMem)⟩
  refine ⟨A, H, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact (totallyBounded_biUnion (finite_Iic (N j))).mpr fun m _ => hC m
  · intro L v hv
    filter_upwards [hCover hv.2, hv.1.eventually_ge_atTop 1] with n hn hl
    intro j hj
    exact mem_iUnion₂.mpr ⟨⌈L n⌉₊, hN hl hj, hn⟩
  · intro L hL
    exact ⟨hL, hStart hL (Eventually.of_forall fun _ => mem_singleton _)⟩
  · intro L v φ hv hφ
    exact ⟨hv.1.comp hφ, hReindex hv.2 hφ⟩
  · intro L b hs v hv z
    apply hApply hv
    exact (hImpulse hs z).mono fun n hn S hMem => Or.inl (hn S (v n) hMem)
  · intro L v hL hv j t ht b
    constructor
    · apply hApply hv
      filter_upwards [hFlowU hL, ht] with n hn ht
      intro S hMem
      exact Or.inr (Or.inl (hn (j n) ht.1 b (t n) ht.2 S (v n) hMem))
    · apply hApply hv
      filter_upwards [hFlowV hL, ht] with n hn ht
      intro S hMem
      exact Or.inr (Or.inr (hn (j n) ht.1 b (t n) ht.2 S (v n) hMem))

end QG.Scalar.Dynamics.Radiation
