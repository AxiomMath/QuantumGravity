import QG.Scalar.Integration.SlowRows.RegisteredSlowGenerator

/-! Assemble the orthogonal maximum blocks before the energy slabs and their boundary
corrections. `sp:I:obs:slow-block`. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Scattering
open Canonical.RadialDelay (Bump Windows)
open Canonical.CellFrame (decaysOnFree)
open Scattering.RadialRegistration (base)
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable (c : Constants) (W : Windows) (Ec : ℝ) (g : Bump)
    (D : ℕ → ℝ) (K : ℕ → Op completedHilbert) (first : ℕ)

/-- The maximum floor is chosen on the same tail as the other starts.
Each distance here is the whole-list distance D′ at its own maximum. -/
def slowFamily (j : ℕ) : Op completedHilbert :=
  if first ≤ j then slowGenerator c W Ec g (D j) K j else 0

theorem slowFamily_support (j : ℕ) :
    let P := slowProjection c W Ec j
    let G := slowFamily c W Ec g D K first j
    P * G * P = G := by
  dsimp only [slowFamily]
  split
  · exact slowGenerator_support c W Ec g (D j) K j (slowProjection_project c W Ec j).1
      (slowProjection_project c W Ec j).2
  · rw [mul_zero, zero_mul]

theorem slowFamily_orthogonal {j k : ℕ} (h : j ≠ k) :
    slowFamily c W Ec g D K first j * slowFamily c W Ec g D K first k = 0 := by
  rw [← slowFamily_support c W Ec g D K first j, ← slowFamily_support c W Ec g D K first k,
    mul_assoc _ (slowProjection c W Ec j), ← mul_assoc (slowProjection c W Ec j),
    ← mul_assoc (slowProjection c W Ec j), slowProjection_orthogonal c W Ec h]
  simp only [zero_mul, mul_zero]

variable {c K} {lo hi C : ℝ} {p : ℕ}

/-- One start works uniformly for arbitrary later whole-list tests.
The right test kills the free component. The left test restores split
families after the shell sum, at each of the two scattering ends. -/
theorem slow_blocks (hC : 0 ≤ C)
    (hk : ∀ᶠ k in atTop, SlowKernel c lo hi C p k (K k)) :
    ∀ᶠ first : ℕ in atTop, ∀ D : ℕ → ℝ, (∀ j ≥ first, r j ^ 210 ≤ D j) →
    let G := slowFamily c W Ec g D K first
    SlowBlocks c W Ec G ∧ (∀ j, decaysOnFree (base c) (G j)) ∧
      (∀ out j, FieldAction out (fieldFamilies (base c)) (groupFamilies (base c)) (G j)) ∧
      ∀ j ≥ first, let X := slowMask c W Ec g (D j) j
        HasSum (fun k => X * slowShell K j k * X) (G j) := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hk.and slowWeight_energy_onset)
  filter_upwards [eventually_ge_atTop n] with first hFirst D hD
  intro G
  have hKernel (j : ℕ) (hj : first ≤ j) (k : ℕ) (hjk : j ≤ k) :=
    (hn k ((hFirst.trans hj).trans hjk)).1
  have hPos (j : ℕ) (hj : first ≤ j) : D j ≠ 0 :=
    ((pow_pos (radialDyad_pos j) 210).trans_le (hD j hj)).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    unfold G slowFamily
    split
    · next hj =>
      exact slowGenerator_block W Ec g (D j) hC (hKernel j hj) (hn j (hFirst.trans hj)).2
    · refine ⟨IsSelfAdjoint.zero _, ?_, ?_, ?_⟩
      · intro Q
        rw [mul_zero, zero_mul]
      · intro P
        rw [mul_zero, zero_mul]
      intro M v
      simp only [smul_zero, zero_apply]
      exact ((M.realAction_apply (base c) 0).symm.trans (map_zero _)).symm
  · intro j
    unfold G slowFamily
    split
    · next hj => exact slowGenerator_free c W Ec g (D j) K j (hPos j hj)
    · intro out v
      exact tendsto_const_nhds
  · intro out j
    unfold G slowFamily
    split
    · next hj =>
      intro u hu ε hε
      obtain ⟨v, hv, he⟩ := slowGenerator_field W Ec g (D j) hC (hKernel j hj)
        (hPos j hj) out u hu ε hε
      exact ⟨v, groupFamilies_field (base c) hv, he⟩
    · change FieldAction out (fieldFamilies (base c)) (groupFamilies (base c)) (0 : Op (base c).H)
      intro u _
      simp only [zero_apply]
      exact (fieldClose out (groupFamilies (base c))).zero_mem
  · intro j hj
    rw [show G j = slowGenerator c W Ec g (D j) K j from ite_eq_left hj]
    exact slowGenerator_hasSum W Ec g (D j) hC (hKernel j hj)

end QG.Scalar.Integration.RegisteredSplitting
