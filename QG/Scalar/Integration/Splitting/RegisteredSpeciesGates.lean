import QG.Scalar.Integration.Splitting.RegisteredSpeciesInstallation

/-! Schedule changes that preserve the actual narrow conversion windows. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredSpeciesBlocks

open ScalarModel ScalarModel.BH Boson
open RegisteredSpeciesCompression RegisteredConversionRow RegisteredConversionWindow

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {D : PairDyads} {c : Constants} {s : Schedule} {stage : ℕ → ℕ}
    {a : ℝ} {ha : 0 < a} {L : ℕ → Op completedHilbert} {B : ℝ} {first : ℕ}

private theorem compression_eq_of_gates {s' : Schedule}
    (same : ∀ j ≥ first, narrow c s j = narrow c s' j) (A : Set ℝ) (stop : ℕ) :
    compression D c s stage ha L A first stop = compression D c s' stage ha L A first stop := by
  have hSum :
      (∑ j ∈ Finset.Ico first stop, speciesRow D c s stage ha L j) =
        ∑ j ∈ Finset.Ico first stop, speciesRow D c s' stage ha L j := by
    apply Finset.sum_congr rfl
    intro j hj
    unfold speciesRow row
    rw [same j (Finset.mem_Ico.mp hj).1]
  simp only [compression, hSum]

/-- Equal narrow gates at every retained window give the same installation,
with the original generator, its evolution and the boundary unitary. -/
theorem Installed.of_gates {V : Unitary completedHilbert completedHilbert}
    (h : Installed D c s stage ha L B first V) {s' : Schedule}
    (same : ∀ j ≥ first, narrow c s j = narrow c s' j) :
    Installed D c s' stage ha L B first V := by
  have hCompression (A : Set ℝ) (stop : ℕ) :
      compression D c s stage ha L A first stop = compression D c s' stage ha L A first stop :=
    compression_eq_of_gates same A stop
  have hSlab : Kslab D c s stage ha L B first = Kslab D c s' stage ha L B first :=
    funext fun j => hCompression _ _
  have hFull : Kfull D c s stage ha L B first = Kfull D c s' stage ha L B first :=
    funext fun j => hCompression _ _
  have hDiag : Kdiag D c s stage ha L B first = Kdiag D c s' stage ha L B first := by
    funext j
    simp only [Kdiag, hCompression]
  unfold Installed at h ⊢
  rw [← hSlab, ← hFull, ← hDiag]
  exact h

end QG.Scalar.Integration.RegisteredSpeciesBlocks
