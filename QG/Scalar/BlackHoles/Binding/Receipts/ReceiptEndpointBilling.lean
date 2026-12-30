import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptNativeReadings
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPhysicalMemory

/-! The actual joint endpoint bill, with the vacuum equipment contribution removed. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Binding.ReceiptEndpointBilling

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Recognition QG.Witness
open QG.Canonical QG.Canonical.ExchangeAdmission
open private finitePureMean pureStateMean pureMean from QG.Canonical.BlackHoles.ExchangeAdmission
open private swapBasis swap_diagonal from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFreeCharge
open private swapBasis_apply from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptMemoryRead

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F}
  {R T a b : ℝ} {L : Catch s R T a b} {H : Harmonics} (W : Swap x H L)

private theorem memoryVacuum_norm : ‖W.basis 0‖ = 1 := by
  rw [← swapBasis_apply W]
  exact (swapBasis W).orthonormal.norm_eq_one 0

private theorem memoryVacuum_mean :
    (Density.pure (W.basis 0) (memoryVacuum_norm W)).mean W.kit.A = 0 := by
  have hcut := swap_diagonal W ({0}ᶜ : Set ℝ) (measurableSet_singleton 0).compl 0
  have hprice : c.mass * L.charge (0 : Fin L.count → ℕ) = 0 := by simp [Catch.charge]
  simp only [hprice, swapBasis_apply, mem_compl_iff, mem_singleton_iff, not_true_eq_false, ite_false] at hcut
  have hz : W.kit.A.law (W.basis 0) ({0}ᶜ : Set ℝ) = 0 :=
    (lawZero W.kit.A (measurableSet_singleton 0).compl _).mpr hcut
  have hae : ∀ᵐ e ∂W.kit.A.law (W.basis 0), e = (0 : ℝ) := by
    rw [ae_iff]
    exact hz
  rw [pureMean]
  calc
    _ = ∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂W.kit.A.law (W.basis 0) :=
      lintegral_congr_ae (hae.mono fun _ he => by simp [he])
    _ = 0 := lintegral_zero

private theorem start_mean (Q : FreeCharge W) {v : x.H.E} (hv : ‖v‖ = 1) :
    (Density.pure (W.start v) ((startNorm W v).trans hv)).mean Q.total =
      (Density.pure v hv).mean x.D.energy := by
  let hu := (startNorm W v).trans hv
  let hb := memoryVacuum_norm W
  have hLeft : Reduced W.kit.split.left.pull
      (Density.pure (W.start v) hu) (Density.pure v hv) := by
    intro D
    simp [pureRead, Swap.start, W.kit.split.first, W.kit.split.inner,
      inner_self_eq_norm_sq_to_K, hb]
  have hRight : Reduced W.kit.split.right.pull
      (Density.pure (W.start v) hu) (Density.pure (W.basis 0) hb) := by
    intro D
    simp [pureRead, Swap.start, W.kit.split.second, W.kit.split.inner,
      inner_self_eq_norm_sq_to_K, hv]
  rw [Q.mean _ _ _ hLeft hRight, memoryVacuum_mean W, add_zero]

/-- The initial apparatus bill is finite exactly when the original field
energy is integrable. Its value is the original field energy. -/
theorem start_billing (Q : FreeCharge W) {v : x.H.E} (hv : ‖v‖ = 1) :
    (Integrable id (Q.total.law (W.start v)) ↔ Integrable id (x.D.energy.law v)) ∧
      (Integrable id (x.D.energy.law v) → startEnergy W Q v = rawMean x.D.energy v) := by
  have hs := (startNorm W v).trans hv
  have he := start_mean W Q hv
  have hf : Integrable id (Q.total.law (W.start v)) ↔ Integrable id (x.D.energy.law v) := by
    rw [← finitePureMean Q.nonnegative _ hs, ← finitePureMean x.D.positive v hv, he]
  refine ⟨hf, fun h => ?_⟩
  rw [startEnergy, ← pureStateMean Q.nonnegative _ hs (hf.mpr h),
    ← pureStateMean x.D.positive v hv h]
  exact congrArg ENNReal.toReal he

/-- On a fixed branch, finiteness of the complete joint endpoint energy
is equivalent to finiteness on both actual reduced outputs. -/
theorem finish_billing (Q : FreeCharge W) (physical : Bool) {v : x.H.E}
    {ρ : State x.H} {τ : State W.kit.equipment}
    (hρ : VectorInput W.kit.split.left.pull (W.finish physical v) ρ)
    (hτ : VectorInput W.kit.split.right.pull (W.finish physical v) τ) :
    Integrable id (Q.total.law (W.finish physical v)) ↔
      ρ.mean x.D.energy ≠ ⊤ ∧ τ.mean W.kit.A ≠ ⊤ := by
  let y := W.finish physical v
  have hf : Reduced W.kit.split.left.pull (Density.pure y hρ.1) ρ :=
    fun D => (hρ.2 D).trans (pureRead _ _ _).symm
  have hm : Reduced W.kit.split.right.pull (Density.pure y hρ.1) τ :=
    fun D => (hτ.2 D).trans (pureRead _ _ _).symm
  rw [← finitePureMean Q.nonnegative y hρ.1, Q.mean _ _ _ hf hm, ENNReal.add_ne_top]

/-- The exact finite bill can be checked on the field input and the two
reduced outputs, before proving the physical implementation of the request. -/
theorem finiteBill_iff (Q : FreeCharge W) (physical : Bool) {v : x.H.E}
    {ρ : State x.H} {τ : State W.kit.equipment}
    (hv : ‖v‖ = 1)
    (hρ : VectorInput W.kit.split.left.pull (W.finish physical v) ρ)
    (hτ : VectorInput W.kit.split.right.pull (W.finish physical v) τ) :
    FiniteBill W Q physical v ↔
      Integrable id (x.D.energy.law v) ∧
        ρ.mean x.D.energy ≠ ⊤ ∧ τ.mean W.kit.A ≠ ⊤ := by
  rw [FiniteBill, (start_billing W Q hv).1, finish_billing W Q physical hρ hτ]

end QG.Scalar.Binding.ReceiptEndpointBilling
