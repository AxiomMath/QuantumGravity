import QG.ScalarModel.BlackHoles.Harvest
import QG.Scalar.Integration.Operations.Admission
import QG.Spectral.Diagonal
import QG.Witness.Split

/-! The full receipt memory with the literal occupation prices. -/

noncomputable section

open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.Recognition QG.Witness QG.Spectral

namespace QG.Scalar.Binding.ReceiptApparatus

private def scalar : Hilbert where
  E := ℂ

/-- There is one coordinate for every occupation, including the vacuum
when the receipt interval has no addresses. -/
abbrev Memory (n : ℕ) : Hilbert := joint scalar (Fin n → ℕ)

def basis (n : ℕ) : HilbertBasis (Fin n → ℕ) ℂ (Memory n).E :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F} {R T a b : ℝ}

/-- The memory energy has the prescribed lower-edge price at each packet address. -/
def energy (L : Catch s R T a b) (c : Constants) : Spectrum (Memory L.count) :=
  basisSpectrum (basis L.count) (fun n => c.mass * L.charge n)

theorem energy_nonnegative (L : Catch s R T a b) (c : Constants) (hR : 0 < R) :
    (energy L c).nonnegative := by
  apply (basisDiagonal (basis L.count) (fun n => c.mass * L.charge n)).nonnegative
    (basisTotal (basis L.count))
  intro n
  apply mul_nonneg (Real.sqrt_nonneg _)
  apply div_nonneg _ hR.le
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (s.edges (L.address j).1).inside.2.le)

theorem energy_price (L : Catch s R T a b) (c : Constants) (n : Fin L.count → ℕ) :
    (energy L c).P {c.mass * L.charge n} (basis L.count n) = basis L.count n := by
  simpa only [energy, Set.mem_singleton_iff, ite_eq_left (show True from trivial)] using
    (basisDiagonal (basis L.count) (fun n => c.mass * L.charge n))
      {c.mass * L.charge n} (measurableSet_singleton _) n

theorem energy_multiplier (L : Catch s R T a b) (c : Constants) {g : ℝ → ℂ}
    (hg : IsBoundedBorel g) (v : (Memory L.count).E) (n : Fin L.count → ℕ) :
    ⟪basis L.count n, (energy L c).bounded g v⟫_ℂ =
      g (c.mass * L.charge n) * ⟪basis L.count n, v⟫_ℂ :=
  (basisDiagonal (basis L.count) (fun n => c.mass * L.charge n)).boundedCoeff hg v n

/-- The whole field and memory evolve under their two actual free waits. -/
def kit (L : Catch s R T a b) (hR : 0 < R) {K : Hilbert}
    (J : Split x.H (Memory L.count) K) : Apparatus x :=
  QG.Scalar.Integration.apparatus J (energy L c) (energy_nonnegative L c hR)

theorem kit_price (L : Catch s R T a b) (hR : 0 < R) {K : Hilbert}
    (J : Split x.H (Memory L.count) K) (n : Fin L.count → ℕ) :
    (kit L hR J).A.P {c.mass * L.charge n} (basis L.count n) = basis L.count n :=
  energy_price L c n

end QG.Scalar.Binding.ReceiptApparatus
