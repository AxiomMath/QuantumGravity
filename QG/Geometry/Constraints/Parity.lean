import QG.Geometry.Constraints.Gauge

/-! Momentum reversal and scalar parity on the actual constraint surface.
Uniqueness is used only where the small-branch bounds hold. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry
open ScalarModel

inductive Parity where
  | reversal
  | scalar

namespace Parity

def act (e : Parity) : Label →ₗ[ℝ] Label where
  toFun z := match e with
    | reversal => (z.1, -z.2)
    | scalar => ((z.1.1, -z.1.2), (z.2.1, -z.2.2))
  map_add' z w := by cases e <;> simp [add_comm]
  map_smul' t z := by cases e <;> simp

def potentials : Parity → Potentials → Potentials
  | reversal, p => ⟨p.u, -p.Y⟩
  | scalar, p => p

variable {c : Constants} {z : Label} {p : Potentials}

theorem act_involutive (e : Parity) : Function.Involutive e.act := by
  intro z
  cases e <;> simp [act]

theorem small (e : Parity) {ε : ℝ} (z : Label) : smallData ε (e.act z) ↔ smallData ε z := by
  have hn (f : Test) : ⇑(-f) = -⇑f := rfl
  cases e <;> simp [smallData, sliceNorm, act, hn]

theorem potential_norm (e : Parity) (p : Potentials) :
    potentialNorm (e.potentials p) = potentialNorm p := by
  cases e <;> simp [potentialNorm, potentials]

theorem regular (e : Parity) (hp : RegularPotential p) : RegularPotential (e.potentials p) := by
  cases e with
  | scalar => exact hp
  | reversal =>
    obtain ⟨hu, hY, hdu, hdY, hi⟩ := hp
    exact ⟨hu, fun i m => (hY i m).neg, hdu, fun i => by simpa only [neg_zero] using! (hdY i).neg, hi⟩

theorem metric_act (e : Parity) (c : Constants) (z : Label) (p : Potentials) :
    metric c (e.act z) (e.potentials p) = metric c z p := by
  cases e <;> rfl

theorem piTensor_reversal (c : Constants) (z : Label) (p : Potentials) :
    piTensor c (reversal.act z) (reversal.potentials p) = -piTensor c z p := by
  funext x
  apply Matrix.ext
  intro i j
  simp [piTensor, act, potentials, Finset.sum_neg_distrib]
  ring

theorem piTensor_scalar (c : Constants) (z : Label) (p : Potentials) :
    piTensor c (scalar.act z) (scalar.potentials p) = piTensor c z p := rfl

theorem dot3_neg_left (A B : Mat3) : dot3 (-A) B = -dot3 A B := by
  simp [dot3, Finset.sum_neg_distrib]

theorem dot3_neg_right (A B : Mat3) : dot3 A (-B) = -dot3 A B := by
  simp [dot3, Finset.sum_neg_distrib]

private theorem div_neg (P h : Metric3) (x : Space3) (j : Axis) :
    (∑ k, (partialD (fun y => (-P y) j k) k x +
      ∑ l, gamma3 h x j k l * (-P x) k l)) =
    -(∑ k, (partialD (fun y => P y j k) k x +
      ∑ l, gamma3 h x j k l * P x k l)) := by
  have he (k : Axis) : (fun y => (-P y) j k) = -(fun y => P y j k) := rfl
  simp_rw [he, partialD_neg]
  simp only [Pi.neg_apply, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib, ← neg_add]

theorem constraints (e : Parity) (hc : Constraints c z p) :
    Constraints c (e.act z) (e.potentials p) := by
  intro x
  obtain ⟨hm, hE, hB⟩ := hc x
  cases e with
  | scalar =>
    have hφ : ⇑(scalar.act z).1.2 = -⇑z.1.2 := rfl
    have hπ : (scalar.act z).2.2 x = -z.2.2 x := rfl
    simp only [metric_act, piTensor_scalar, hφ, hπ, partialD_neg, Pi.neg_apply,
      neg_sq, mul_neg, neg_mul, neg_neg]
    exact ⟨hm, hE, by simpa only [neg_mul] using hB⟩
  | reversal =>
    have hπ : (reversal.act z).2.2 x = -z.2.2 x := rfl
    simp only [metric_act, piTensor_reversal, Pi.neg_apply, Matrix.mul_neg, Matrix.neg_mul,
      dot3_neg_left, dot3_neg_right, neg_neg, neg_sq, hπ]
    refine ⟨hm, hE, fun i => ?_⟩
    simp only [div_neg, mul_neg, Finset.sum_neg_distrib, neg_mul, neg_neg]
    have hb := hB i
    simp only [neg_mul] at hb
    simpa only [neg_add, neg_neg] using! neg_eq_zero.mpr hb

theorem solve (e : Parity) (C : Chart c) (hz : smallData C.radius z) :
    C.solve (e.act z) = e.potentials (C.solve z) := by
  obtain ⟨hr, hn, hc, _⟩ := C.branch z hz
  apply Eq.symm
  exact (C.branch _ ((e.small z).mpr hz)).2.2.2 _ (e.regular hr)
    (by rwa [potential_norm]) (e.constraints hc)

theorem energy (e : Parity) (C : Chart c) (hz : smallData C.radius z) :
    C.energy (e.act z) = C.energy z := by
  rw [Chart.energy, solve e C hz]
  cases e <;> rfl

theorem momentum_reversal (z : Label) : momentum3 (reversal.act z) = -momentum3 z := by
  have hπ (x : Space3) : (reversal.act z).2.2 x = -z.2.2 x := rfl
  have hp (i j : Axis) (x : Space3) :
      (reversal.act z).2.1.val i j x = -z.2.1.val i j x := rfl
  simp only [momentum3, hπ, hp, neg_mul, Finset.sum_neg_distrib, ← neg_add, integral_neg,
    ← WithLp.toLp_neg, Pi.neg_def]
  rfl

theorem momentum_scalar (z : Label) : momentum3 (scalar.act z) = momentum3 z := by
  have hφ : ⇑(scalar.act z).1.2 = -⇑z.1.2 := rfl
  simp only [momentum3, hφ, partialD_neg, Pi.neg_apply]
  simp [act]

end Parity
end QG.Geometry
