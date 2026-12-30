import QG.Scalar.Scattering.DatedPackets.DatedHardPair
import QG.Scalar.Scattering.Trees.Expansion.DatedBareEnd

/-! Reduction of the physical correction through total degree three to
the four unshifted pairs of total weight three. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Fields Recognition RadialRegistration

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start : ℝ}
    {S : Sectors x.H} {a : ℕ → ℝ} {n k : ℕ} {K H : ℝ}

def datedThird {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u v : ℕ → E) : ℂ :=
  ⟪v 0,u 3⟫_ℂ + ⟪v 1,u 2⟫_ℂ + ⟪v 2,u 1⟫_ℂ + ⟪v 3,u 0⟫_ℂ

set_option maxHeartbeats 650000 in
theorem RadialRegistration.Calibrated.lower_third (h : Calibrated p A f W start)
    (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (gain : LowerGainOrdinaryRows p A) (hF : x.F = S.fock c.hbar)
    (ha : Tendsto a atTop (𝓝[>] 0)) (t s : ℕ → ℝ) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (U V : ℕ → ℕ → x.H.E)
    (hu : ∀ᶠ l in atTop, ∀ i ≤ 3, DatedHardLayer x S 2 i (a l) K (U l i))
    (hv : ∀ᶠ l in atTop, ∀ j ≤ 3, DatedHardLayer x S 3 j (a l) H (V l j))
    (h₃ : Tendsto (fun l => ⟪datedLower R.low (s l) (V l 0),
      datedLower R.low (t l) (orderedCount S 3 (U l 1))⟫_ℂ / (a l : ℂ)^3) atTop (𝓝 0))
    (h₂ : Tendsto (fun l => ⟪datedLower R.low (s l) (orderedCount S 2 (V l 1)),
      datedLower R.low (t l) (U l 0)⟫_ℂ / (a l : ℂ)^3) atTop (𝓝 0)) :
    let X := fun l i => datedLower R.low (t l) (U l i)
    let Y := fun l j => datedLower R.low (s l) (V l j)
    Tendsto (fun l => (DatedExpansion.correction 3 (X l) (Y l) - datedThird (U l) (V l)) /
      (a l : ℂ)^3) atTop (𝓝 0) := by
  intro X Y
  have h₁ := h.lower_first R hp gain hF ha t s hK hH U V hu hv h₃ h₂
  have hdiff (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 3) (hij : 2 ≤ i+j) :
      Tendsto (fun l => (⟪Y l j,X l i⟫_ℂ - ⟪V l j,U l i⟫_ℂ) / (a l : ℂ)^3) atTop (𝓝 0) :=
    h.lower_difference R hp gain hF ha t s hK hH hij
      (u := fun l => U l i) (v := fun l => V l j)
      (hu.mono fun _ h => h i hi) (hv.mono fun _ h => h j hj)
  have htwo (i j : ℕ) (hij : i+j = 2) :
      Tendsto (fun l => ⟪Y l j,X l i⟫_ℂ / (a l : ℂ)^3) atTop (𝓝 0) := by
    refine (hdiff i j (by omega) (by omega) hij.ge).congr' ?_
    filter_upwards [hu,hv] with l hul hvl
    rw [(hul i (by omega)).degree.opposite (hvl j (by omega)).degree hij,sub_zero]
  have hthree (i j : ℕ) (hij : i+j = 3) := hdiff i j (by omega) (by omega) (by omega)
  have hsum₂ := ((htwo 2 0 rfl).add (htwo 1 1 rfl)).add (htwo 0 2 rfl)
  have hsum₃ := (((hthree 3 0 rfl).add (hthree 2 1 rfl)).add
    (hthree 1 2 rfl)).add (hthree 0 3 rfl)
  have hsum := (h₁.add hsum₂).add hsum₃
  simp only [add_zero] at hsum
  refine hsum.congr fun l => ?_
  simp only [← add_div,DatedExpansion.correction_three,datedThird,X,Y]
  congr 1
  abel

end QG.Scalar.Scattering
