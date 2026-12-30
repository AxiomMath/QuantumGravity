import QG.Cutoffs.SmoothProducts
import QG.Cutoffs.BoxFinite

/-! Reduce arbitrary positive exponents to the reciprocal indices
used in the finite estimates. All inputs share the same occupation
spectrum at the given site. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction Oscillator

variable {H : Hilbert} {hbar : ℝ} {hh : 0 < hbar} {f : ℕ}
    {U : H.E ≃ₗᵢ[ℂ] Osc f}

abbrev Decay := {β : ℝ // 0 < β}

def reciprocal (i : ℕ) : Decay := ⟨((i : ℝ) + 1)⁻¹,by positivity⟩

theorem reciprocalSmall (β : Decay) : ∃ N, ∀ i ≥ N, (reciprocal i).val ≤ β.val := by
  have h : Tendsto (fun i => (reciprocal i).val) atTop (𝓝 0) := by
    simpa [reciprocal] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact eventually_atTop.mp (h.eventually_le_const β.property)

/-- Composition on the right with the residual contraction. -/
def RightFactor (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc f) (A : Decay → Op H) : Prop :=
  ∀ β γ : Decay, β.val ≤ γ.val → A γ = A β * rootInput hh U (γ.val - β.val)

theorem evalUnique {x y z : H.E} {w : List (PartialOp H)}
    (hy : Targets.Evaluates w x y) (hz : Targets.Evaluates w x z) : y = z := by
  induction w generalizing y z with
  | nil => exact Eq.trans (Eq.symm hy) hz
  | cons A w ih =>
    obtain ⟨v,hv,rfl⟩ := hy
    obtain ⟨u,hu,rfl⟩ := hz
    exact congrArg A (Subtype.ext (ih hv hu))

theorem RightFactor.ofGraphs {A : Decay → Op H} {T : PartialOp H} {w : List (PartialOp H)}
    (h : ∀ β : Decay, ∀ x, ∃ y, Targets.Evaluates w (rootInput hh U β.val x) y ∧
      Graph T y (A β x)) : RightFactor hh U A := by
  intro β γ hle
  ext x
  obtain ⟨v,hv,gv⟩ := h γ x
  obtain ⟨u,hu,gu⟩ := h β (rootInput hh U (γ.val - β.val) x)
  have he := rootInputAdd hh U β.property.le (sub_nonneg.mpr hle)
  rw [add_sub_cancel] at he
  rw [he] at hv
  rw [evalUnique hv hu] at gv
  exact Spectral.graphUnique gv gu

theorem RightFactor.dist_le {A B : Decay → Op H} (ha : RightFactor hh U A)
    (hb : RightFactor hh U B) {β γ : Decay} (h : β.val ≤ γ.val) :
    dist (A γ) (B γ) ≤ dist (A β) (B β) := by
  rw [ha β γ h,hb β γ h]
  exact rightContraction _ _ _ (rootInputNorm hh U (sub_nonneg.mpr h))

variable {c : Constants} {p : Plan c} {n k : ℕ}

namespace Visits
variable (V : Visits p)

def damped (a : Site) (m : ℕ × Wall) (β : Decay) (k : ℕ) : Products (p.H a) :=
  if he : Even m.1 then
    smoothProducts (V.model a m.1 he m.2) (Nat.add_pos_left a.hg _) β.property k
  else fun _ _ _ => 0

theorem dampedRuns (a : Site) {d : ℕ} (he : Even d) (t : Wall) (β : Decay) (v : (p.H a).E) :
    Runs (V.walled a (d,t)).dyn (atInput (V.damped a (d,t) β 0) v)
      (rootInput c.quantum (p.coordinates a) β.val v) := by
  rw [damped,dite_eq_left he]
  exact smoothRuns _ _ _ v

theorem dampedGraph (a : Site) {d : ℕ} (he : Even d) (t : Wall) (β : Decay) (k : ℕ)
    (n : ℕ) (w : Mixed n) (z : Sample n) (v : (p.H a).E) :
    Graph (numberOp c.quantum (p.coordinates a) k) (V.damped a (d,t) β 0 n w z v)
      (V.damped a (d,t) β k n w z v) := by
  rw [damped,dite_eq_left he,damped,dite_eq_left he]
  exact smoothGraph _ _ _ k w z v

theorem rightFactor (a : Site) {d : ℕ} (he : Even d) (t : Wall) (k : ℕ)
    (w : Mixed n) (z : Sample n) :
    RightFactor c.quantum (p.coordinates a) (fun β => V.damped a (d,t) β k n w z) :=
  RightFactor.ofGraphs fun β v => ⟨_, (V.dampedRuns a he t β v).evaluates w z,
    V.dampedGraph a he t β k n w z v⟩

end Visits
end QG.Cutoffs
