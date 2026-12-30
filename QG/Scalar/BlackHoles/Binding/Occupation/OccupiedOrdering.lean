import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedPhysicalAxes
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedBandActions

/-! The single occupied ordering of the original old sections.
Take magnetic components after fixing the list. Consecutive components
of each entry precede those of every later entry, even at dependencies. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedOrdering

open OccupiedMagnetic (Magnetic)
open OccupiedMultiplicity (K W)
open MovingDigitSupply (digits)
open MovingCellInternal (Allowed)
open OrderedEntrance (prefixCount)

set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
    {n : ℕ} {C τ : ℝ} (D : OccupiedReserve x p n C τ)
    (μ : Measure Front.Fine) [IsFiniteMeasure μ] (hrev : MeasurePreserving Front.reverse μ μ)

local notation "V" => Lp x.H.E 2 (μ.prod (volume : Measure ℝ))

section One

variable (a : Cell) (hpos : 0 < μ {q | q.1.1 = a.dyad}) (hb : a.band.Nonempty)
    {N : ℕ} (entries : Fin N → Lp x.H.E 2 (μ.prod (volume : Measure ℝ)))

local instance complete (s : Bool) (l : ℕ) :
    CompleteSpace (OccupiedMultiplicity.space x μ hrev a s l) :=
  (OccupiedMultiplicity.closed x μ hrev a s l).completeSpace_coe

/-- Extract the actual multiplicity vectors by the magnetic adjoint,
keeping every magnetic weight of each source entry. -/
def extracted (s : Bool) (l : ℕ) (i : Fin (N * (2 * l + 1))) : (K x μ hrev a s l).E :=
  let z : Fin N × Magnetic l := finProdFinEquiv.symm i
  (W x μ hrev a s l z.2).toContinuousLinearMap.adjoint (entries z.1)

theorem extracted_at (s : Bool) (l : ℕ) (i : Fin N) (m : Magnetic l) :
    extracted μ hrev a entries s l (finProdFinEquiv (i,m)) =
      (W x μ hrev a s l m).toContinuousLinearMap.adjoint (entries i) := by
  simp only [extracted, Equiv.symm_apply_apply]

/-- Each input section contributes at most 2l+1 entries to either parity. -/
theorem prefix_size (s : Bool) (l k : ℕ) :
    prefixCount ⊤ (extracted μ hrev a entries s l) (k * (2*l+1)) ≤ k * (2*l+1) :=
  OccupiedPrefix.prefixCount_le _ _

/-- The complete physical ordered basis on this cell. -/
def axes : OccupiedAnalysis.Axes x.H μ a :=
  OccupiedPhysicalAxes.axes D μ hrev a hpos hb (N := fun _ l => N * (2 * l + 1))
    (extracted μ hrev a entries)

private theorem before {k : ℕ} (i : Fin N) (hi : i.val < k) (l : ℕ) (m : Magnetic l) :
    (finProdFinEquiv (i,m)).val < k * (2*l+1) := by
  change m.val + (2*l+1)*i.val < k * (2*l+1)
  have h := Nat.mul_le_mul_right (2*l+1) (show i.val + 1 ≤ k from hi)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm i.val] at h
  omega

/-- A section in any affordable prefix is read at quotient zero.
All magnetic weights of the same multiplicity share this prefix. -/
theorem mem_prefix (s : Bool) (l : ℕ) (m m' : Magnetic l) (i : Fin N) (k : ℕ)
    (hi : i.val < k)
    (hcount : prefixCount ⊤ (extracted μ hrev a entries s l) (k * (2*l+1)) ≤ digits a.scaleIndex) :
    W x μ hrev a s l m' ((W x μ hrev a s l m).toContinuousLinearMap.adjoint (entries i)) ∈
      Submodule.span ℂ ((axes D μ hrev a hpos hb entries).vector ''
        {j : Bool × Allowed (digits a.scaleIndex) | j.1 = s ∧
          j.2.val.1 < prefixCount ⊤ (extracted μ hrev a entries s l) (k * (2*l+1)) ∧
          j.2.val.2.1 = 0 ∧ j.2.val.2.2.1 = l ∧ j.2.val.2.2.2 = m'.val}) := by
  rw [← extracted_at μ hrev a entries]
  exact OccupiedSpinAxes.raw_mem_span_digit_prefix (H := x.H) (μ := μ) a
    (K := K x μ hrev a) (OccupiedPhysicalAxes.infinite D μ hrev a hpos hb)
    (W x μ hrev a) (n := fun _ t => N * (2 * t + 1)) (extracted μ hrev a entries)
    (OccupiedMultiplicity.support x μ hrev a) (OccupiedMultiplicity.orthogonal x μ hrev a)
    (OccupiedMultiplicity.total x μ hrev a) s l m' _ _ (before i hi l m) hcount

end One

variable (hpos : ∀ j, 0 < μ {q | q.1.1 = j}) {N : ℕ → ℕ → ℕ}
  (entries : ∀ j k, Fin (N j k) → Lp x.H.E 2 (μ.prod (volume : Measure ℝ)))

def positive : OccupiedMateAxes.Positive x.H μ n :=
  fun j k _ hb => axes D μ hrev ⟨j,true,false,k⟩ (hpos j) hb (entries j k)

/-- The opposite clock signs use one ordering. -/
def ordered : OccupiedAnalysis.Ordered x.H μ n :=
  OccupiedMateAxes.ordered x μ (positive D μ hrev hpos entries)

end QG.Scalar.Binding.OccupiedOrdering
