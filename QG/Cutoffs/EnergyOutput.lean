import QG.Cutoffs.Columns
import QG.Spectral.Weights

/-! Powers of the actual energy of a mixed derivative. Integer
orders are longer words. A bounded negative power recovers any
real order on the same maximal spectral graph. -/

noncomputable section
namespace QG.Cutoffs
open ScalarModel Spectral

variable {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar} {X : Values H}
    {x : H.E} {n : ℕ}

def energyTerms (L : Terms n) : ℕ → Terms n
  | 0 => L
  | k+1 => prepend .energy (energyTerms L k) ++ energyTerms L k

theorem Runs.integerEnergy (h : Runs D X x) (L : Terms n) (k : ℕ) (z : Sample n) :
    Graph (D.energy.power k) (combine X L z) (combine X (energyTerms L k) z) := by
  induction k with
  | zero => rw [Nat.cast_zero,powerZero]; rfl
  | succ k ih =>
    rw [Nat.cast_succ,← powerProduct D.positive ih,energyTerms,combineAppend,powerOne]
    exact h.combineGraph .energy _ z

def energyOutput (D : Dynamics H hbar) (X : Values H) (L : Terms n) (p : ℝ) (z : Sample n) :=
  inversePower D.energy (⌈p⌉₊ - p) (combine X (energyTerms L ⌈p⌉₊) z)

theorem Runs.energyOutputGraph (h : Runs D X x) (L : Terms n) (p : ℝ) (z : Sample n) :
    Graph (D.energy.power p) (combine X L z) (energyOutput D X L p z) := by
  have hp := sub_nonneg.mpr (Nat.le_ceil p)
  have hq := h.integerEnergy L ⌈p⌉₊ z
  have hg := (inversePowerGraph D.positive hp (energyOutput D X L p z)
    (combine X (energyTerms L ⌈p⌉₊) z)).mpr rfl
  have hr := (powerProduct D.positive hq _ _).mp
    ((powerInverseGraph D.positive _ _ _).mp hg)
  rwa [← sub_eq_add_neg,sub_sub_cancel] at hr

theorem Runs.energyOutputContinuous (h : Runs D X x) (L : Terms n) (p : ℝ)
    {K : Set (Sample n)} (hK : IsCompact K) :
    ContinuousOn (energyOutput D X L p) K :=
  (inversePower D.energy _).continuous.comp_continuousOn (h.combineContinuous _ hK)

theorem Runs.energyDerivative (h : Runs D X x) (hw : HalfStep D) (p : ℝ)
    (i : Fin n) (L : Terms n) (z : Sample n) (s : ℝ) :
    HasDerivAt (fun t => energyOutput D X L p (along z i t))
      (energyOutput D X (expand hbar i L) p (along z i s)) s :=
  closedDerivative (powerClosed D.energy p) (atIncrement (h.expandDerivative hw i L) z)
    (fun t => h.energyOutputGraph L p (along z i t))
    (fun t => h.energyOutputGraph (expand hbar i L) p (along z i t))
    ((inversePower D.energy _).continuous.comp (h.alongTerms _ z i)) s

end QG.Cutoffs
