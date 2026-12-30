import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationColourMotion
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationColourPowers
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationMultiplier
import QG.Scalar.Scattering.Delay.DelayPulsePowers
import QG.Scalar.Scattering.RadialRegistration

/-! The ordered product of the two calibration colours on the original Fock space. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Canonical Recognition Boson

variable {c : Constants} {x : Realized c} {K : ℕ → Op x.H}

/-- Apply colour zero first, then colour one, at time `c.hbar⁻¹` for each group. -/
def product (A : Colour K 0) (B : Colour K 1) : Unitary x.H x.H :=
  (A.run c.hbar⁻¹).trans (B.run c.hbar⁻¹)

theorem product_graphs (h : ∀ d, Row x d (K d)) (A : Colour K 0) (B : Colour K 1) :
    GraphControl x.F.energy (product A B) ∧ GraphControl x.F.energy (product A B).symm ∧
      DS.jointPowers x.F (product A B) ∧ DS.jointPowers x.F (product A B).symm :=
  graphs_trans (Colour.graphs h A c.hbar⁻¹) (Colour.graphs h B c.hbar⁻¹)

theorem product_decay (A : Colour K 0) (B : Colour K 1) :
    CellFrame.decaysOnFree x (unitaryOp (product A B) - 1) := by
  let U := unitaryOp (A.run c.hbar⁻¹)
  let V := unitaryOp (B.run c.hbar⁻¹)
  have hProduct : unitaryOp (product A B) = V * U := rfl
  have hDefect : unitaryOp (product A B) - 1 = V * (U - 1) + (V - 1) := by
    rw [hProduct, mul_sub, mul_one, sub_add_sub_cancel]
  rw [hDefect]
  intro out v
  have hFirst := (V.continuous.tendsto 0).comp (A.decay c.hbar⁻¹ out v)
  simpa only [Function.comp_apply, map_zero, add_zero, add_apply, mul_apply_eq_comp]
    using hFirst.add (B.decay c.hbar⁻¹ out v)

theorem product_fixed (h : ∀ d, Row x d (K d)) (A : Colour K 0) (B : Colour K 1)
    {v : x.H.E} (hv : ∀ d, K d v = 0) : product A B v = v := by
  rw [product, LinearIsometryEquiv.trans_apply, Colour.fixed h A _ hv, Colour.fixed h B _ hv]

theorem product_equivariant (h : ∀ d, Row x d (K d)) (hz : ∀ d, K d x.F.o = 0)
    (A : Colour K 0) (B : Colour K 1) : x.θ.boundary.symmetry.equivariant (product A B) := by
  have hMotion (S : RadialMotion) : Function.Commute (product A B) (S.act x) := by
    intro v
    simp only [product, LinearIsometryEquiv.trans_apply]
    rw [Colour.motion h A S _ v, Colour.motion h B S _]
  exact ⟨product_fixed h A B hz, hMotion .sign, hMotion .mate,
    fun y => hMotion (.spatial y), fun R hR => hMotion (.rotate R hR)⟩

theorem protected_vacuum (x : Realized c) (W : RadialDelay.Windows) (start : ℝ) :
    Protected x W start x.F.o := by
  refine Or.inr (Or.inl ?_)
  have hZero := projectGround _ _ (Boson.vacuum_energy x.F)
  have hCut : x.F.energy.P (Iic 1) * x.F.energy.P {0} = x.F.energy.P {0} := by
    have hSubset : ({0} : Set ℝ) ⊆ Iic 1 := singleton_subset_iff.mpr (mem_Iic.mpr zero_le_one)
    rw [← x.F.energy.inter _ _ measurableSet_Iic (measurableSet_singleton _),
      inter_eq_self_of_subset_right hSubset]
  exact (congrArg (x.F.energy.P (Iic 1)) hZero.symm).trans
    ((DFunLike.congr_fun hCut x.F.o).trans hZero)

def factor {K : ℕ → Op (RadialRegistration.base c).H}
    (h : ∀ d, Row (RadialRegistration.base c) d (K d))
    (hz : ∀ d, K d (RadialRegistration.base c).F.o = 0)
    (A : Colour K 0) (B : Colour K 1) : Witness.FactorMap (elementaryBoundary c) where
  map := product A B
  symmetry := product_equivariant h hz A B
  forward := (product_graphs h A B).1
  backward := (product_graphs h A B).2.1

end QG.Scalar.Scattering.ParticleCalibration
