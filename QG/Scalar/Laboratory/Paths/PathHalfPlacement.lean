import QG.Scalar.Fields.Newton.Cubic.NewtonPlacement
import QG.Scalar.Laboratory.Paths.PathCutEnergy
import QG.Scalar.Laboratory.Paths.PathHalfLow
import QG.Scalar.Laboratory.Paths.PathHalfPrice

/-! Only the action of the five late factors on one low interval
is required to remove the shift in the true forward price. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Spectral

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- Cancel the calibrated particle on the exact product. On low energy
the remaining two factors pay the unshifted graph. The shifted forward
graph at one half suffices above the cut. -/
theorem pathUpperCore_of_low_prefix_forward (h : Assigned x f) (cut : PathForward x (1/2))
    (regular : PathHalfEnergy x.F.energy f.regular)
    (radial : PathHalfEnergy x.F.energy f.radial)
    {d : ℝ} (hd : 0 < d)
    (low : ∀ v, boundedEnergy x d v → Fields.newtonPlacement f v = v) :
    PathUpperCore x := by
  have shift : QG.Scalar.Integration.PowerOrderOn x.F.energy (x.J.trans x.energyMap) Set.univ (1/2) (1/2) := by
    obtain ⟨C, hC, bound⟩ := cut
    exact ⟨C, hC, fun v _ y hy =>
      (transportBound (Fields.sharpReturn_energy_transport x) _ _ _).mp (bound v y hy)⟩
  apply pathUpperCore_of_halfEnergy
  apply pathHalfEnergy_of_low (freeOrbit x.F c.quantum).positive hd shift
  obtain ⟨K, hK, bound⟩ := regular.trans radial
  refine ⟨K, hK, ?_⟩
  intro v y hv hy
  have eq : (x.J.trans x.energyMap) v = (f.regular.trans f.radial) v := by
    rw [h.1, h.2.1]
    change f.radial (f.particle.symm (f.particle (f.regular (Fields.newtonPlacement f v)))) = _
    rw [f.particle.symm_apply_apply, low v hv]
    rfl
  rw [eq]
  exact bound hy

/-- Specialize the low-prefix estimate to the registered cut orders. -/
theorem pathUpperCore_of_low_prefix (h : Assigned x f) (orders : QG.Scalar.Integration.RegisteredCutOrders x)
    (regular : PathHalfEnergy x.F.energy f.regular)
    (radial : PathHalfEnergy x.F.energy f.radial)
    {d : ℝ} (hd : 0 < d)
    (low : ∀ v, boundedEnergy x d v → Fields.newtonPlacement f v = v) :
    PathUpperCore x :=
  pathUpperCore_of_low_prefix_forward h (orders.forward (1/2) (by norm_num)) regular radial hd low

/-- The square margin used for the Newton trials already gives the low
interval needed for the reset, independently of the number of quanta. -/
theorem pathUpperCore_of_low_square_forward (h : Assigned x f) (cut : PathForward x (1/2))
    (regular : PathHalfEnergy x.F.energy f.regular)
    (radial : PathHalfEnergy x.F.energy f.radial)
    {S : Sectors x.H} (hF : x.F = S.fock c.hbar) {J₀ : ℝ} (hJ : 0 < J₀)
    (low : Fields.NewtonLowSquare f S J₀) : PathUpperCore x := by
  have hLen : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  let j := (J₀/2)/c.length^2
  have hj : 0 < j := div_pos (half_pos hJ) (pow_pos hLen _)
  let d := c.hbar * Real.sqrt j / 2
  have hm := mul_pos c.quantum (Real.sqrt_pos.mpr hj)
  have gap : (d / c.hbar)^2 < j := by
    have lt : d / c.hbar < Real.sqrt j := (div_lt_iff₀ c.quantum).mpr
      ((half_lt_self hm).trans_eq (mul_comm _ _))
    exact (pow_lt_pow_left₀ lt (div_nonneg (half_pos hm).le c.quantum.le)
      (by decide : (2 : ℕ) ≠ 0)).trans_eq (Real.sq_sqrt hj.le)
  exact pathUpperCore_of_low_prefix_forward h cut regular radial (half_pos hm) fun _ hv =>
    (Fields.response_weak_placement_low_identity hF (Fields.newtonPlacement f) gap low hv).1

/-- Specialize the low-square estimate to the registered cut orders. -/
theorem pathUpperCore_of_low_square (h : Assigned x f) (orders : QG.Scalar.Integration.RegisteredCutOrders x)
    (regular : PathHalfEnergy x.F.energy f.regular)
    (radial : PathHalfEnergy x.F.energy f.radial)
    {S : Sectors x.H} (hF : x.F = S.fock c.hbar) {J₀ : ℝ} (hJ : 0 < J₀)
    (low : Fields.NewtonLowSquare f S J₀) : PathUpperCore x :=
  pathUpperCore_of_low_square_forward h (orders.forward (1/2) (by norm_num)) regular radial hF hJ low

end QG.Scalar.Laboratory
