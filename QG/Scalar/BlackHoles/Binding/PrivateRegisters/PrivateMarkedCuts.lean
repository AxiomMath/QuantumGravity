import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMarkedShell
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateTaylor

/-! Momentum and price cuts of a physical marked filling shell. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open scoped Classical

namespace QG.Scalar.Binding.PrivateMarkedCuts

open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.BodyPlacement (Supported)

variable {radius : Radius} {c : Constants}

private theorem momentum_mem {p : Body.Calibration radius} {a : Cell} {C τ : ℝ}
    {n : ℕ} {k : Shell n} {σ : Spins n} (h : PrivateMarkedShell.conclusions p c a C τ k σ) :
    Body.momentum c k ∈ PrivateTaylor.ball (C * a.scale ^ (-1 + 2 * τ)) :=
  h.1.2.2.2.2.1

/-- The physical momentum cut and the finite price guard fix a marked filling wave. -/
theorem cuts (p : Body.Calibration radius) (x : Realized c) (a : Cell) {C τ : ℝ}
    {v : x.H.E} (h : Supported x v (fun _ k σ => PrivateMarkedShell.conclusions p c a C τ k σ)) :
    RowMomentum.cut x (PrivateTaylor.ball (C * a.scale ^ (-1 + 2 * τ))) v = v ∧
      (PrivateMesh.spectrum p x a.scale).P (Set.Icc 0 (4 * a.scale)) v = v := by
  constructor
  · apply (RowTableSpectrum.sectors x).ext
    intro n
    have hball : MeasurableSet (PrivateTaylor.ball (C * a.scale ^ (-1 + 2 * τ))) :=
      measurableSet_le measurable_id.norm measurable_const
    filter_upwards [RowMomentum.cut_wave x hball n v, h n] with k hw hk
    change x.F.wave n (RowMomentum.cut x (PrivateTaylor.ball (C * a.scale ^ (-1 + 2 * τ))) v) k =
      x.F.wave n v k
    rw [hw]
    by_cases hmem : Body.momentum c k ∈ PrivateTaylor.ball (C * a.scale ^ (-1 + 2 * τ))
    · rw [ite_eq_left hmem]
    · rw [ite_eq_right hmem]
      funext σ
      exact (not_ne_iff.mp fun hn => hmem (momentum_mem (hk σ hn))).symm
  · apply (RowTableSpectrum.sectors x).ext
    intro n
    have hIcc : MeasurableSet (Set.Icc (0 : ℝ) (4 * a.scale)) := measurableSet_Icc
    filter_upwards [PrivateMesh.wave_event p x a.scale hIcc n v, h n] with k hw hk
    change x.F.wave n ((PrivateMesh.spectrum p x a.scale).P (Set.Icc 0 (4 * a.scale)) v) k =
      x.F.wave n v k
    rw [hw]
    by_cases hprice : PrivateMesh.price p c a.scale k ∈ Set.Icc 0 (4 * a.scale)
    · rw [ite_eq_left hprice]
    · rw [ite_eq_right hprice]
      funext σ
      exact (not_ne_iff.mp fun hn => hprice (hk σ hn).2.2).symm

/-- A Cartesian monomial multiplies the marked wave by its full momentum polynomial. -/
theorem monomial_wave (p : Body.Calibration radius) (x : Realized c) (a : Cell) {C τ : ℝ}
    {v : x.H.E} (h : Supported x v (fun _ k σ => PrivateMarkedShell.conclusions p c a C τ k σ))
    {d : ℕ} (β : PrivateTaylor.Moment d) (n : ℕ) :
    ∀ᵐ k : Shell n ∂volume, ∀ σ : Spins n,
      x.F.wave n (PrivateTaylor.monomial x (C * a.scale ^ (-1 + 2 * τ)) β v) k σ =
        (∏ i, ((Body.momentum c k) (β.2 i) : ℂ)) * x.F.wave n v k σ := by
  filter_upwards [PrivateTaylor.monomial_wave x (C * a.scale ^ (-1 + 2 * τ)) β n v, h n]
    with k hw hk σ
  rw [hw, Pi.smul_apply, smul_eq_mul]
  by_cases hv : x.F.wave n v k σ = 0
  · rw [hv, mul_zero, mul_zero]
  · rw [PrivateTaylor.monomialSymbol, ite_eq_left (momentum_mem (hk σ hv))]

end QG.Scalar.Binding.PrivateMarkedCuts
