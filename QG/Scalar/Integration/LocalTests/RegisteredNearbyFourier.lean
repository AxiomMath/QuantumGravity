import QG.Scalar.Scattering.Delay.DelaySectorFourier

/-! Inverse Fourier factorization in the labelled position chart. -/

noncomputable section

open Filter MeasureTheory FourierTransform
open scoped FourierTransform

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Scattering Canonical.RadialDelay
open private toShell toShell_preserving positionCoord momentumCoord from QG.Canonical.RadialDelay
open private momentumCoord_ae from QG.Scalar.Scattering.Delay.DelayFockTransfer
open private delaySectorMomentum_integrable from QG.Scalar.Scattering.Delay.DelaySectorFourier

set_option autoImplicit false

/-- An integrable separated Fourier representative in the labelled chart
has the product of the individual inverse transforms as its representative. -/
theorem nearbyFourier_product {n : ℕ} (u : Lp ℂ 2 (volume : Measure (Position n)))
    (a : ℂ) (f : Fin n → Space3 → ℂ) (h : ∀ i, Integrable (f i))
    (hu : (𝓕 u : Lp ℂ 2 (volume : Measure (Position n))) =ᵐ[volume]
      fun z => a * ∏ i, f i (toShell z i)) :
    ⇑u =ᵐ[volume] fun z => a * ∏ i, (𝓕⁻ (f i)) (toShell z i) := by
  let F (z : Position n) := ∏ i, f i (toShell z i)
  have hInt : Integrable (fun z => a * F z) := (delaySectorMomentum_integrable h).const_mul a
  have hMem : MemLp (fun z => a * F z) 2 volume :=
    (memLp_congr_ae hu).mp (Lp.memLp (𝓕 u))
  have hLp : hMem.toLp (fun z => a * F z) = 𝓕 u :=
    Lp.ext (hMem.coeFn_toLp.trans hu.symm)
  have hInv := fourierInv_Lp_ae hInt hMem
  rw [hLp, fourierInv_fourier_eq] at hInv
  refine hInv.trans (Eventually.of_forall fun z => ?_)
  calc
    𝓕⁻ (fun y => a * F y) z = a * 𝓕⁻ F z := by
      simp_rw [Real.fourierInv_eq', smul_eq_mul, ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => mul_left_comm _ _ _
    _ = _ := congrArg (a * ·) (delaySectorFourier_product f z)

/-- The coherent position coefficient has the exact canonical factorial
normalization and one inverse Fourier factor per labelled leg. -/
theorem nearbyCoord_coherent {c : Constants} (x : Realized c) {n : ℕ}
    (s : Spins n) {f : Amp} (hf : Amplitude f)
    (hI : ∀ a, Integrable (fun k => f k a)) :
    ⇑(positionCoord x s (x.F.expVec f)) =ᵐ[volume]
      fun z => (Real.sqrt n.factorial : ℂ)⁻¹ *
        ∏ i : Fin n, (𝓕⁻ (fun k => f k (s i))) (toShell z i) := by
  refine nearbyFourier_product _ _ (fun i k => f k (s i)) (fun i => hI (s i)) ?_
  let v := x.F.expVec f
  let w := momentumCoord x s v
  change (𝓕 (𝓕⁻ (Lp.compMeasurePreserving toShell (toShell_preserving n) w)) :
    Lp ℂ 2 (volume : Measure (Position n))) =ᵐ[volume] _
  rw [fourier_fourierInv_eq]
  have hWave : ⇑w =ᵐ[volume] fun k => (Real.sqrt n.factorial : ℂ)⁻¹ *
      ∏ i : Fin n, f (k i) (s i) := by
    filter_upwards [momentumCoord_ae x s v, x.F.exponential f hf n] with k hk he
    rw [hk, he, exponentialSector, div_eq_mul_inv, mul_comm]
  exact (Lp.coeFn_compMeasurePreserving w (toShell_preserving n)).trans
    ((toShell_preserving n).quasiMeasurePreserving.ae hWave)

end QG.Scalar.Integration.RegisteredNearby
