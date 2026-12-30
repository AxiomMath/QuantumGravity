import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerFree
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSuffix

/-! Moment prices for an exit column with power-small errors from the
free vacuum in each fixed comoving energy graph. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Scattering Fields QG.Spectral
open private graphBound_mono_carry from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry
open private lower_raw_normalized from QG.Scalar.Dynamics.Radiation.Counting.LargeRawMoments

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}
    {e : Canonical.Background x} {d : History} {L b : ℕ → ℝ}
    {y : ℕ → Amp} {r : Amp}

set_option maxHeartbeats 1200000 in
/-- The stage bound and vacuum graph errors give fitted moment prices for the
actual phased exit, with the free tangent on the upper strength range. -/
theorem powerMomentPrices_of_vacuum (R₀ : RadialProduct.Data pack collision f)
    (w : Field x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hOrders : ∀ n : ℕ, QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ n n ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ n n)
    (hEnd : FittedEndpoint e d L b y y (fun _ z => (normAmp z)^2))
    (hsmall : SmallSignal L b) (hr : Canonical.ReturnWave e d r)
    (hs : Tendsto (countScale L b) atTop atTop)
    (hStage : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      xNorm 1 (y n)^2 * (1+(R₀.d.windows.stage (L n^5) : ℝ)) ≤ ε)
    (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ = 1)
    (hVacuum : ∀ k : ℕ, ∃ δ > (0 : ℝ), ∀ᶠ n in atTop,
      (S.fock c.hbar).energy.graphBound k
        ((fittedFrame f S (L n) (b n) (y n)).symm (α n • exitRun w d (L n) (b n) x.o) -
          S.vac) (L n ^ (-δ))) :
    FittedMomentPrices w f S d L b y y (fun _ z => (normAmp z)^2) := by
  let E := (S.fock c.hbar).energy
  let Jf (n : ℕ) := fittedFrame f S (L n) (b n) (y n)
  let C (n : ℕ) : Four := L n • ((normAmp (y n))^2, flux (y n))
  let v (n : ℕ) := α n • exitRun w d (L n) (b n) x.o
  let V (_ : ℕ) : Unitary x.H x.H := LinearIsometryEquiv.refl ℂ x.H.E
  let Y (n : ℕ) (i : Index) := clockVertical S (freeChargeLabel c (b n) (y n) i)
  have hL := hsmall.1.eventually_ge_atTop 1
  have hInitial (k : ℕ) : ∀ᶠ n in atTop, E.graphBound k ((Jf n).symm (v n) - S.vac) 1 := by
    obtain ⟨δ,hδ,hError⟩ := hVacuum k
    filter_upwards [hError,hL] with n hError hn
    exact graphBound_mono_carry E hError (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith))
  have hTime := softSuffix_clockReachedTime_of_stage R₀ S hF hControl hLower hUpper
    hd₀ hRadial hRadialInv hOrders hEnd hsmall hr hs v le_rfl hStage
    (Eventually.of_forall fun _ => ⟨rfl,rfl⟩) hInitial
  have hPrice : FittedClockPrices S Jf V Y b C v atTop := by
    intro k
    obtain ⟨K,hK,hStep⟩ := fittedClock_insertions f S hF (l := atTop) le_rfl hsmall hEnd hr k
    obtain ⟨δ,hδ,hError⟩ := hVacuum k
    let ε (n : ℕ) := (countScale L b n)⁻¹ + L n ^ (-(1/16:ℝ)) + L n ^ (-δ)
    have hε : Tendsto ε atTop (𝓝 0) := by
      have hRate := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/16)).comp hsmall.1
      have hδRate := (tendsto_rpow_neg_atTop hδ).comp hsmall.1
      simpa only [ε,zero_add,Function.comp_def] using
        ((tendsto_inv_atTop_zero.comp hs).add hRate).add hδRate
    have hVac : E.graphBound k S.vac (K+3) := by
      have hPow := vacuum_power x k
      have hNorm := vacuum_norm x
      rw [show x.o = x.F.o from x.Q.vacuum,hF] at hPow hNorm
      exact ⟨S.vac,hPow,hNorm.trans_le (by linarith)⟩
    refine ⟨E,(S.energyScale c.quantum).nonnegative,fun _ => K,ε,?_,?_⟩
    · simpa only [zero_mul] using hε.mul_const ((K+3)^(k+1))
    filter_upwards [hTime k,hStep,hL,hs.eventually_ge_atTop 1,hError,
      hε.eventually_le_const zero_lt_one] with n hTime hStep hL hCount hError hε₁
    have hRaw : (L n * b n ^ 2)⁻¹ + (b n ^ 2)⁻¹ * L n ^ (-(2:ℝ)) ≤ ε n := by
      calc
        _ ≤ (countScale L b n)⁻¹ + L n ^ (-(1/16:ℝ)) :=
          add_le_add le_rfl (lower_raw_normalized hL hCount)
        _ ≤ _ := le_add_of_nonneg_right (Real.rpow_nonneg (zero_le_one.trans hL) _)
    have hErrorPrice : L n ^ (-δ) ≤ ε n := le_add_of_nonneg_left
      (add_nonneg (inv_nonneg.mpr (zero_le_one.trans hCount))
        (Real.rpow_nonneg (zero_le_one.trans hL) _))
    refine ⟨hK,⟨(Real.rpow_nonneg (zero_le_one.trans hL) _).trans hErrorPrice,hε₁⟩,
      hVac,graphBound_mono_carry E hError hErrorPrice,?_⟩
    have h := hStep (v n) _ K (ε n) (by positivity) le_rfl hRaw hTime
    rw [tangentChargeLabel_free] at h
    exact h
  have hRestrict {l : Filter ℕ} (hl : l ≤ atTop) : FittedClockPrices S Jf V Y b C v l := by
    intro k
    obtain ⟨E,hE,K,ε,hLim,hBound⟩ := hPrice k
    exact ⟨E,hE,K,ε,hLim.mono_left hl,hBound.filter_mono hl⟩
  refine ⟨v,α,V,hα,Eventually.of_forall (fun n => ?_),?_,hRestrict inf_le_left,
    fittedTangentAt_refl S _,?_⟩
  · dsimp only [v]
    rw [norm_smul,hα,(exitRun w d (L n) (b n)).norm_map,vacuum_norm,one_mul]
  · intro p hp
    exact ⟨1,zero_lt_one,Eventually.of_forall (fun n => by
      dsimp only [v]
      rw [sub_self,norm_zero,abs_zero,one_mul]
      exact abs_nonneg _)⟩
  · simpa only [tangentChargeLabel_free] using
      (hRestrict (l := atTop ⊓ 𝓟 {n | |b n| ≤ (L n)^(-(1/8:ℝ))}ᶜ) inf_le_left)

end QG.Scalar.Dynamics.Radiation
