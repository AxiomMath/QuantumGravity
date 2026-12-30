import QG.Scalar.Scattering.Transport.FieldSectorPhase
import QG.Scalar.Scattering.LowerClock.LowerClockRestInput

/-! Pulling shell phase multiplication through the lower-clock rest coordinates. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.LogMass

open private SpectatorRest spectatorRestVolume spectatorRestWave memLp_spectatorRestWave
  from QG.Scalar.Scattering.Radial.RadialSpectator
open private lowerClock_restInputCLM lowerClock_restActiveMomentum lowerClock_restFullMomentum
  lowerClock_restFullMomentum_quasi from QG.Scalar.Scattering.LowerClock.LowerClockRestInput
open private restWave_of_shell_smul from QG.Scalar.Scattering.Radial.OccupationRadialPhase

private theorem fieldRestInput_ae_smul {c : Constants} (x : Realized c) (ϑ : Cutoff)
    (m n : ℕ) (a : Spins n) (v w : x.H.E) {r : Shell (2+m+n) → ℂ}
    (h : x.F.wave (2+m+n) w =ᵐ[volume] fun q => r q • x.F.wave (2+m+n) v q)
    (i : Spins (2+m)) :
    ((lowerClock_restInputCLM ϑ m n a w).val i : SpectatorRest m n → ℂ) =ᵐ[
      spectatorRestVolume m n] fun z => r (lowerClock_restFullMomentum c ϑ m n z) *
        (lowerClock_restInputCLM ϑ m n a v).val i z := by
  filter_upwards [(memLp_spectatorRestWave ϑ m n w a i).coeFn_toLp,
    (memLp_spectatorRestWave ϑ m n v a i).coeFn_toLp,
    (lowerClock_restFullMomentum_quasi c ϑ m n).ae h] with z hw hv hz
  rw [show (lowerClock_restInputCLM ϑ m n a w).val i z = _ from hw,
    show (lowerClock_restInputCLM ϑ m n a v).val i z = _ from hv]
  apply restWave_of_shell_smul
  let p := lowerClock_restActiveMomentum ϑ m n z
  let q := lowerClock_restFullMomentum c ϑ m n z
  change spectator x w z.1.1 a p = r q • spectator x v z.1.1 a p
  funext j
  have hj := congrFun hz (Fin.append j a)
  change x.F.wave (2+m+n) w q (Fin.append j a) =
    r q * x.F.wave (2+m+n) v q (Fin.append j a) at hj
  change (jac c p : ℂ) * x.F.wave (2+m+n) w q (Fin.append j a) =
    r q * ((jac c p : ℂ) * x.F.wave (2+m+n) v q (Fin.append j a))
  rw [hj, mul_left_comm]

/-- The sector phase pulls back to the full momentum of the rest chart. -/
theorem fieldRestInput_phase {c : Constants} (x : Realized c) (ϑ : Cutoff)
    (m n : ℕ) (a : Spins n) {E : Shell (2+m+n) → ℝ} (hm : Measurable E)
    (he : ∀ (σ : Equiv.Perm (Fin (2+m+n))) q, E (q ∘ σ) = E q)
    (t : ℝ) (v : x.H.E) (i : Spins (2+m)) :
    ((lowerClock_restInputCLM ϑ m n a (fieldSectorPhase x hm t v)).val i :
      SpectatorRest m n → ℂ) =ᵐ[spectatorRestVolume m n] fun z =>
      cis (-(t / c.hbar) * E (lowerClock_restFullMomentum c ϑ m n z)) *
        (lowerClock_restInputCLM ϑ m n a v).val i z :=
  fieldRestInput_ae_smul x ϑ m n a v _ (fieldSectorPhase_wave x hm he t v).1 i

/-- A vanishing input-shell wave gives the zero rest input. -/
theorem fieldRestInput_zero {c : Constants} (x : Realized c) (ϑ : Cutoff)
    (m n : ℕ) (a : Spins n) (v : x.H.E)
    (hv : x.F.wave (2+m+n) v =ᵐ[volume] 0) :
    lowerClock_restInputCLM ϑ m n a v = 0 := by
  have h : x.F.wave (2+m+n) v =ᵐ[volume] fun q => (0 : ℂ) • x.F.wave (2+m+n) v q := by
    filter_upwards [hv] with q hq
    simpa only [Pi.zero_apply, zero_smul] using hq
  apply Subtype.ext
  funext i
  apply Lp.ext
  filter_upwards [fieldRestInput_ae_smul x ϑ m n a v v h i,
    Lp.coeFn_zero ℂ 2 (spectatorRestVolume m n)] with z hz h0
  exact (hz.trans (zero_mul _)).trans h0.symm

end QG.Scalar.Scattering
