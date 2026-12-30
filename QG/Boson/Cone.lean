import QG.ScalarModel.Fock
import QG.Recognition.Charges

/-! Support of the actual joint charge in every occupation, including the empty shell. See
`eq:free` in the exposition and `sp:I:eq:free`. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace QG.Boson
open ScalarModel

variable {hbar : ℝ} {n : ℕ} {H : Hilbert}

theorem freeTotal_time (k : Shell n) :
    (freeTotal hbar k).1 = ∑ j, hbar * ‖k j‖ := by
  simp only [freeTotal, Prod.fst_sum, Prod.smul_fst, smul_eq_mul]

theorem freeTotal_space (k : Shell n) :
    (freeTotal hbar k).2 = ∑ j, hbar • k j := by
  simp only [freeTotal, Prod.snd_sum, Prod.smul_snd]

theorem freeTotal_mem_cone (hh : 0 ≤ hbar) (k : Shell n) : freeTotal hbar k ∈ cone := by
  change ‖(freeTotal hbar k).2‖ ≤ (freeTotal hbar k).1
  rw [freeTotal_space, freeTotal_time]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => by
    rw [norm_smul, Real.norm_of_nonneg hh])

theorem wave_eq_zero (F : Fock H hbar) (v : H.E)
    (hz : ∀ n, F.wave n v =ᵐ[volume] 0) : v = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have term (n : ℕ) : sectorInner (F.wave n v) (F.wave n v) = 0 := by
    unfold sectorInner
    apply integral_eq_zero_of_ae
    filter_upwards [hz n] with k hk
    simp [hk]
  simpa only [term, tsum_zero] using (F.inner v v).tsum_eq.symm

theorem charge_future (F : Fock H hbar) (hh : 0 ≤ hbar) : F.charge.P coneᶜ = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply wave_eq_zero F
  intro n
  filter_upwards [F.particles _ Recognition.measurableCone.compl n v] with k hk
  simpa [freeTotal_mem_cone hh] using hk

end QG.Boson
