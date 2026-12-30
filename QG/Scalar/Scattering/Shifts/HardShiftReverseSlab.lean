import QG.Scalar.Scattering.Shifts.HardShiftReverseRow
import QG.Scalar.Scattering.Shifts.HardShiftSoft

/-! A positive outgoing energy slab is separated from the null and
zero-radius boundaries of the marked sampling chart. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShift_mass_pos from QG.Scalar.Scattering.Shifts.HardShiftWindow

theorem hardShiftReverseSlab_lower_le_radius (c : Constants) {B ε : ℝ}
    (hB : 0 < B) (hε : 0 < ε) {k : Shell 3}
    (hk : massShell k) (hm : hardShiftMask c B (arguments k) ≠ 0) (he : ε ≤ energy k) :
    ε * (ε/c.mass)^6 ≤ radius k := by
  have hp : arguments k ∈ positiveWindow := ⟨hε.trans_le he, hk.2, norm_pos_iff.mpr (hk.1 2)⟩
  have h := (hardShiftMask_support c hB ⟨subset_tsupport _ hm,hp⟩).2.2.1
  change (energy k/c.mass)^6 ≤ radius k / energy k at h
  have hpow := pow_le_pow_left₀ (div_nonneg hε.le (hardShift_mass_pos c).le)
    (div_le_div_of_nonneg_right he (hardShift_mass_pos c).le) 6
  exact (mul_le_mul he hpow (by positivity) (hε.trans_le he).le).trans
    (by simpa only [mul_comm] using (le_div_iff₀ (hε.trans_le he)).mp h)

theorem hardShiftReverseSlab_timelike_margins (c : Constants) {B ε : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass/2) (hε : 0 < ε) {k : Shell 3}
    (hk : massShell k) (hm : hardShiftMask c B (arguments k) ≠ 0) (he : ε ≤ energy k)
    (i : Fin 2) {b : ℝ} (hb : |b| ≤ 1/2) :
    let ρ := ε * (ε/c.mass)^6
    let P := total k
    let Q := P - nullVec (k 2)
    let S := shifted c k i b
    4*ρ ≤ P.1 - ‖P.2‖ ∧ 2*ρ ≤ Q.1 - ‖Q.2‖ ∧ (3/2)*ρ ≤ S.1 - ‖S.2‖ := by
  have hr := hardShiftReverseSlab_lower_le_radius c hB hε hk hm he
  have hgap := hardShiftMask_energyGap c hB hsmall hk hm
  have hQ : ‖(total k).2 - k 2‖ ≤ ‖(total k).2‖ + radius k := norm_sub_le _ _
  have hS := (abs_le.mp (hardShift_energy_displacement c k i hb)).1
  dsimp only
  refine ⟨by change _ ≤ energy k - _; linarith, ?_, ?_⟩
  · change _ ≤ energy k - radius k - ‖(total k).2 - k 2‖
    linarith
  · change _ ≤ (shifted c k i b).1 - ‖(total k).2‖
    linarith

theorem hardShiftReverseCoeff_outgoingSupport (c : Constants) (B D : ℝ)
    {v : Space3} {i : Fin 2} {a : Spins 3} {s : Spins 2}
    {o : HardShiftOutgoingFibre} {z : Sample}
    (h : hardShiftReverseCoeff c B D v i a s o z ≠ 0) :
    ‖v‖ < o.1 ∧ o.1 ≤ D ∧ ‖o.2.1‖ ≤ o.1 := by
  let out := hardShiftToOutput v o
  let k := hardShiftOutputMap out
  have hg : out ∈ hardShiftOutputDomain ∧ massShell k ∧
      hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ D ∧
      activeSample k (hardShiftToJitter c k i z) ∧
      future (shifted c k i (hardShiftToJitter c k i z).1) := by
    by_contra hn
    exact h (ite_eq_right hn)
  have htotal : total k = (o.1,v) := hardShiftTriple_total hg.1.1 hg.1.2 o.2.2
  have ho : ‖v‖ < o.1 := hg.1.1
  have hE : energy k = o.1 := congrArg Prod.fst htotal
  have hleg : k 2 = o.2.1 := by
    change hardShiftTriple (o.1,v) o.2.1 o.2.2 2 = _
    exact Fin.snoc_last _ _
  refine ⟨ho, hE ▸ hg.2.2.2.1, ?_⟩
  rw [← hleg, ← hE]
  change ‖k 2‖ ≤ (total k).1
  unfold total
  rw [Prod.fst_sum]
  exact Finset.single_le_sum (fun j _ => norm_nonneg (k j)) (Finset.mem_univ (2 : Fin 3))

end QG.Scalar.Scattering
