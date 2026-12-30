import QG.Scalar.Scattering.SoftLimits.Packets.MarkMeasurable
import QG.Scalar.Scattering.PhaseSpace.PairSpectralMeasure
import QG.Scalar.Scattering.Shifts.Shift
import QG.Scalar.Scattering.SoftLimits.Packets.SoftAngleDecay
import QG.Scalar.Scattering.SoftLimits.Packets.SoftReference

/-! Weak angular decay of the difference between the undated and dated soft traces. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private markMeasurable_null markMeasurable_direction markMeasurable_Tsoft
  from QG.Scalar.Scattering.SoftLimits.Packets.MarkMeasurable
open private abs_entry_le_frobenius from QG.Scalar.Scattering.SoftLimits.Packets.SoftReference
open private fieldOrbit_integrable_phase from QG.Scalar.Scattering.Transport.FieldOrbit

/-- An unbounded signed scaled date makes the formation contribution vanish
against every integrable angular test on the incoming pair. -/
theorem softTrace_decay (c : Constants) (P : Four) (hP : ‖P.2‖ < P.1)
    (l : Space3) (hl : l ≠ 0) (i : Component) (f : Angle → ℂ) (hf : Integrable f phaseTwo)
    {ι : Type*} {d : Filter ι} {a t : ι → ℝ}
    (ht : Tendsto (fun j => a j ^ 6 * t j) d (cocompact ℝ)) :
    Tendsto (fun j => ∫ n, f n *
      (softTrace c (a j) none (boostedRestPair P n) l i -
        softTrace c (a j) (some (t j)) (boostedRestPair P n) l i) ∂phaseTwo) d (𝓝 0) := by
  rcases i with ⟨u,v⟩ | ⟨⟩
  · let p := boostedRestPair P
    let w (s : ι) := a s ^ 6 * t s * ‖l‖ / c.hbar
    have hw : Tendsto w d (cocompact ℝ) := by
      have hs : ‖l‖ / c.hbar ≠ 0 := div_ne_zero (norm_ne_zero_iff.mpr hl) c.quantum.ne'
      refine ((tendsto_cocompact_mul_right₀ hs).comp ht).congr (fun s => ?_)
      exact (mul_div_assoc (a s ^ 6 * t s) ‖l‖ c.hbar).symm
    have hunit : ‖unitDirection l‖ = 1 := by
      rw [unitDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hl)]
    have hp (k : Fin 2) : Measurable (fun n => p n k) :=
      (measurable_pi_apply k).comp
        (measurable_boostedRestPair.comp (measurable_const.prodMk measurable_id))
    have henergy (n : Angle) : (∑ k : Fin 2, ‖p n k‖) = P.1 := by
      simpa only [p, total, Prod.fst_sum, nullVec] using
        congrArg Prod.fst (total_boostedRestPair P hP n)
    let b (k : Fin 2) (n : Angle) : ℂ := Tsoft (nullVec (p n k)) (unitDirection l) u v
    let F (k : Fin 2) (n : Angle) := f n * b k n
    have hF (k : Fin 2) : Integrable (F k) phaseTwo := by
      have hb : Measurable (b k) := Complex.continuous_ofReal.measurable.comp
        (markMeasurable_Tsoft (markMeasurable_null (hp k)) measurable_const u v)
      refine hf.mul_bdd (c := 2 * P.1) hb.aestronglyMeasurable (ae_of_all _ fun n => ?_)
      have hn : ‖p n k‖ ≤ P.1 := by
        rw [← henergy n]
        exact Finset.single_le_sum (fun j _ => norm_nonneg (p n j)) (Finset.mem_univ k)
      change ‖(Tsoft (nullVec (p n k)) (unitDirection l) u v : ℂ)‖ ≤ 2 * P.1
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_entry_le_frobenius _ _ _).trans
        ((norm_Tsoft_le _ rfl _ hunit).trans (mul_le_mul_of_nonneg_left hn two_pos.le))
    let θ (k : Fin 2) (n : Angle) := 1 - ⟪unitDirection (p n k), unitDirection l⟫_ℝ
    let H (k : Fin 2) (s : ι) (n : Angle) := F k n * cis (w s * θ k n)
    have hH (k : Fin 2) (s : ι) : Integrable (H k s) phaseTwo := by
      have hm : Measurable (θ k) :=
        measurable_const.sub ((markMeasurable_direction (hp k)).inner measurable_const)
      simpa only [H, neg_mul, neg_neg] using fieldOrbit_integrable_phase hm (hF k) (-(w s))
    have hLine (k : Fin 2) : Tendsto (fun s => ∫ n, H k s n ∂phaseTwo) d (𝓝 0) :=
      (softAngle_decay P hP k l hl (F k) (hF k)).comp hw
    let B (s : ι) := ∑ k : Fin 2, ∫ n, H k s n ∂phaseTwo
    have hB : Tendsto B d (𝓝 0) := by
      simpa only [B, Fin.sum_univ_two, add_zero] using (hLine 0).add (hLine 1)
    let J (s : ι) := shiftChar (w s / (1 + |Real.log (a s)|))
    have hBJ : Tendsto (fun s => B s * J s) d (𝓝 0) := by
      refine squeeze_zero_norm (fun s => ?_) (by simpa only [norm_zero] using hB.norm)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_shiftChar_le _)
    refine hBJ.congr fun s => ?_
    calc
      B s * J s = (∫ n, ∑ k : Fin 2, H k s n ∂phaseTwo) * J s := by
        rw [integral_finsetSum _ (fun k _ => hH k s)]
      _ = ∫ n, (∑ k : Fin 2, H k s n) * J s ∂phaseTwo := (integral_mul_const _ _).symm
      _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun n => ?_)
        simp only [softTrace, formation, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        simp only [H, F, b, θ, w, J, p]
        ring
  · simpa only [softTrace, sub_self, mul_zero, integral_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℂ)) d (𝓝 0))

end QG.Scalar.Scattering
