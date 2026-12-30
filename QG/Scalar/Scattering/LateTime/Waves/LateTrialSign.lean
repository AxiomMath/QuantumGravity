import QG.Scalar.Scattering.LateTime.Groups.LateConservingSlot
import QG.Scalar.Scattering.LateTime.Groups.LateRadialSymbol
import QG.Scalar.Scattering.PhaseSpace.SpectatorSupport
import QG.Scalar.Scattering.SoftLimits.Packets.HardScale
import QG.Scalar.Scattering.Clustering.NoSpectators

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private append_empty from QG.Scalar.Scattering.Clustering.NoSpectators
open private lowerClock_rawColumn from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_cartesianMeasure from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private lowerClock_rawColumn_ae from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree
open private lateRadialColumn_ae from QG.Scalar.Scattering.LateTime.Groups.LateConservingSlot

/-- A compact support with positive invariant mass gives a uniform signed
multiplier estimate on the dilated trial's zero-spectator columns. -/
theorem late_trial_sign {c : Constants} {x : Realized c} (p : Packets x) (ϑ : Cutoff)
    {m : ℕ} {P : Set (Shell (2+m))} (hP : IsCompact P) {μ : ℝ} (hμ : 0 < μ)
    (hm : ∀ k ∈ P, μ ≤ invariantMass (total k)) :
    ∃ C ≥ (0 : ℝ), ∀ a : ℝ, 0 < a → ∀ u : Sector (2+m), supported P u →
      Ordered (cartesian c u) → ∀ w : ℝ, 0 < w → ∀ t : ℝ, t ≠ 0 → ∀ s i,
      ‖lateRadialColumn ϑ w m 0 s i t (p.trial a u) -
        (if 0 < t then Complex.I else -Complex.I) • lowerClock_rawColumn ϑ m 0 s i (p.trial a u)‖ ≤
        C / (w * a * |t/c.hbar|) * ‖p.trial a u‖ := by
  have hContinuous : Continuous (fun k : Shell (2+m) => (total k).1) := by
    unfold total nullVec
    fun_prop
  obtain ⟨D, hD⟩ := hP.bddAbove_image hContinuous.continuousOn
  let E := max D 1
  have hE : 0 < E := one_pos.trans_le (le_max_right _ _)
  let d := μ^2 / E
  have hd : 0 < d := div_pos (pow_pos hμ _) hE
  obtain ⟨B, hB, hPrice⟩ := lateRadialSymbol_price ϑ
  refine ⟨B / d, div_nonneg hB hd.le, ?_⟩
  intro a ha u hu hOrd w hw t ht s i
  let ψ := p.trial a u
  let raw := lowerClock_rawColumn ϑ m 0 s i ψ
  let late := lateRadialColumn ϑ w m 0 s i t ψ
  let τ := t / c.hbar
  let sign : ℂ := if 0 < t then Complex.I else -Complex.I
  let price := (B / d) / (w * a * |τ|)
  have hτ : τ ≠ 0 := div_ne_zero ht c.quantum.ne'
  have hSign : (if 0 < τ then Complex.I else -Complex.I) = sign := by
    simp only [τ, sign, div_pos_iff_of_pos_right c.quantum]
  have hSupport :
      ∀ᵐ z : Shell 0 × Shell (2+m) ∂lowerClock_cartesianMeasure m 0,
        spectator (r := 2+m) x ψ z.1 s (c.hbar • z.2) ≠ 0 →
          ∃ σ : Equiv.Perm (Fin (2+m)), (c.hbar • z.2) ∘ σ ∈ (fun k => a • k) '' P := by
    let k₀ : Shell 0 := Fin.elim0
    have hs := spectator_support (r := 2+m) (n := 0) p (supported_rescale hu ha)
      (ordered_rescale c a ha u hOrd) s
    rw [Measure.volume_pi_eq_dirac k₀, ae_dirac_eq, Filter.eventually_pure] at hs
    have hScaled := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (2+m)))
      c.quantum.ne').ae hs
    filter_upwards [(Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure (Shell 0))) (ν := (volume : Measure (Shell (2+m))))).ae
        hScaled] with z hz
    simpa only [ψ, Packets.trial, Nat.add_zero, append_empty, show z.1 = k₀ from Subsingleton.elim _ _] using hz
  have hSlope {q k : Shell (2+m)} (hk : k ∈ P)
      {σ : Equiv.Perm (Fin (2+m))} (hEq : a • k = q ∘ σ) :
      a * d ≤ invariantMass (total q)^2 / (total q).1 := by
    have hTotal : total q = a • total k := by
      rw [← total_perm σ q, ← hEq, total_smul a ha.le]
    have hEnergyNonneg : 0 ≤ (total k).1 := by
      simp only [total, Prod.fst_sum, nullVec]
      positivity
    have hMassEnergy : invariantMass (total k) ≤ (total k).1 := by
      rw [invariantMass, minkowski, real_inner_self_eq_norm_sq]
      exact (Real.sqrt_le_iff).2 ⟨hEnergyNonneg, by nlinarith [sq_nonneg ‖(total k).2‖]⟩
    have hEnergy : 0 < (total q).1 := by
      rw [hTotal, Prod.smul_fst, smul_eq_mul]
      exact mul_pos ha (hμ.trans_le ((hm k hk).trans hMassEnergy))
    have hEnergyUpper : (total q).1 ≤ a * E := by
      rw [hTotal, Prod.smul_fst, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left ((hD (mem_image_of_mem _ hk)).trans (le_max_left _ _)) ha.le
    have hMass : a * μ ≤ invariantMass (total q) := by
      rw [hTotal, invariantMass_smul a ha.le]
      exact mul_le_mul_of_nonneg_left (hm k hk) ha.le
    calc
      a * d = (a * μ)^2 / (a * E) := by dsimp [d]; field_simp
      _ ≤ (a * μ)^2 / (total q).1 :=
        div_le_div_of_nonneg_left (sq_nonneg _) hEnergy hEnergyUpper
      _ ≤ invariantMass (total q)^2 / (total q).1 :=
        div_le_div_of_nonneg_right ((sq_le_sq₀ (mul_nonneg ha.le hμ.le)
          ((mul_nonneg ha.le hμ.le).trans hMass)).2 hMass) hEnergy.le
  have hNorm : ‖late - sign • raw‖ ≤ price * ‖raw‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub late (sign • raw), Lp.coeFn_smul sign raw,
      lateRadialColumn_ae ϑ w m 0 s i ψ t, lowerClock_rawColumn_ae ϑ m 0 s i ψ, hSupport]
      with z hSub hSmul hLate hRaw hSupport
    change ‖(late - sign • raw) z‖ ≤ _
    rw [hSub, Pi.sub_apply, hSmul, Pi.smul_apply, hLate]
    let r := invariantMass (total (c.hbar • z.2))^2 / (total (c.hbar • z.2)).1
    change ‖lateRadialSymbol ϑ w τ r * raw z - sign * raw z‖ ≤ price * ‖raw z‖
    rw [← sub_mul, norm_mul]
    by_cases hZero : raw z = 0
    · simp [hZero]
    have hNe : spectator (r := 2+m) x ψ z.1 s (c.hbar • z.2) ≠ 0 := by
      intro hz
      apply hZero
      rw [hRaw]
      simp [cartesian, hz]
    obtain ⟨σ, k, hk, hEq⟩ := hSupport hNe
    have hBound : a * d ≤ r := hSlope hk hEq
    have had := mul_pos ha hd
    have hError := (hPrice w τ).2.2.2 r hw (had.trans_le hBound) hτ
    rw [hSign] at hError
    refine mul_le_mul_of_nonneg_right (hError.trans ?_) (norm_nonneg _)
    calc
      B / (w * |τ| * r) ≤ B / (w * |τ| * (a * d)) :=
        div_le_div_of_nonneg_left hB (mul_pos (mul_pos hw (abs_pos.mpr hτ)) had)
          (mul_le_mul_of_nonneg_left hBound (mul_nonneg hw.le (abs_nonneg _)))
      _ = price := by dsimp [price]; rw [div_div]; congr 1; ring
  exact hNorm.trans (mul_le_mul_of_nonneg_left (lateRawColumn_le ϑ m 0 s i ψ) (by
    exact div_nonneg (div_nonneg hB hd.le) (mul_nonneg (mul_nonneg hw.le ha.le) (abs_nonneg _))))

end QG.Scalar.Scattering
