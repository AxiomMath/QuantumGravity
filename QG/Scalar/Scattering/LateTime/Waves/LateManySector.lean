import QG.Scalar.Scattering.LateTime.Waves.LateManyProject
import QG.Scalar.Scattering.LateTime.Waves.LateFlightTime
import QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra
import QG.Scalar.Scattering.Shifts.HardShiftReverseSpectator
import QG.Scalar.Fields.Occupation.FockSector

/-! A physical higher-occupation wave from regular split coefficients
and a controlled Cartesian error. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson

open private orderedCount_wave_same orderedCount_wave_other
  from QG.Scalar.Scattering.Products.OrderedPower
open private sectorInner_add_right_of_memLp from QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra
open private sectorInner_raw_norm_le from QG.Scalar.Scattering.Shifts.HardShiftReverseSpectator

/-- Lift the projected split row at a fixed occupation. The residual
pairing sees only the Cartesian box error, so the lift approximates the
incoming exact-count vector in Hilbert norm. -/
theorem late_many_sector {c : Constants} {x : Realized c} {S : Sectors x.H}
    (hF : x.F = S.fock c.hbar) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {t E δ D L ε : ℝ}, δ ∈ Ioc (0 : ℝ) 1 →
      0 ≤ D → 0 ≤ L → 0 ≤ ε → ∀ f : SignedPhasePartition n → Sector n,
      (∀ p, LateManyProfile c E D L (f p)) →
      (∀ p, ¬ FieldMany p → f p = 0) →
      (∀ p k i, f p k i ≠ 0 → ∀ j, δ ≤ ‖k j‖) →
      ∀ (u : x.H.E) (e : Sector n), LateTreeBox e δ ε → FastTreeL2 e →
      S.wave n u =ᵐ[volume] signedPhaseSector c t f + e →
      ∃ v, ‖orderedCount S n u - v‖ ≤ C*ε ∧
        LateManyWave x n t E (C*D) (C*(D+L)/δ) v := by
  obtain ⟨A, hA, hProject⟩ := late_many_project c n
  obtain ⟨B, _, hBoxNorm⟩ := late_flight_box_norm n
  let N := (Fintype.card (Spins n) : ℝ)
  let C := max A (N*B)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hAC : A ≤ C := le_max_left _ _
  have hBC : N*B ≤ C := le_max_right _ _
  have hC : 0 ≤ C := hA.trans hAC
  refine ⟨C, hC, ?_⟩
  intro t E δ D L ε hδ hD hL hε f hf hZero hFloor u e hBox hEL2 hRep
  obtain ⟨U, hU, hRow, hPair⟩ := hProject (t := t) hδ hD hL f hf hZero hFloor
  obtain ⟨v, hv, hvOff⟩ := Fields.single_sector S hU
  let z := orderedCount S n u - v
  let W := S.wave n z
  let F := signedPhaseSector c t f
  have hWV : SymmetricSector W := S.valid n z
  have hSub (m : ℕ) :
      S.wave m z =ᵐ[volume] S.wave m (orderedCount S n u) - S.wave m v := by
    simpa only [z, sub_eq_add_neg, neg_one_smul] using
      (S.wave_add m (orderedCount S n u) ((-1 : ℂ) • v)).trans
        (EventuallyEq.rfl.add (S.wave_smul m (-1) v))
  have hzOff (m : ℕ) (hm : m ≠ n) : S.wave m z =ᵐ[volume] 0 :=
    (hSub m).trans (by simpa only [sub_self] using
      (orderedCount_wave_other S hm u).sub (hvOff m hm))
  have hWRep : W + U =ᵐ[volume] F + e := by
    have hzRep : W =ᵐ[volume] (F+e)-U :=
      (hSub n).trans (((orderedCount_wave_same S n u).trans hRep).sub hv)
    filter_upwards [hzRep] with k hk
    simp only [Pi.add_apply, hk, Pi.sub_apply, sub_add_cancel]
  have hFL2 (i : Spins n) : MemLp (fun k => F k i) 2 volume := by
    refine (((S.valid n u).1 i).sub (hEL2 i)).ae_eq ?_
    filter_upwards [hRep] with k hk
    change S.wave n u k i - e k i = F k i
    rw [hk, Pi.add_apply, Pi.add_apply, add_sub_cancel_right]
  have hResidual : sectorInner W W = sectorInner W e := by
    apply add_right_cancel (b := sectorInner W U)
    calc
      _ = sectorInner W (W+U) := (sectorInner_add_right_of_memLp hWV.1 hWV.1 hU.1).symm
      _ = sectorInner W (F+e) := sectorInner_congr EventuallyEq.rfl hWRep
      _ = sectorInner W F + sectorInner W e := sectorInner_add_right_of_memLp hWV.1 hFL2 hEL2
      _ = sectorInner W e + sectorInner W U := by
        rw [← hPair W hWV]
        exact add_comm _ _
  have hDiagonal : ⟪z,z⟫_ℂ = sectorInner W W := Fields.sector_only_pairing S hzOff z
  have hNorm : normSector W = ‖z‖ := by
    rw [normSector, ← hDiagonal, inner_self_eq_norm_sq_to_K]
    rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re,
      Real.sqrt_sq (norm_nonneg z)]
  have hSq : ‖z‖^2 ≤ N*‖z‖*(B*ε) := by
    calc
      _ = ‖sectorInner W e‖ := by
        rw [← hResidual, ← hDiagonal, inner_self_eq_norm_sq_to_K,
          norm_pow, RCLike.norm_ofReal, abs_norm]
      _ ≤ N*normSector W*normSector e := sectorInner_raw_norm_le hWV.1 hEL2
      _ ≤ _ := by
        rw [hNorm]
        exact mul_le_mul_of_nonneg_left (hBoxNorm hε hBox hEL2) (mul_nonneg hN (norm_nonneg _))
  have hDist : ‖z‖ ≤ C*ε := by
    by_cases hz : z = 0
    · simpa only [hz, norm_zero] using mul_nonneg hC hε
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
    calc
      _ = ‖z‖^2 := by ring
      _ ≤ N*‖z‖*(B*ε) := hSq
      _ = ‖z‖*((N*B)*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBC hε) (norm_nonneg _)
  have hWave : x.F.wave = S.wave := by rw [hF]; rfl
  have hPrice : A*(D+L)/δ ≤ C*(D+L)/δ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAC (add_nonneg hD hL)) hδ.1.le
  refine ⟨v, hDist, (finiteCount_iff n v).mpr (fun m hm => ?_), ?_⟩
  · simpa only [hWave] using hvOff m hm.ne'
  · intro m _
    by_cases hm : m = n
    · subst m
      exact (hRow.mono le_rfl (mul_le_mul_of_nonneg_right hAC hD) hPrice).congr
        (by simpa only [hWave] using hv.symm)
    · exact (LateManyRow.zero.mono le_rfl (mul_nonneg hC hD) (by positivity [hδ.1])).congr
        (by simpa only [hWave] using (hvOff m hm).symm)

end QG.Scalar.Scattering
