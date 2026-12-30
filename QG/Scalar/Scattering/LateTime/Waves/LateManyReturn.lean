import QG.Scalar.Scattering.LateTime.Waves.LateManyScreen
import QG.Scalar.Scattering.LateTime.Waves.LateManySum
import QG.Scalar.Scattering.LateTime.Waves.LateCartesianReturn

/-! The adjoint Cartesian return of a positive split phase below the test cut. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open private lowerClock_rawColumn LowerClockCartesianL2
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator

open private lateScreenReturnSplit lateScreenReturnSplit_norm lateScreenReturnSplit_append
  from QG.Scalar.Scattering.LateTime.Waves.LateCartesianReturn

/-- Return an exact Cartesian split amplitude to its physical occupation.
The cut preserves its support below the energy cap at that occupation. -/
theorem late_many_return (c : Constants) (l n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {x : Realized c} (ϑ : Cutoff) (a : Spins n) (j : Spins (2+l))
      {t E δ D L B : ℝ} {N J : ℕ}, δ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D → 0 ≤ L → E < B →
      E ≤ c.mass * Real.exp (-(((2+l+n : ℕ) : ℝ)^2)) → 2+l+n ≤ N → 2+l+n ≤ J →
      ∀ (π : SignedPhasePartition (2+l+n)), FieldMany π →
      ∀ (f : Shell n × Shell (2+l) → ℂ) (z : LowerClockCartesianL2 l n),
        ⇑z =ᵐ[(volume : Measure (Shell n)).prod volume]
          (fun y => signedPhaseFactor c π t (Fin.append y.2 y.1) * f y) →
        (∀ y, f y ≠ 0 → let q := Fin.append y.2 y.1
          ‖q‖ ≤ 1 ∧ (freeTotal c.hbar q).1 ≤ E ∧ ∀ i, δ ≤ ‖q i‖) →
        (∀ y, ‖f y‖ ≤ D) → (∀ y y', ‖f y - f y'‖ ≤ L*‖y-y'‖) →
        LateManyWave x J t E D (C*(D+L)/δ)
          ((Canonical.LowerClock.cut x B N).adjoint ((lowerClock_rawColumn ϑ l n a j).adjoint z)) := by
  obtain ⟨C, hC, hScreen⟩ := late_many_screen c (2+l+n)
  refine ⟨C, hC, ?_⟩
  intro x ϑ a j t E δ D L B N J hδ hD hL hEB hCap hN hJ π hπ f z hz hSupport hSize hLip
  let r := 2+l
  let s := r+n
  let S := lateScreenReturnSplit r n
  let F := f ∘ S
  have hFSupport (q : Shell s) (hq : F q ≠ 0) :
      ‖q‖ ≤ 1 ∧ (freeTotal c.hbar q).1 ≤ E ∧ ∀ i, δ ≤ ‖q i‖ := by
    have hqAppend : Fin.append (S q).2 (S q).1 = q := Fin.append_castAdd_natAdd
    simpa only [hqAppend] using hSupport (S q) hq
  have hFLip (q q' : Shell s) : ‖F q - F q'‖ ≤ L*‖q-q'‖ := by
    have hSplit : ‖S q-S q'‖ ≤ ‖q-q'‖ := by
      rw [← map_sub]
      exact (S.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (lateScreenReturnSplit_norm r n))
    exact (hLip (S q) (S q')).trans (mul_le_mul_of_nonneg_left hSplit hL)
  obtain ⟨U, hU, hRow, hPair⟩ :=
    hScreen (t := t) hδ hD hL π hπ (Fin.append j a) F hFSupport (fun q => hSize (S q)) hFLip
  let coordinates : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  obtain ⟨v, hv, hOther⟩ := Fields.single_sector coordinates hU
  let A := lowerClock_rawColumn (x := x) ϑ l n a j
  let P := Canonical.LowerClock.cut x B N
  have hAppend := append_swap_volume_preserving r n
  let e : Shell n × Shell r ≃ᵐ Shell s :=
    { toEquiv := (Equiv.prodComm (Shell n) (Shell r)).trans (Fin.appendEquiv r n)
      measurable_toFun := hAppend.measurable
      measurable_invFun := S.continuous.measurable }
  have hFAppend (y : Shell n × Shell r) : F (Fin.append y.2 y.1) = f y := by
    exact congrArg f (lateScreenReturnSplit_append y)
  have hs2 : 2 ≤ s := by dsimp only [s, r]; omega
  have hEnergy (y : Shell n × Shell r) (hy : f y ≠ 0) :
      (freeTotal c.hbar (Fin.append y.2 y.1)).1 ∈ Canonical.LowerClock.energySlice c B s := by
    let q := Fin.append y.2 y.1
    have hq := hSupport y hy
    have hPos : 0 < (freeTotal c.hbar q).1 := by
      let i : Fin s := ⟨0, by omega⟩
      rw [Boson.freeTotal_time]
      exact (mul_pos c.quantum (hδ.1.trans_le (hq.2.2 i))).trans_le
        (Finset.single_le_sum (fun j _ => mul_nonneg c.quantum.le (norm_nonneg (q j)))
          (Finset.mem_univ i))
    rw [Canonical.LowerClock.energySlice_eq B s (by omega)]
    exact ⟨⟨hPos, hq.2.1.trans_lt hEB⟩, hq.2.1.trans hCap⟩
  have hReturn : P.adjoint (A.adjoint z) = v := by
    apply ext_inner_left ℂ
    intro u
    have hVu : ⟪u, v⟫_ℂ = sectorInner (x.F.wave s u) U :=
      (Fields.sector_only_pairing coordinates hOther u).trans
        (Boson.sectorInner_congr EventuallyEq.rfl hv)
    rw [P.adjoint_inner_right, A.adjoint_inner_right, L2.inner_def, hVu,
      hPair (x.F.wave s u) (x.F.valid s u)]
    have hRaw := late_raw_input (x := x) (u := P u) ϑ EventuallyEq.rfl a j
    have hCut := hAppend.quasiMeasurePreserving.ae (Canonical.LowerClock.cut_wave x B N s u)
    calc
      _ = ∫ y, conj (lateSlotInput (x.F.wave s u) a j y) *
          (signedPhaseFactor c π t (Fin.append y.2 y.1) * f y)
          ∂(volume : Measure (Shell n)).prod volume := by
        apply integral_congr_ae
        filter_upwards [hRaw, hz, hCut] with y hRaw' hz' hCut'
        rw [RCLike.inner_apply', show (A (P u)) y = _ from hRaw', hz']
        by_cases hy : f y = 0
        · simp only [hy, mul_zero]
        · let q := Fin.append y.2 y.1
          change x.F.wave s (P u) q = (if s ∈ Finset.Icc 2 N ∧
            (freeTotal c.hbar q).1 ∈ Canonical.LowerClock.energySlice c B s then
              x.F.wave s u q else 0) at hCut'
          rw [ite_eq_left ⟨Finset.mem_Icc.mpr ⟨hs2, hN⟩, hEnergy y hy⟩] at hCut'
          change conj (x.F.wave s (P u) q (Fin.append j a)) * (signedPhaseFactor c π t q * f y) =
            conj (x.F.wave s u q (Fin.append j a)) * (signedPhaseFactor c π t q * f y)
          rw [hCut']
      _ = _ := by
        have hInt := hAppend.integral_comp e.measurableEmbedding
          (fun q => conj (x.F.wave s u q (Fin.append j a)) * (signedPhaseFactor c π t q * F q))
        simpa only [lateSlotInput, hFAppend] using hInt
  change LateManyWave x J t E D (C*(D+L)/δ) (P.adjoint (A.adjoint z))
  rw [hReturn]
  refine ⟨(finiteCount_iff J v).mpr (fun m hm => hOther m (by omega)), ?_⟩
  intro m _
  by_cases hm : m = s
  · subst m
    exact hRow.congr hv.symm
  · exact (LateManyRow.zero.mono le_rfl hD (by positivity [hδ.1])).congr (hOther m hm).symm

end QG.Scalar.Scattering
