import QG.Scalar.Scattering.LateTime.Waves.LateScreenWave
import QG.Scalar.Scattering.LateTime.Angles.LateAngularInput
import QG.Scalar.Fields.Occupation.FockSector

/-! The adjoint Cartesian return preserves the screened wave jet below the test cut. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open private lowerClock_rawColumn LowerClockCartesianL2
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator

private def lateScreenReturnSplit (r n : ℕ) : Shell (r+n) →L[ℝ] Shell n × Shell r :=
  (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd r i)).prod
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd n i))

private theorem lateScreenReturnSplit_norm (r n : ℕ) : ‖lateScreenReturnSplit r n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
  change max ‖fun i : Fin n => q (Fin.natAdd r i)‖ ‖fun i : Fin r => q (Fin.castAdd n i)‖ ≤ 1 * ‖q‖
  rw [one_mul, max_le_iff]
  exact ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm q _,
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm q _⟩

private theorem lateScreenReturnSplit_append {r n : ℕ} (y : Shell n × Shell r) :
    lateScreenReturnSplit r n (Fin.append y.2 y.1) = y := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact Fin.append_right y.2 y.1 i
  · exact Fin.append_left y.2 y.1 i

/-- An exact Cartesian output of the column has a single-occupation
representative after the physical adjoint and the finite test cut. -/
theorem late_screen_return (c : Constants) (l n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {x : Realized c} (ϑ : Cutoff) (a : Spins n) (j : Spins (2+l))
      {E δ D B : ℝ} {N L : ℕ}, δ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D → E < B →
      B ≤ c.mass * Real.exp (-((L : ℝ)^2)) → 2+l+n ≤ N → 2+l+n ≤ L →
      ∀ (f : Shell n × Shell (2+l) → ℂ) (z : LowerClockCartesianL2 l n),
        ⇑z =ᵐ[(volume : Measure (Shell n)).prod volume] f → ContDiff ℝ 1 f →
        (∀ y, f y ≠ 0 → let q := Fin.append y.2 y.1
          ‖q‖ ≤ 1 ∧ (freeTotal c.hbar q).1 ≤ E ∧ ∀ i, δ ≤ ‖q i‖) →
        (∀ y, ‖f y‖ ≤ D ∧ ‖fderiv ℝ f y‖ ≤ D) →
        LateWave x L E 0 (C * D / δ)
          ((Canonical.LowerClock.cut x B N).adjoint ((lowerClock_rawColumn ϑ l n a j).adjoint z)) := by
  obtain ⟨C, hC, hScreen⟩ := late_screen_wave c (2+l+n)
  refine ⟨C, hC, ?_⟩
  intro x ϑ a j E δ D B N L hδ hD hEB hB hN hL f z hz hf hSupport hBounds
  let r := 2+l
  let s := r+n
  let S := lateScreenReturnSplit r n
  let F := f ∘ S
  have hF : ContDiff ℝ 1 F := hf.comp S.contDiff
  have hFSupport (q : Shell s) (hq : F q ≠ 0) :
      ‖q‖ ≤ 1 ∧ (freeTotal c.hbar q).1 ≤ E ∧ ∀ i, δ ≤ ‖q i‖ := by
    have hqAppend : Fin.append (S q).2 (S q).1 = q := Fin.append_castAdd_natAdd
    simpa only [hqAppend] using hSupport (S q) hq
  have hFBounds (q : Shell s) : ‖F q‖ ≤ D ∧ ‖fderiv ℝ F q‖ ≤ D := by
    refine ⟨(hBounds (S q)).1, ?_⟩
    rw [((hf.differentiable (by norm_num) (S q)).hasFDerivAt.comp q S.hasFDerivAt).fderiv]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (lateScreenReturnSplit_norm r n))).trans
      (hBounds (S q)).2
  obtain ⟨U, hU, hJet, hPair⟩ := hScreen hδ hD (Fin.append j a) F hF hFSupport hFBounds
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
  have hsL : (s : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hCap : B ≤ c.mass * Real.exp (-((s : ℝ)^2)) := hB.trans
    (mul_le_mul_of_nonneg_left (Real.exp_monotone (neg_le_neg
      (pow_le_pow_left₀ (by positivity) hsL _))) (planck_pos c).le)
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
    exact ⟨⟨hPos, hq.2.1.trans_lt hEB⟩, (hq.2.1.trans hEB.le).trans hCap⟩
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
      _ = ∫ y, conj (lateSlotInput (x.F.wave s u) a j y) * f y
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
          change conj (x.F.wave s (P u) q (Fin.append j a)) * f y =
            conj (x.F.wave s u q (Fin.append j a)) * f y
          rw [hCut']
      _ = _ := by
        have hInt := hAppend.integral_comp e.measurableEmbedding
          (fun q => conj (x.F.wave s u q (Fin.append j a)) * F q)
        simpa only [lateSlotInput, hFAppend] using hInt
  change LateWave x L E 0 (C * D / δ) (P.adjoint (A.adjoint z))
  rw [hReturn]
  refine ⟨(finiteCount_iff L v).mpr (fun m hm => hOther m (by omega)), ?_⟩
  intro m _
  by_cases hm : m = s
  · subst m
    exact ⟨U, hv, hJet⟩
  · exact ⟨0, hOther m hm, LateWaveJet.zero c m E 0 (by positivity [hδ.1])⟩

end QG.Scalar.Scattering
