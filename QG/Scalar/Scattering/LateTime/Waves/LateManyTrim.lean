import QG.Scalar.Scattering.LateTime.Waves.LateManyReturn
import QG.Scalar.Scattering.LateTime.Waves.LateMassStrip
import QG.Scalar.Scattering.LateTime.Angles.LateRowApprox

/-! Trim small Cartesian legs before returning a split row to Fock space. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000

open private lowerClock_rawColumn LowerClockCartesianL2
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_cut_adjoint from QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry
open private lowerClock_cut_contract from QG.Scalar.Scattering.LowerClock.LowerClockOccupationTail
open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator
open private late_mass_small_leg from QG.Scalar.Scattering.LateTime.Waves.LateMassStrip
open private late_row_compact late_row_error from QG.Scalar.Scattering.LateTime.Angles.LateRowApprox

/-- Trimming at scale ε² costs order ε in Hilbert norm and order ε⁻⁴
in the Lipschitz bound of the returned coefficients. -/
theorem late_many_trim (c : Constants) (l n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {x : Realized c} (ϑ : Cutoff) (a : Spins n) (j : Spins (2+l))
      {t E ε D L B : ℝ} {N J : ℕ}, ε ∈ Ioc (0 : ℝ) 1 → 0 ≤ D → 0 ≤ L → E < B →
      E ≤ c.mass * Real.exp (-(((2+l+n : ℕ) : ℝ)^2)) → 2+l+n ≤ N → 2+l+n ≤ J →
      ∀ (π : SignedPhasePartition (2+l+n)), FieldMany π →
      ∀ (f : Shell n × Shell (2+l) → ℂ) (z : LowerClockCartesianL2 l n),
        ⇑z =ᵐ[(volume : Measure (Shell n)).prod volume]
          (fun y => signedPhaseFactor c π t (Fin.append y.2 y.1) * f y) →
        (∀ y, f y ≠ 0 → let q := Fin.append y.2 y.1
          ‖q‖ ≤ 1 ∧ (freeTotal c.hbar q).1 ≤ E) →
        (∀ y, ‖f y‖ ≤ D) → (∀ y y', ‖f y - f y'‖ ≤ L*‖y-y'‖) →
        ∃ v, ‖(Canonical.LowerClock.cut x B N).adjoint
          ((lowerClock_rawColumn ϑ l n a j).adjoint z) - v‖ ≤ C*D*ε ∧
          LateManyWave x J t E D (C*(D+L)/ε^4) v := by
  let s := 2+l+n
  obtain ⟨A, hA, hSmall⟩ := late_mass_small_leg s
  obtain ⟨C₀, hC₀, hReturn⟩ := late_many_return c l n
  let V := (s : ℝ)*A
  have hV : 0 ≤ V := mul_nonneg (Nat.cast_nonneg _) hA
  let C₁ := Real.sqrt V
  let C := max C₁ (6*C₀)
  have hC : 0 ≤ C := (Real.sqrt_nonneg V).trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro x ϑ a j t E ε D L B N J hε hD hL hEB hCap hN hJ π hπ f z hz hSupport hSize hLip
  let Y := Shell n × Shell (2+l)
  let μ : Measure Y := (volume : Measure (Shell n)).prod volume
  let Q (y : Y) : Shell s := Fin.append y.2 y.1
  have hQ : MeasurePreserving Q μ volume := append_swap_volume_preserving (2+l) n
  let δ := ε^2/2
  have hε₂ : ε^2 ∈ Ioc (0 : ℝ) 1 := ⟨pow_pos hε.1 2, pow_le_one₀ hε.1.le hε.2⟩
  have hδ : δ ∈ Ioc (0 : ℝ) 1 := ⟨by positivity [hε.1], by dsimp only [δ]; linarith [hε₂.2]⟩
  let K := 2/ε^2
  have hK : 0 ≤ K := by positivity
  have hRampScale : K*(ε^2-δ) = 1 := by
    dsimp only [K, δ]
    field_simp [hε.1.ne']
    ring
  have hs : (Finset.univ : Finset (Fin s)).Nonempty :=
    ⟨⟨0, by dsimp only [s]; omega⟩, Finset.mem_univ _⟩
  let R (y : Y) := Finset.univ.inf' hs (fun i => ‖Q y i‖)
  have hRle (y : Y) (i : Fin s) : R y ≤ ‖Q y i‖ := Finset.inf'_le _ (Finset.mem_univ i)
  have hRmin (y : Y) : ∃ i : Fin s, R y = ‖Q y i‖ := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hs (fun i => ‖Q y i‖)
    exact ⟨i, hi⟩
  have hLeg (y y' : Y) (i : Fin s) : ‖Q y i - Q y' i‖ ≤ ‖y-y'‖ := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simpa only [Q, Fin.append_left, Pi.sub_apply] using
        (norm_le_pi_norm (y.2-y'.2) k).trans (norm_snd_le (y-y' : Shell n × Shell (2+l)))
    · simpa only [Q, Fin.append_right, Pi.sub_apply] using
        (norm_le_pi_norm (y.1-y'.1) k).trans (norm_fst_le (y-y' : Shell n × Shell (2+l)))
  have hRdiff (y y' : Y) : R y - R y' ≤ ‖y-y'‖ := by
    obtain ⟨i, hi⟩ := hRmin y'
    exact (sub_le_sub_right (hRle y i) _).trans
      (hi ▸ (norm_sub_norm_le (Q y i) (Q y' i)).trans (hLeg y y' i))
  have hRabs (y y' : Y) : |R y - R y'| ≤ ‖y-y'‖ := by
    apply abs_sub_le_iff.mpr
    exact ⟨hRdiff y y', (hRdiff y' y).trans_eq (norm_sub_rev y' y)⟩
  let χ (y : Y) := min (max (K*(R y-δ)) 0) 1
  have hχLip : LipschitzWith ⟨K,hK⟩ χ := by
    have hAffine : LipschitzWith ⟨K,hK⟩ (fun y : Y => K*(R y-δ)) := by
      apply LipschitzWith.of_dist_le_mul
      intro y y'
      rw [Real.dist_eq, dist_eq_norm, show K*(R y-δ)-K*(R y'-δ) = K*(R y-R y') by ring,
        abs_mul, abs_of_nonneg hK]
      exact mul_le_mul_of_nonneg_left (hRabs y y') hK
    exact (hAffine.max_const 0).min_const 1
  have hχ (y : Y) : 0 ≤ χ y ∧ χ y ≤ 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hχZero (y : Y) (hy : R y ≤ δ) : χ y = 0 := by
    dsimp only [χ]
    rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hK (sub_nonpos.mpr hy)),
      min_eq_left zero_le_one]
  have hχOne (y : Y) (hy : ε^2 ≤ R y) : χ y = 1 := by
    have h : 1 ≤ K*(R y-δ) := hRampScale ▸
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hy δ) hK)
    exact min_eq_right (h.trans (le_max_left _ _))
  let g (y : Y) := χ y • f y
  let L' := L+K*D
  have hL' : 0 ≤ L' := add_nonneg hL (mul_nonneg hK hD)
  have hGSupport (y : Y) (hy : g y ≠ 0) :
      ‖Q y‖ ≤ 1 ∧ (freeTotal c.hbar (Q y)).1 ≤ E ∧ ∀ i, δ ≤ ‖Q y i‖ := by
    have hf : f y ≠ 0 := fun h => hy (by simp [g,h])
    have hfloor : δ ≤ R y := by
      by_contra! h
      exact hy (by simp [g,hχZero y h.le])
    exact ⟨(hSupport y hf).1,(hSupport y hf).2,fun i => hfloor.trans (hRle y i)⟩
  have hGSize (y : Y) : ‖g y‖ ≤ D := by
    change ‖χ y • f y‖ ≤ D
    rw [norm_smul, Real.norm_of_nonneg (hχ y).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ y).2).trans (hSize y)
  have hGLip (y y' : Y) : ‖g y - g y'‖ ≤ L'*‖y-y'‖ := by
    have hd : |χ y-χ y'| ≤ K*‖y-y'‖ := by
      calc
        _ = dist (χ y) (χ y') := (Real.dist_eq _ _).symm
        _ ≤ K * dist y y' := hχLip.dist_le_mul y y'
        _ = _ := by rw [dist_eq_norm]
    rw [show g y-g y' = (χ y-χ y') • f y + χ y' • (f y-f y') by
      dsimp only [g]
      rw [sub_smul, smul_sub]
      abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg (hχ y').1]
    calc
      _ ≤ (K*‖y-y'‖)*D + L*‖y-y'‖ :=
        add_le_add (mul_le_mul hd (hSize y) (norm_nonneg _) (by positivity))
          ((mul_le_of_le_one_left (norm_nonneg _) (hχ y').2).trans (hLip y y'))
      _ = _ := by dsimp only [L']; ring
  let Φ (y : Y) := signedPhaseFactor c π t (Q y)
  let G (y : Y) := Φ y * g y
  have hΦ (y : Y) : ‖Φ y‖ = 1 := signedPhaseFactor_norm c π t (Q y)
  have hQc : Continuous Q := by
    apply continuous_pi
    intro i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [Q, Fin.append_left]
      exact (continuous_apply k).comp (continuous_snd : Continuous (Prod.snd : Y → Shell (2+l)))
    · simp only [Q, Fin.append_right]
      exact (continuous_apply k).comp (continuous_fst : Continuous (Prod.fst : Y → Shell n))
  have hΦc : Continuous Φ := by
    have hm := (signedPhaseEnergy_continuous c π).comp hQc
    unfold Φ signedPhaseFactor cis
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul hm)))
  have hGc : Continuous G := by
    have hg : LipschitzWith ⟨L',hL'⟩ g := by
      apply LipschitzWith.of_dist_le_mul
      intro y y'
      rw [dist_eq_norm, dist_eq_norm]
      exact hGLip y y'
    exact hΦc.mul hg.continuous
  have hMem : MemLp G 2 μ := by
    change MemLp G 2 ((volume : Measure (Shell n)).prod volume)
    exact hGc.memLp_of_hasCompactSupport
      (late_row_compact fun y hy => (hGSupport y (right_ne_zero_of_mul hy)).1)
  let Strip (i : Fin s) : Set (Shell s) := {q | ‖q‖ ≤ 1 ∧ ‖q i‖ ≤ ε^2}
  let S := Q ⁻¹' ⋃ i, Strip i
  have hStrips : MeasurableSet (⋃ i, Strip i) := by
    apply MeasurableSet.iUnion
    intro i
    exact (measurableSet_le measurable_norm measurable_const).inter
      (measurableSet_le (measurable_norm.comp (measurable_pi_apply i)) measurable_const)
  have hSm : MeasurableSet S := hQ.measurable hStrips
  have hVol : μ S ≤ ENNReal.ofReal (V*ε^2) := by
    rw [show μ S = (volume : Measure (Shell s)) (⋃ i, Strip i) from
      hQ.measure_preimage hStrips.nullMeasurableSet]
    calc
      _ ≤ ∑' i, (volume : Measure (Shell s)) (Strip i) := measure_iUnion_le _
      _ ≤ ∑' _ : Fin s, ENNReal.ofReal (A * ε^2) :=
        ENNReal.tsum_le_tsum fun i => hSmall i _ hε₂
      _ = _ := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_assoc]
  have hPoint (y : Y) : ‖Φ y * f y - G y‖ ≤ D := by
    change ‖Φ y * f y - Φ y * g y‖ ≤ D
    rw [← mul_sub, norm_mul, hΦ, one_mul, show f y-g y = (1-χ y) • f y by
      change f y - χ y • f y = _
      rw [sub_smul, one_smul], norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hχ y).2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hχ y).1)).trans (hSize y)
  have hErr : (∫⁻ y, ENNReal.ofReal (‖Φ y * f y-G y‖^2) ∂μ) ≤
      ENNReal.ofReal ((C₁*D*ε)^2) := by
    calc
      _ ≤ ∫⁻ y, S.indicator (fun _ => ENNReal.ofReal (D^2)) y ∂μ := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ S
        · rw [indicator_of_mem hy]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hPoint y) 2)
        rw [indicator_of_notMem hy]
        by_cases hf : f y = 0
        · simp [G,g,hf]
        obtain ⟨i, hi⟩ := hRmin y
        have hfloor : ε^2 ≤ R y := by
          by_contra! h
          exact hy (mem_iUnion.mpr ⟨i,(hSupport y hf).1,(hi ▸ h).le⟩)
        simp [G,g,hχOne y hfloor]
      _ = ENNReal.ofReal (D^2) * μ S := lintegral_indicator_const hSm _
      _ ≤ ENNReal.ofReal (D^2) * ENNReal.ofReal (V*ε^2) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        rw [show (C₁*D*ε)^2 = C₁^2*(D^2*ε^2) by ring, Real.sq_sqrt hV]
        ring
  let A₀ := lowerClock_rawColumn (x := x) ϑ l n a j
  have hA₀ : ‖A₀.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
      simpa only [one_mul] using lateRawColumn_le ϑ l n a j u
  have hw := hReturn (x := x) ϑ a j hδ hD hL' hEB hCap hN hJ π hπ g (hMem.toLp G)
    hMem.coeFn_toLp hGSupport hGSize hGLip
  have hPrice : C₀*(D+L')/δ ≤ C*(D+L)/ε^4 := by
    have hLprice : (D+L')*ε^2 ≤ 3*(D+L) := by
      calc
        _ = (D+L)*ε^2 + 2*D := by
          dsimp only [L', K]
          field_simp [hε.1.ne']
          ring
        _ ≤ D+L + 2*D :=
          add_le_add (mul_le_of_le_one_right (add_nonneg hD hL) hε₂.2) le_rfl
        _ ≤ _ := by linarith
    calc
      _ = (2*C₀*((D+L')*ε^2))/ε^4 := by
        dsimp only [δ]
        field_simp [hε.1.ne']
      _ ≤ ((6*C₀)*(D+L))/ε^4 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (mul_le_mul_of_nonneg_left hLprice (mul_nonneg (by norm_num) hC₀)).trans_eq (by ring)
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hD hL)) (by positivity)
  refine ⟨_, ?_, hw.mono le_rfl le_rfl hPrice⟩
  rw [← map_sub, ← map_sub, lowerClock_cut_adjoint]
  refine (lowerClock_cut_contract _ _ _).trans ((A₀.adjoint.le_opNorm _).trans ?_)
  exact (mul_le_of_le_one_left (norm_nonneg _) hA₀).trans
    ((late_row_error hz hMem (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hD) hε.1.le) hErr).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hD) hε.1.le))

end QG.Scalar.Scattering
