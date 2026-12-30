import QG.Scalar.Scattering.LateTime.Groups.LateGroupProfile
import QG.Scalar.Scattering.LateTime.Groups.LateGroupLine

/-! Trim one labelled Cartesian profile while keeping its phase and energy cap. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

set_option synthInstance.maxHeartbeats 140000

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator
open private lintegral_lp_norm_sq from QG.Scalar.Scattering.Radial.OccupationRadialIntertwine

/-- A real cutoff in `[0,1]` changes a profile by at most its size times the
square root of the exceptional volume. The phase remains the same. -/
theorem LateGroupProfile.trim {c : Constants} {m n : ℕ} {t E D L K η : ℝ}
    {u : LowerClockCartesianL2 m n} {π : SignedPhasePartition (2+m+n)}
    {f : Shell n × Shell (2+m) → ℂ}
    (hf : LateGroupProfile c E D L f) (hD : 0 ≤ D) (hL : 0 ≤ L) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hu : ⇑u =ᵐ[(volume : Measure (Shell n)).prod volume] lateGroupTerm c π t f)
    (χ : Shell (2+m+n) → ℝ) (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hLip : ∀ x y, |χ x - χ y| ≤ K * ‖x-y‖)
    (hVol : (volume : Measure (Shell (2+m+n))) {x | ‖x‖ ≤ 1 ∧ χ x ≠ 1} ≤
      ENNReal.ofReal (η^2)) :
    ∃ (v : LowerClockCartesianL2 m n) (g : Shell n × Shell (2+m) → ℂ),
      ‖u-v‖ ≤ D * η ∧ LateGroupProfile c E D (L+D*K) g ∧
      (∀ k, g k ≠ 0 → f k ≠ 0 ∧ χ (lateGroupLabel k) ≠ 0) ∧
      ⇑v =ᵐ[(volume : Measure (Shell n)).prod volume] lateGroupTerm c π t g := by
  let X := Shell n × Shell (2+m)
  let μ : Measure X := (volume : Measure (Shell n)).prod volume
  let Q : X → Shell (2+m+n) := lateGroupLabel
  let g (k : X) := χ (Q k) • f k
  have hgSupport (k : X) (hk : g k ≠ 0) : f k ≠ 0 ∧ χ (Q k) ≠ 0 :=
    ⟨fun hz => hk (by simp [g, hz]), fun hz => hk (by simp [g, hz])⟩
  have hg : LateGroupProfile c E D (L+D*K) g := by
    refine ⟨?_, fun k hk => hf.support k (hgSupport k hk).1, ?_⟩
    · intro k
      change ‖χ (Q k) • f k‖ ≤ D
      rw [norm_smul, Real.norm_of_nonneg (hχ (Q k)).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ (Q k)).2).trans (hf.size k)
    · intro k l
      have hsec := hLip (Q k) (Q l)
      change |χ (Q k) - χ (Q l)| ≤ K * ‖lateGroupLabel k - lateGroupLabel l‖ at hsec
      rw [late_group_label_sub] at hsec
      have hd : g k - g l =
          (χ (Q k) - χ (Q l)) • f k + χ (Q l) • (f k - f l) := by
        dsimp only [g]
        rw [sub_smul, smul_sub]
        abel
      rw [hd]
      calc
        _ ≤ ‖(χ (Q k) - χ (Q l)) • f k‖ + ‖χ (Q l) • (f k - f l)‖ := norm_add_le _ _
        _ ≤ (K * ‖k-l‖) * D + L * ‖k-l‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (hχ (Q l)).1]
          exact add_le_add (mul_le_mul hsec (hf.size k) (norm_nonneg _) (by positivity))
            ((mul_le_of_le_one_left (norm_nonneg _) (hχ (Q l)).2).trans (hf.lip k l))
        _ = _ := by ring
  obtain ⟨v, hv⟩ := hg.realize (add_nonneg hL (mul_nonneg hD hK)) π t
  refine ⟨v, g, ?_, hg, hgSupport, hv⟩
  have hQ : MeasurePreserving Q μ volume := append_swap_volume_preserving (2+m) n
  have hχc : Continuous χ := by
    suffices LipschitzWith ⟨K,hK⟩ χ from this.continuous
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, dist_eq_norm]
    exact hLip x y
  let B : Set (Shell (2+m+n)) := {x | ‖x‖ ≤ 1 ∧ χ x ≠ 1}
  let S : Set X := Q ⁻¹' B
  have hB : MeasurableSet B :=
    (measurableSet_le measurable_norm measurable_const).inter
      (measurableSet_eq_fun hχc.measurable measurable_const).compl
  have hS : MeasurableSet S := hQ.measurable hB
  have hSV : μ S ≤ ENNReal.ofReal (η^2) :=
    (hQ.measure_preimage hB.nullMeasurableSet).trans_le hVol
  have hDiff (k : X) : lateGroupTerm c π t f k - lateGroupTerm c π t g k =
      signedPhaseFactor c π t (Q k) * ((1 - χ (Q k)) • f k) := by
    rw [lateGroupTerm, lateGroupTerm, ← mul_sub, sub_smul, one_smul]
  have hPoint (k : X) : ‖lateGroupTerm c π t f k - lateGroupTerm c π t g k‖ ≤ D := by
    rw [hDiff, norm_mul, signedPhaseFactor_norm, one_mul, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr (hχ (Q k)).2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hχ (Q k)).1)).trans (hf.size k)
  have hRep : ∀ᵐ k ∂μ, (u-v) k = lateGroupTerm c π t f k - lateGroupTerm c π t g k := by
    filter_upwards [Lp.coeFn_sub u v, hu, hv] with k hd huk hvk
    rw [hd, Pi.sub_apply, huk, hvk]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD hη)).mp
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  calc
    _ = ∫⁻ k, ENNReal.ofReal (‖(u-v) k‖^2) ∂μ := (lintegral_lp_norm_sq (u-v)).symm
    _ ≤ ∫⁻ k, S.indicator (fun _ => ENNReal.ofReal (D^2)) k ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hRep] with k hk
      rw [hk]
      by_cases hs : k ∈ S
      · rw [indicator_of_mem hs]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hPoint k) 2)
      · rw [indicator_of_notMem hs, hDiff]
        by_cases hfk : f k = 0
        · simp [hfk]
        have hχk : χ (Q k) = 1 := by
          by_contra hne
          apply hs
          exact ⟨(late_group_label_norm k).trans_le (hf.support k hfk).1, hne⟩
        simp [hχk]
    _ = ENNReal.ofReal (D^2) * μ S := lintegral_indicator_const hS _
    _ ≤ ENNReal.ofReal (D^2) * ENNReal.ofReal (η^2) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]

/-- Trim onto the good region with an inverse-polynomial Lipschitz cost. -/
theorem late_group_trim (c : Constants) (m n : ℕ) :
    ∃ r : ℕ, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ {t E D L : ℝ} {u : LowerClockCartesianL2 m n} {π : SignedPhasePartition (2+m+n)}
        {f : Shell n × Shell (2+m) → ℂ},
      0 ≤ D → 0 ≤ L → FieldMany π → LateGroupProfile c E D L f →
      ⇑u =ᵐ[(volume : Measure (Shell n)).prod volume] lateGroupTerm c π t f →
      ∃ (v : LowerClockCartesianL2 m n) (g : Shell n × Shell (2+m) → ℂ),
        ‖u-v‖ ≤ D*η ∧ LateGroupProfile c E D (L+D*(η^r)⁻¹) g ∧
        (∀ k, g k ≠ 0 → LateGroupGood (lateGroupActive (2+m) n) π (η^8) (lateGroupLabel k)) ∧
        ⇑v =ᵐ[(volume : Measure (Shell n)).prod volume] lateGroupTerm c π t g := by
  obtain ⟨r, hr⟩ := late_group_cut (2+m+n)
  let j : Fin (2+m) := ⟨0, by omega⟩
  have hI : (lateGroupActive (2+m) n).Nonempty :=
    ⟨j.castAdd n, Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  refine ⟨r, ?_⟩
  filter_upwards [hr, eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)]
    with η hcut hη t E D L u π f hD hL hπ hf hu
  obtain ⟨χ, hχ, hLip, hGood, hVol⟩ := hcut hπ _ hI
  have hK : 0 ≤ (η^r)⁻¹ := inv_nonneg.mpr (pow_nonneg hη.le _)
  obtain ⟨v, g, huv, hg, hs, hv⟩ := hf.trim hD hL hK hη.le hu χ hχ hLip hVol
  exact ⟨v, g, huv, hg, fun k hk => hGood _ (hs k hk).2, hv⟩

end QG.Scalar.Scattering
