import QG.Scalar.Scattering.Delay.FieldRestReturn

/-! Forward Cartesian limits for operators acting on the screened rest columns. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

open private RestBase spectatorRestVolume from QG.Scalar.Scattering.Radial.RadialSpectator
open private LowerClockRestColumn lowerClock_screenedColumns
  from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private lowerClock_cartesianRow from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_restPhase lowerClock_screenedConjugate
  from QG.Scalar.Scattering.LowerClock.LowerClockRestConjugate
open private fieldRestPhase_ae from QG.Scalar.Scattering.Delay.FieldRestReturn
open private phaseProduct from QG.Scalar.Scattering.Radial.RadialNonstationary

/-- The zero-time screened conjugate applies the fixed-width transform
to every spin coordinate. -/
theorem fieldRestConjugate_zero (c : Constants) (ϑ : Cutoff) (w : ℝ) (m n : ℕ)
    (v : lowerClock_screenedColumns m n) (i : Spins (2+m)) :
    (lowerClock_screenedConjugate c ϑ w m n 0 v).val i =
      fieldRestWidth ϑ (some w) m n (v.val i) := by
  let U := lowerClock_restPhase ϑ m n 0
  let T := fieldRestWidth ϑ (some w) m n
  have hU (a : Lp ℂ 2 (spectatorRestVolume m n)) : U a = a := by
    apply Lp.ext
    let h := (measurable_fst.comp measurable_snd :
      Measurable (fun b : Shell n × RestBase m => b.2.1))
    refine (productRadialPhase_ae ϑ h 0 a).trans ?_
    exact Eventually.of_forall fun z => by
      simp [productRadialPhaseFactor, cis]
      rfl
  have hUs (a : Lp ℂ 2 (spectatorRestVolume m n)) : U.symm a = a := by
    simpa only [hU] using U.symm_apply_apply a
  change (lowerClock_restPhase ϑ m n (0 / c.hbar)).symm
    (T (lowerClock_restPhase ϑ m n (0 / c.hbar) (v.val i))) = T (v.val i)
  rw [zero_div]
  change U.symm (T (U (v.val i))) = T (v.val i)
  rw [hU, hUs]

private theorem fieldRestPhase_neg_right_inverse (c : Constants) (ϑ : Cutoff) {m n : ℕ}
    (π : SignedPhasePartition (2+m+n)) (t : ℝ) (u : Lp ℂ 2 (spectatorRestVolume m n)) :
    fieldRestPhase c ϑ π t (fieldRestPhase c ϑ π (-t) u) = u := by
  have hfactor (q : Shell (2+m+n)) :
      signedPhaseFactor c π t q * signedPhaseFactor c π (-t) q = 1 := by
    have harg : -(t / c.hbar) * signedPhaseEnergy c π q +
        -((-t) / c.hbar) * signedPhaseEnergy c π q = 0 := by
      rw [neg_div]
      ring
    rw [signedPhaseFactor, signedPhaseFactor, ← phaseProduct, harg]
    simp [cis]
  apply Lp.ext
  filter_upwards [fieldRestPhase_ae c ϑ π t (fieldRestPhase c ϑ π (-t) u),
    fieldRestPhase_ae c ϑ π (-t) u] with z hz hneg
  rw [hz, hneg, ← mul_assoc, hfactor, one_mul]

/-- A coordinatewise rest-phase limit yields a norm limit after Cartesian
return and removal of the slot phase. -/
theorem fieldRestForward (c : Constants) (ϑ : Cutoff) {m n : ℕ} (i : Spins (2+m))
    (π : SignedPhasePartition (2+m+n)) (out : Bool)
    (D : lowerClock_screenedColumns m n →L[ℂ] lowerClock_screenedColumns m n)
    (T : Lp ℂ 2 (spectatorRestVolume m n) →L[ℂ] Lp ℂ 2 (spectatorRestVolume m n))
    (hD : ∀ v j, (D v).val j = T (v.val j))
    (hT : ∀ u, ∃ v, Tendsto (fun t =>
      T (fieldRestPhase c ϑ π t u) - fieldRestPhase c ϑ π t v) (times out) (𝓝 0))
    (u : lowerClock_screenedColumns m n) :
    ∃ v, Tendsto (fun t => lowerClock_cartesianRow c ϑ m n i (D (fieldRestModulate c ϑ π t u)) -
      fieldSlotPhase c π t v) (times out) (𝓝 0) := by
  let U (t : ℝ) := fieldRestPhase c ϑ π t
  let S (t : ℝ) := fieldSlotPhase c π t
  let R := lowerClock_cartesianRow c ϑ m n i
  let a (t : ℝ) := fieldRestModulate c ϑ π (-t) (D (fieldRestModulate c ϑ π t u))
  have : (times out).NeBot := by
    cases out
    · exact atBot_neBot
    · exact atTop_neBot
  choose L hL using fun j : Spins (2+m) => hT (u.val j)
  have hcoord (j : Spins (2+m)) :
      Tendsto (fun t => (a t).val j) (times out) (𝓝 (L j)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine (tendsto_zero_iff_norm_tendsto_zero.mp (hL j)).congr fun t => ?_
    change ‖T (U t (u.val j)) - U t (L j)‖ =
      dist (U (-t) ((D (fieldRestModulate c ϑ π t u)).val j)) (L j)
    rw [hD, ← (U t).isometry.dist_eq, fieldRestPhase_neg_right_inverse, dist_eq_norm]
    rfl
  have hcols : Tendsto (fun t => (a t).val) (times out) (𝓝 L) := tendsto_pi_nhds.mpr hcoord
  have hca : Cauchy (Filter.map a (times out)) := by
    have hi : IsUniformInducing (Subtype.val : lowerClock_screenedColumns m n → LowerClockRestColumn m n) :=
      isUniformEmbedding_subtype_val.isUniformInducing
    apply hi.cauchy_map_iff.mp
    rw [Filter.map_map]
    exact hcols.cauchy_map
  have hcR : Cauchy (Filter.map (fun t => R (a t)) (times out)) := by
    have h := hca.map R.uniformContinuous
    rw [Filter.map_map] at h
    exact h
  obtain ⟨v, hv⟩ := cauchy_map_iff_exists_tendsto.mp hcR
  have hback (t : ℝ) : fieldRestModulate c ϑ π t (a t) = D (fieldRestModulate c ϑ π t u) := by
    apply Subtype.ext
    funext j
    exact fieldRestPhase_neg_right_inverse c ϑ π t ((D (fieldRestModulate c ϑ π t u)).val j)
  have hs (t : ℝ) : R (D (fieldRestModulate c ϑ π t u)) = S t (R (a t)) :=
    (congrArg R (hback t).symm).trans (fieldRestReturn c ϑ i π t (a t))
  refine ⟨v, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  refine (tendsto_iff_dist_tendsto_zero.mp hv).congr fun t => ?_
  change dist (R (a t)) v = ‖R (D (fieldRestModulate c ϑ π t u)) - S t v‖
  rw [hs t, ← dist_eq_norm, (S t).isometry.dist_eq]

end QG.Scalar.Scattering
