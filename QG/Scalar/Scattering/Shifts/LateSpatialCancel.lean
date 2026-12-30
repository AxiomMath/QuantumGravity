import QG.Scalar.Scattering.LateTime.Groups.LateGroupCross

/-! Oscillatory cancellation in one coordinate of a Cartesian shell. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering

open ScalarModel

private theorem lateSpatial_slice :
    ∃ C ≥ (0 : ℝ), ∀ {t η D L : ℝ}, η ∈ Ioc (0 : ℝ) 1 → 1 ≤ |t| *η^6 →
      0 ≤ D → 0 ≤ L → L ≤ D*(|t| *η^3) → ∀ (q : Space3 × Space3) (f : Space3 → ℂ),
        Measurable f → (∀ y, ‖f y‖ ≤ D) → (∀ y z, ‖f y - f z‖ ≤ L*‖y-z‖) →
        (∀ y, 1 < ‖y‖ → f y = 0) → (∀ y, f y ≠ 0 → ‖q.1+y‖ ≤ 1) →
        ‖∫ y, cis (-t*(‖q.1+y‖+‖q.2+y‖)) * f y‖ ≤ C*D*η := by
  obtain ⟨A, hA, hBad⟩ := late_velocity_pair
  let V := (volume : Measure Space3).real (Metric.closedBall 0 2)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨2*(3*V+A), by positivity, ?_⟩
  intro t η D L hη ht hD hL hbudget q f hf hb hl hs hq
  by_cases hz : ∀ y, f y = 0
  · simp only [hz, mul_zero, integral_zero, norm_zero]
    positivity [hη.1]
  obtain ⟨y, hne⟩ := not_forall.mp hz
  have hq₁ : ‖q.1‖ ≤ 2 := by
    have h₁ := hq y hne
    have h₂ : ‖y‖ ≤ 1 := le_of_not_gt fun h => hne (hs _ h)
    simpa only [add_sub_cancel_right] using
      (norm_sub_le (q.1+y) y).trans (by linarith only [h₁, h₂] : ‖q.1+y‖ + ‖y‖ ≤ 2)
  have ht₀ : 0 < |t| := pos_of_mul_pos_left (zero_lt_one.trans_le ht) (by positivity)
  have hmod : L * (1 / (|-t| *η^2)) ≤ D*η := by
    rw [abs_neg, mul_one_div, div_le_iff₀ (by positivity [hη.1] : 0 < |t| *η^2)]
    exact hbudget.trans_eq (by ring)
  have hu (y v : Space3) (hv : ‖v‖ ≤ 1 / (|-t| *η^2)) : ‖f (y+v)-f y‖ ≤ D*η := by
    refine (hl _ _).trans ?_
    rw [add_sub_cancel_left]
    exact (mul_le_mul_of_nonneg_left hv hL).trans hmod
  have ht' : 1 ≤ |-t| *η^6 := by rwa [abs_neg]
  have hrel := late_relative_bound hf hη ht' (abs_one : |(1 : ℝ)| = 1) hD hb hs hu q
  calc
    _ ≤ 2*D*(3*V*η + (volume : Measure Space3).real (lateVelocityBad η 1 q)) := by
      simpa only [one_mul] using hrel
    _ ≤ 2*D*(3*V*η + A*η) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (hBad η hη q hq₁) _) (by positivity)
    _ = _ := by ring

/-- A unit-modulus phase with two shifted lengths in one coordinate gains
`η` upon integration over the shell. The constant depends only on the
occupation, and the Lipschitz budget is measured relative to the date. -/
theorem late_spatial_cancel (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {t η D L : ℝ}, η ∈ Ioc (0 : ℝ) 1 → 1 ≤ |t| *η^6 →
      0 ≤ D → 0 ≤ L → L ≤ D*(|t| *η^3) → ∀ (i : Fin m) (G F : Shell m → ℂ),
        Measurable G → (∀ x, ‖G x‖ = 1) → (∀ x, ‖F x‖ ≤ D) →
        (∀ x y, ‖F x - F y‖ ≤ L*‖x-y‖) → (∀ x, 1 < ‖x‖ → F x = 0) →
        (∀ k, ∃ (q : Space3 × Space3) (d : ℝ), ∀ y : Space3,
          let v := Function.update k i y
          (F v ≠ 0 → ‖q.1+y‖ ≤ 1) ∧
            G v = cis (-t*d)*cis (-t*(‖q.1+y‖+‖q.2+y‖))) →
        ‖∫ x, G x * F x‖ ≤ C*D*η := by
  cases m with
  | zero =>
      refine ⟨0, le_rfl, ?_⟩
      intro t η D L hη ht hD hL hbudget i
      exact Fin.elim0 i
  | succ n =>
      obtain ⟨A, hA, hSlice⟩ := lateSpatial_slice
      let B := Metric.closedBall (0 : Shell n) 1
      let ν : Measure (Shell n) := volume
      refine ⟨A*ν.real B, mul_nonneg hA ENNReal.toReal_nonneg, ?_⟩
      intro t η D L hη ht hD hL hbudget i G F hG hGn hFsize hFlip hFout hphase
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Space3) i).symm
      have he : MeasurePreserving e ((volume : Measure Space3).prod ν) volume :=
        (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Space3) i).symm _
      have heDef (y : Space3) (u : Shell n) : e (y,u) = i.insertNth y u := rfl
      have hFmeas : Measurable F := by
        have hLip : LipschitzWith ⟨L, hL⟩ F :=
          LipschitzWith.of_dist_le_mul fun x y => by
            rw [dist_eq_norm, dist_eq_norm]
            exact hFlip x y
        exact hLip.continuous.measurable
      let J (x : Shell (n+1)) := G x * F x
      have hJ : Integrable J volume := by
        let U := Metric.closedBall (0 : Shell (n+1)) 1
        have hU : Integrable (U.indicator (fun _ => D)) volume :=
          (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
        refine hU.mono' (hG.mul hFmeas).aestronglyMeasurable (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ U
        · simpa only [J, norm_mul, hGn x, one_mul, indicator_of_mem hx] using hFsize x
        · have hlarge : 1 < ‖x‖ := lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h)
          simp only [J, hFout _ hlarge, mul_zero, norm_zero, indicator_of_notMem hx, le_refl]
      let R (z : Space3 × Shell n) := J (e z)
      have hR : Integrable R ((volume : Measure Space3).prod ν) :=
        (he.integrable_comp_emb e.measurableEmbedding).mpr hJ
      let S (u : Shell n) : ℂ := ∫ y : Space3, R (y,u)
      have hS (u : Shell n) : ‖S u‖ ≤ A*D*η := by
        let f (y : Space3) := F (e (y,u))
        obtain ⟨q, d, hq⟩ := hphase (e (0,u))
        have heUpdate (y : Space3) : Function.update (e (0,u)) i y = e (y,u) := by
          simp only [heDef, Fin.update_insertNth]
        simp only [heUpdate] at hq
        have hdiff (y z : Space3) : ‖e (y,u) - e (z,u)‖ ≤ ‖y-z‖ := by
          rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
          intro j
          by_cases hj : j = i
          · subst j
            simp only [Pi.sub_apply, heDef, Fin.insertNth_apply_same, le_refl]
          · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
            simp only [Pi.sub_apply, heDef, Fin.insertNth_apply_succAbove, sub_self, norm_zero,
              norm_nonneg]
        have hfs (y : Space3) (hy : 1 < ‖y‖) : f y = 0 := by
          apply hFout
          exact hy.trans_le (by simpa only [heDef, Fin.insertNth_apply_same] using
            (norm_le_pi_norm (e (y,u)) i))
        have hform (y : Space3) :
            R (y,u) = cis (-t*d) * (cis (-t*(‖q.1+y‖+‖q.2+y‖)) * f y) := by
          change G (e (y,u)) * f y = _
          rw [(hq y).2, mul_assoc]
        dsimp only [S]
        simp_rw [hform]
        rw [integral_const_mul, norm_mul, show ‖cis (-t*d)‖ = 1 from
          Complex.norm_exp_I_mul_ofReal _, one_mul]
        exact hSlice hη ht hD hL hbudget q f
          (hFmeas.comp (e.measurable.comp (measurable_id.prodMk measurable_const)))
          (fun y => hFsize _) (fun y z => (hFlip _ _).trans (mul_le_mul_of_nonneg_left (hdiff y z) hL))
          hfs (fun y => (hq y).1)
      have hSout (u : Shell n) (hu : u ∉ B) : S u = 0 := by
        have hlarge : 1 < ‖u‖ := lt_of_not_ge fun h => hu (mem_closedBall_zero_iff.mpr h)
        have hRout (y : Space3) : R (y,u) = 0 := by
          have hnorm : ‖u‖ ≤ ‖e (y,u)‖ :=
            (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => by
              simpa only [heDef, Fin.insertNth_apply_succAbove] using
                (norm_le_pi_norm (e (y,u)) (i.succAbove j))
          change G (e (y,u)) * F (e (y,u)) = 0
          rw [hFout _ (hlarge.trans_le hnorm), mul_zero]
        simp only [S, hRout, integral_zero]
      rw [← he.integral_comp' J]
      change ‖∫ z, R z ∂(volume : Measure Space3).prod ν‖ ≤ _
      rw [integral_prod_symm R hR]
      change ‖∫ u, S u ∂ν‖ ≤ _
      rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ hSout)]
      let : IsFiniteMeasure (ν.restrict B) := isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
      calc
        _ ≤ (A*D*η)*(ν.restrict B).real univ :=
          norm_integral_le_of_norm_le_const (ae_of_all _ hS)
        _ = _ := by rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]; ring

end QG.Scalar.Scattering
