import QG.Scalar.Scattering.Reserves.ReserveScalarVectors

/-! Concrete screened and symmetric vectors in a reserve with a spatial and rest-shape patch.
The transverse spatial indicator gives exact support on the lab momentum. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellReserve Canonical.LogMass Canonical.RadialDelay

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n : ℕ}

open private reserveScalarSpin reserveScalarColumn reserveScalarColumn_screen
  reserveScalarColumn_transport reserveScalarColumn_perm from QG.Scalar.Scattering.Reserves.ReserveScalarVectors

open private restShape_perm from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct

private def reservePatchData (p : Profile c M ϑ j) (A : Set Space3) (U : Set (Shell (2+n)))
    (z : OccupationLogMassSpace n) : Spins (2+n) → ℂ :=
  reserveScalarColumn (if z.1.1 ∈ A ∧ z.1.2 ∈ U then (p.value z.1.1 z.2 : ℂ) else 0)

private theorem reservePatchData_measurable (p : Profile c M ϑ j) {A : Set Space3} {U : Set (Shell (2+n))}
    (hA : MeasurableSet A) (hU : MeasurableSet U) (i : Spins (2+n)) :
    Measurable (fun z : OccupationLogMassSpace n => reservePatchData p A U z i) := by
  by_cases hi : i = reserveScalarSpin (2+n)
  · simp only [reservePatchData, reserveScalarColumn, ite_eq_left hi]
    exact (Complex.continuous_ofReal.measurable.comp
      (p.measurable.comp (measurable_fst.fst.prodMk measurable_snd))).ite
      ((measurable_fst.fst hA).inter (measurable_fst.snd hU)) measurable_const
  · simpa only [reservePatchData, reserveScalarColumn, ite_eq_right hi] using
      (measurable_const : Measurable (fun _ : OccupationLogMassSpace n => (0 : ℂ)))

private def reservePatchWave (p : Profile c M ϑ j) (A : Set Space3) (U : Set (Shell (2+n))) : Sector (2+n) :=
  cartesian c (occupationRadialReturn ϑ (reservePatchData p A U))

private theorem reservePatchWave_sq (p : Profile c M ϑ j) {A : Set Space3} {U : Set (Shell (2+n))}
    (hA : MeasurableSet A) (hU : MeasurableSet U) (he : A ⊆ {P | eligible c M j P}) :
    (∫⁻ k, ENNReal.ofReal (∑ i, ‖reservePatchWave (n := n) p A U k i‖^2)) =
      (volume : Measure Space3) A * (occupationRestMeasure n) U := by
  rw [reservePatchWave, lintegral_occupationRadialReturn_cartesian_norm_sq c ϑ n
    (reservePatchData_measurable p hA hU) (ae_of_all _ fun z => reserveScalarColumn_screen z.1.2 _)]
  let G (z : OccupationLogMassSpace n) :=
    ENNReal.ofReal (∑ i : Spins (2+n), ‖reservePatchData p A U z i‖ ^ 2)
  have hG : Measurable G := (Finset.measurable_sum _ fun i _ =>
    (reservePatchData_measurable p hA hU i).norm.pow_const 2).ennreal_ofReal
  have h (z : Space3 × Shell (2+n)) :
      (∫⁻ y : ℝ, G (z,y)) = A.indicator 1 z.1 * U.indicator 1 z.2 := by
    have hsingle (y : ℝ) : (∑ i : Spins (2+n), ‖reservePatchData p A U (z,y) i‖^2) =
        ‖(if z.1 ∈ A ∧ z.2 ∈ U then (p.value z.1 y : ℂ) else 0)‖^2 := by
      rw [Finset.sum_eq_single (reserveScalarSpin (2+n))]
      · simp [reservePatchData, reserveScalarColumn]
      · intro i _ hi
        simp [reservePatchData, reserveScalarColumn, hi]
      · simp
    simp_rw [G, hsingle]
    by_cases hz : z.1 ∈ A ∧ z.2 ∈ U
    · simp only [ite_eq_left hz, indicator_of_mem hz.1, indicator_of_mem hz.2, Pi.one_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_one]
      have hJ := ((p.normalized z.1 (he hz.1)).1.integrable_norm_pow (by decide))
      have hm : Integrable (fun y => p.value z.1 y ^ 2) volume := by
        simpa only [Real.norm_eq_abs, sq_abs] using hJ
      rw [← ofReal_integral_eq_lintegral_ofReal hm (ae_of_all _ fun y => sq_nonneg _),
        (p.normalized z.1 (he hz.1)).2, ENNReal.ofReal_one]
    · by_cases hza : z.1 ∈ A
      · have hzu : z.2 ∉ U := fun hu => hz ⟨hza, hu⟩
        simp [hza, hzu]
      · simp [hza]
  unfold occupationLogMassProduct
  rw [lintegral_prod _ hG.aemeasurable]
  simp_rw [h]
  rw [lintegral_prod_mul (measurable_one.indicator hA).aemeasurable (measurable_one.indicator hU).aemeasurable,
    lintegral_indicator_one hA, lintegral_indicator_one hU]

private theorem reservePatchWave_valid (p : Profile c M ϑ j) {A : Set Space3} {U : Set (Shell (2+n))}
    (hA : MeasurableSet A) (hU : MeasurableSet U) (he : A ⊆ {P | eligible c M j P}) (hfin : volume A < ⊤)
    (hperm : ∀ (σ : Equiv.Perm (Fin (2+n))) q, q ∘ σ ∈ U ↔ q ∈ U) :
    SymmetricSector (reservePatchWave (n := n) p A U) := by
  have hMeas (i : Spins (2+n)) :=
    measurable_cartesian_component c (measurable_occupationRadialReturn ϑ
      (reservePatchData_measurable p hA hU) i)
  refine ⟨fun i => ?_, fun σ => Eventually.of_forall fun k i => ?_,
    Eventually.of_forall fun k i l => ?_⟩
  · apply (memLp_two_iff_integrable_sq_norm (hMeas i).aestronglyMeasurable).mpr
    refine ⟨((hMeas i).norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simp only [Real.enorm_eq_ofReal (sq_nonneg _)]
    calc
      _ ≤ ∫⁻ k, ENNReal.ofReal (∑ i, ‖reservePatchWave (n := n) p A U k i‖^2) :=
        lintegral_mono fun k => ENNReal.ofReal_le_ofReal
          (Finset.single_le_sum (f := fun i => ‖reservePatchWave (n := n) p A U k i‖^2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ i))
      _ < ⊤ := (reservePatchWave_sq (n := n) p hA hU he).trans_lt
        (ENNReal.mul_lt_top hfin (measure_lt_top _ _))
  · have ha : c.hbar • (k ∘ σ) = (c.hbar • k) ∘ σ := rfl
    have hj : jac c ((c.hbar • k) ∘ σ) = jac c (c.hbar • k) := by
      unfold jac
      exact Equiv.prod_comp σ (fun l : Fin (2+n) =>
        Real.sqrt ((2 * Real.pi)^3 * 2 * ‖(c.hbar • k) l‖ / c.hbar^3))
    simp only [reservePatchWave, cartesian, occupationRadialReturn, radialReconstruct,
      reservePatchData, reserveScalarColumn_transport, occupationLogMassCoordinates, ha, hj,
      total_perm, reserveScalarColumn_perm, restShape_perm, hperm]
    rfl
  · have hz (b d : Fin 3) : reservePatchWave (n := n) p A U k (Function.update i l (tt b d)) = 0 := by
      have hne : Function.update i l (tt b d) ≠ reserveScalarSpin (2+n) := by
        intro h
        have h' := congrFun h l
        simp only [Function.update_self, reserveScalarSpin] at h'
        cases h'
      simp [reservePatchWave, cartesian, occupationRadialReturn, radialReconstruct,
        reservePatchData, reserveScalarColumn_transport, reserveScalarColumn, hne]
    simp [Screen, hz]

/-- Each finite-volume spatial set in an eligible fibre gives an actual
single-occupation Fock vector in the profile range. -/
theorem exists_reservePatchVector (x : Realized c) (p : Profile c M ϑ j)
    {shapes : Space3 → Set (Shell (2+n))} {A : Set Space3} {U : Set (Shell (2+n))}
    (hA : MeasurableSet A) (hU : MeasurableSet U) (he : A ⊆ {P | eligible c M j P})
    (hfin : volume A < ⊤) (hperm : ∀ (σ : Equiv.Perm (Fin (2+n))) q, q ∘ σ ∈ U ↔ q ∈ U)
    (hsh : ∀ P ∈ A, unitShapes (2+n) ∩ U ⊆ shapes P) :
    ∃ v : x.H.E,
      tensorRange x p shapes v ∧
      x.F.wave (2+n) v =ᵐ[volume] reservePatchWave (n := n) p A U ∧
      ‖v‖^2 = ((volume : Measure Space3) A * occupationRestMeasure n U).toReal := by
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hW := reservePatchWave_valid (n := n) p hA hU he hfin hperm
  obtain ⟨v, hv, hvo⟩ := Fields.single_sector S hW
  refine ⟨v, ⟨hvo, ?_⟩, hv, ?_⟩
  · let s (P : Space3) (q : Shell (2+n)) : Spins (2+n) → ℂ :=
      reserveScalarColumn (if P ∈ A ∧ q ∈ unitShapes (2+n) ∩ U then 1 else 0)
    refine ⟨s, fun P q hq => ?_, hv.trans ?_⟩
    · funext i
      have hmiss : ¬ (P ∈ A ∧ q ∈ unitShapes (2+n) ∩ U) := fun h => hq (hsh P h.1 h.2)
      simp only [s, ite_eq_right hmiss, reserveScalarColumn, ite_self, Pi.zero_apply]
    · have ha := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (2+n)))
          c.quantum.ne').ae (ae_shell_massShell c (by omega : 2 ≤ 2+n))
      filter_upwards [ha] with k hk
      have hu : restShape (c.hbar • k) ∈ unitShapes (2+n) :=
        ⟨restShape_leg_ne_zero hk, total_restShape (c.hbar • k) (future_total_of_massShell hk)⟩
      funext i
      simp only [reservePatchWave, cartesian, occupationRadialReturn, radialReconstruct,
        transportedProfile, ite_eq_left hk, reservePatchData, occupationLogMassCoordinates,
        reserveScalarColumn_transport, s, mem_inter_iff, hu, true_and]
      by_cases hP : (total (c.hbar • k)).2 ∈ A ∧ restShape (c.hbar • k) ∈ U <;> by_cases hi : i = reserveScalarSpin (2+n) <;>
        simp [reserveScalarColumn, hP, hi]
  · have h := reservePatchWave_sq (n := n) p hA hU he
    rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_finsetSum _ (fun i _ => (hW.1 i).integrable_norm_pow (by decide)))
        (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), Fields.sector_only_pairing S hvo v,
      Boson.sectorInner_congr hv hv]
    change (sectorInner (reservePatchWave (n := n) p A U) (reservePatchWave p A U)).re = _
    rw [sectorInner_diag_re, ← h, ENNReal.toReal_ofReal]
    exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem reservePatchWave_zero {A : Set Space3} {U : Set (Shell (2+n))}
    (p : Profile c M ϑ j) (k : Shell (2+n)) (hk : (total (c.hbar • k)).2 ∉ A) :
    reservePatchWave p A U k = 0 := by
  funext i
  simp [reservePatchWave, cartesian, occupationRadialReturn, radialReconstruct,
    reservePatchData, occupationLogMassCoordinates, reserveScalarColumn_transport, reserveScalarColumn, hk]

/-- Disjoint spatial supports give orthogonal vectors in the physical one-occupation range. -/
theorem reservePatch_orthogonal {x : Realized c} {A B : Set Space3}
    {U V : Set (Shell (2+n))} {v w : x.H.E} (p : Profile c M ϑ j) (hAB : Disjoint A B)
    (hv : x.F.wave (2+n) v =ᵐ[volume] reservePatchWave p A U)
    (hw : x.F.wave (2+n) w =ᵐ[volume] reservePatchWave p B V)
    (hw0 : ∀ l, l ≠ 2+n → x.F.wave l w =ᵐ[volume] 0) : ⟪v,w⟫_ℂ = 0 := by
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  rw [Fields.sector_only_pairing S hw0 v, Boson.sectorInner_congr hv hw, sectorInner,
    ← integral_zero (Shell (2+n)) ℂ]
  apply integral_congr_ae
  exact ae_of_all _ fun k => Finset.sum_eq_zero fun i _ => by
    by_cases hk : (total (c.hbar • k)).2 ∈ A
    · rw [reservePatchWave_zero p k (fun hb => Set.disjoint_left.mp hAB hk hb), Pi.zero_apply, mul_zero]
    · rw [reservePatchWave_zero p k hk, Pi.zero_apply, map_zero, zero_mul]

end QG.Scalar.Scattering
