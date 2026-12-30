import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicAnnularForm

/-! The annular mass on an energy-clipped pure number sector. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering

open ScalarModel Boson Removal Recognition Fields

open private regularSector_mass_sum regularSector_mass_nonneg from
  QG.Scalar.Fields.Energy.Traces.RegularSpatialPairCarrier

/-- The active annulus contains at most the input number of particles, and
the energy cutoff is contractive on that number sector. -/
theorem poleShellMass {H : Hilbert} (S : Sectors H) (ħ D : ℝ)
    {ann : Set Space3} (ha : MeasurableSet ann) (n : ℕ) (u : H.E)
    (hu : (S.fock ħ).number.P {(n : ℝ)} u = u) :
    Real.sqrt (wickVertexDyadic_annularMass S ha
      ((S.fock ħ).energy.P (Set.Iic D) u)) ≤ Real.sqrt (n : ℝ) * ‖u‖ := by
  classical
  let F := S.fock ħ
  let v := F.energy.P (Iic D) u
  have hWave (m : ℕ) (hm : m ≠ n) : S.wave m v =ᵐ[volume] 0 := by
    have hNum := F.count {(n : ℝ)} (measurableSet_singleton _) m u
    rw [hu] at hNum
    have hm' : (m : ℝ) ∉ ({(n : ℝ)} : Set ℝ) := by simpa using hm
    have hEnergy : ∀ᵐ k ∂volume, F.wave m v k =
        if (freeTotal ħ k).1 ∈ Iic D then F.wave m u k else 0 := by
      dsimp only [v]
      rw [F.totalEnergy _ measurableSet_Iic]
      exact F.particles _ (measurable_fst measurableSet_Iic) m u
    filter_upwards [hNum, hEnergy] with k hNum' hEnergy'
    change F.wave m v k = 0
    simp only [ite_eq_right hm'] at hNum'
    rw [hEnergy', hNum', ite_self]
  have hZero (m : ℕ) (hm : m ≠ n) : wickVertexDyadic_annularSectorMass S ha m v = 0 := by
    calc
      _ = ∫ _ : Modes m, (0 : ℝ) ∂dm m := by
        unfold wickVertexDyadic_annularSectorMass
        apply integral_congr_ae
        have hp := Measure.quasiMeasurePreserving_fst
          (μ := (volume : Measure (Shell m))) (ν := (Measure.count : Measure (Spins m)))
        filter_upwards [hp.ae (hWave m hm)] with x hx
        change S.wave m v x.1 = 0 at hx
        simp [hx]
      _ = 0 := integral_zero _ _
  have hSector : wickVertexDyadic_annularSectorMass S ha n v ≤
      (n : ℝ) * (sectorInner (S.wave n v) (S.wave n v)).re := by
    unfold wickVertexDyadic_annularSectorMass
    rw [← sector_integral_sq (S.valid n v), ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_)
      (((sector_memLp (S.valid n v)).integrable_norm_pow
        (by decide : (2 : ℕ) ≠ 0)).const_mul (n : ℝ)) (ae_of_all _ fun x => ?_)
    · change 0 ≤ (∑ i : Fin n, if x.1 i ∈ ann then (1 : ℝ) else 0) *
        ‖S.wave n v x.1 x.2‖ ^ 2
      exact mul_nonneg (Finset.sum_nonneg fun i _ => by split <;> norm_num) (sq_nonneg _)
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      change (∑ i : Fin n, if x.1 i ∈ ann then (1 : ℝ) else 0) ≤ (n : ℝ)
      calc
        _ ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => by split <;> norm_num
        _ = _ := by simp
  have hMass : (sectorInner (S.wave n v) (S.wave n v)).re ≤ ‖v‖ ^ 2 := by
    have hs := regularSector_mass_sum S v
    rw [← hs.tsum_eq]
    simpa only [Finset.sum_singleton] using
      hs.summable.sum_le_tsum {n} (fun m _ => regularSector_mass_nonneg (S.valid m v))
  have hv : ‖v‖ ≤ ‖u‖ :=
    (fromSpectral F.energy).toEvents.contract measurableSet_Iic u
  change Real.sqrt (wickVertexDyadic_annularMass S ha v) ≤ _
  unfold wickVertexDyadic_annularMass
  rw [tsum_eq_single n hZero]
  calc
    _ ≤ Real.sqrt ((n : ℝ) * ‖v‖ ^ 2) :=
      Real.sqrt_le_sqrt (hSector.trans (mul_le_mul_of_nonneg_left hMass (Nat.cast_nonneg n)))
    _ = Real.sqrt (n : ℝ) * ‖v‖ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)

end QG.Scalar.Scattering
