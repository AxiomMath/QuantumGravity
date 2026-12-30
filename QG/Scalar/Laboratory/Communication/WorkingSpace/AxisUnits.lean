import QG.Scalar.Laboratory.Communication.WorkingSpace.AxisPlane
import QG.Scalar.Laboratory.Communication.WorkingSpace.LevelUnitPrice
import QG.Scalar.Laboratory.Communication.WorkingSpace.OccupationSeries

/-! Elementary prices on the original occupation columns from prices on
the corresponding single-axis Weyl amplitudes. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Approximation Oscillator Fields Canonical.InstalledSupply

/-- The exponent and prefactor come from the number of actual axes in the
supplied occupation decomposition. -/
theorem axisOccupation_unitPrices (d : ℕ) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]
      (E : Spectrum x.H), E.nonnegative → ∀ (m : ℕ) (C : ℝ), 1 ≤ C →
      ∀ (W : Amp → Unitary x.H x.H) (Φ : Amp → Spectrum x.H),
        (∀ f, Amplitude f → Stone (Φ f) fun t => W (t • f)) →
        (∀ {n : ℕ} {q p : Fin n → Amp}, Shift q p →
          ∃ A : PlaneAction x.H n, ∀ z, A.W z = W (planeAmp q p z)) →
        ∀ {q p : ι → Amp}, Shift q p → ∀ (D : Columns x.H (ι → ℕ)),
          (∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Φ (q i)) (Φ (p i)) i) →
          (∀ (i : ι) (z : PhaseSpace 1), RowPrice E m m (C * (1 + ‖z‖) ^ d)
            (unitaryOp (W (planeAmp (fun _ : Fin 1 => q i) (fun _ : Fin 1 => p i) z)))) →
          OccupationSeries.UnitPrices E D m ((d + 1) * Fintype.card ι) ((G * C) ^ (3 * Fintype.card ι)) := by
  obtain ⟨G, hG, hMatrixPrice⟩ := levelMatrixUnit_rowPrice d
  refine ⟨G, hG, ?_⟩
  intro c x ι _ E hE m C hC W Φ hStone hPlane q p hShift D hD hW
  obtain ⟨f, hf⟩ := dense_axes
  let B := splitResolution f hf 1 0
  let U : (oscillatorSpace 1).E ≃ₗᵢ[ℂ] Osc (1 + 0) := LinearIsometryEquiv.refl ℂ _
  let ht := hermiteKet_total one_pos B U
  obtain ⟨A, hA, hQ, hP⟩ := axisPlane_exists W Φ hStone hPlane hShift B
  have hW' (i : ι) (z : PhaseSpace (1 + 0)) :
      RowPrice E m m (C * (1 + ‖z‖) ^ d) (unitaryOp ((A i).W z)) := by
    rw [hA]
    exact hW i z
  let axes := (Finset.univ : Finset ι).toList
  have hAxes : axes.Nodup := Finset.nodup_toList _
  have hCover (i : ι) : i ∈ axes := Finset.mem_toList.mpr (Finset.mem_univ i)
  have hLength : axes.length = Fintype.card ι := Finset.length_toList _
  intro a b
  have hPrice := hMatrixPrice E hE m C hC A B hW' axes a b
  rw [levelMatrixUnit_eq D A B U ht hD hQ hP axes hAxes hCover a b, hLength] at hPrice
  exact hPrice

end QG.Scalar.Measurements.Laboratory
