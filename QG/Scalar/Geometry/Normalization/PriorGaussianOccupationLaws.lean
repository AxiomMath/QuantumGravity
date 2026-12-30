import QG.Boson.Diagonal
import QG.Spectral.Transport

/-! Spectral reduction of energy and occupation to the same shell weights. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Classical

namespace QG.Scalar.Geometry.PriorGaussian
open ScalarModel Boson Recognition

variable {H : Hilbert} {ħ : ℝ}

private def sectorCoordinates (F : Fock H ħ) : Sectors H :=
  ⟨F.wave, F.valid, F.inner, F.full⟩

private theorem spectralShellLaw (F : Fock H ħ) (A : Spectrum H)
    (q : ∀ n, Shell n → ℝ) (hq : ∀ n, Measurable (q n))
    (hP : ∀ s, MeasurableSet s → ∀ n v, ∀ᵐ k ∂volume,
      F.wave n (A.P s v) k = if q n k ∈ s then F.wave n v k else 0)
    (v : H.E) :
    A.law v = Measure.sum fun i : WaveIndex =>
      (weight (waveMeasure i) ((sectorCoordinates F).coordinate i v)).map (q i.1) := by
  let S := sectorCoordinates F
  refine QG.Spectral.sectorLaw S.coordinate_sum (fun i => hq i.1) ?_ v
  intro s hs u i
  filter_upwards [hP s hs i.1 u, S.coordinate_ae i (A.P s u), S.coordinate_ae i u]
    with k hk hL hR
  rw [hL, hR]
  change F.wave i.1 (A.P s u) k i.2 = _
  by_cases h : q i.1 k ∈ s
  · rw [ite_eq_left h, hk, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, hk, ite_eq_right h, Pi.zero_apply]

private theorem coordinate_weight (F : Fock H ħ) (v : H.E) (i : WaveIndex) :
    weight (waveMeasure i) ((sectorCoordinates F).coordinate i v) =
      weight (waveMeasure i) (fun k => F.wave i.1 v k i.2) := by
  apply withDensity_congr_ae
  filter_upwards [(sectorCoordinates F).coordinate_ae i v] with k hk
  rw [hk]
  rfl

theorem fock_energy_shellLaw (F : Fock H ħ) (v : H.E) :
    F.energy.law v = Measure.sum fun i : WaveIndex =>
      (weight (waveMeasure i) (fun k => F.wave i.1 v k i.2)).map
        (fun k => (freeTotal ħ k).1) := by
  simp_rw [← coordinate_weight F v]
  refine spectralShellLaw F F.energy (fun _ k => (freeTotal ħ k).1)
    (fun n => measurable_fst.comp ((ShellObservable.charge ħ).measurable n)) ?_ v
  intro s hs n u
  rw [F.totalEnergy s hs]
  exact F.particles (Prod.fst ⁻¹' s) (measurable_fst hs) n u

theorem fock_number_shellLaw (F : Fock H ħ) (v : H.E) :
    F.number.law v = Measure.sum fun i : WaveIndex =>
      (weight (waveMeasure i) (fun k => F.wave i.1 v k i.2)).map
        (fun _ => (i.1 : ℝ)) := by
  simp_rw [← coordinate_weight F v]
  exact spectralShellLaw F F.number (fun n _ => n) (fun _ => measurable_const) F.count v

/-- The exact energies of the physical Cartesian shell, with no momentum mask. -/
theorem fock_energy_shellMoment (F : Fock H ħ) (v : H.E)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ e, g e ∂F.energy.law v) =
      ∑' i : WaveIndex, ∫⁻ k, g (freeTotal ħ k).1
        ∂weight (waveMeasure i) (fun k => F.wave i.1 v k i.2) := by
  rw [fock_energy_shellLaw, lintegral_sum_measure]
  refine tsum_congr fun i => lintegral_map hg ?_
  exact measurable_fst.comp ((ShellObservable.charge ħ).measurable i.1)

/-- Occupation has the constant value `i.1` on each shell of the same measure. -/
theorem fock_number_shellMoment (F : Fock H ħ) (v : H.E)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ e, g e ∂F.number.law v) =
      ∑' i : WaveIndex, ∫⁻ _k, g (i.1 : ℝ)
        ∂weight (waveMeasure i) (fun k => F.wave i.1 v k i.2) := by
  rw [fock_number_shellLaw, lintegral_sum_measure]
  exact tsum_congr fun _ => lintegral_map hg measurable_const

end QG.Scalar.Geometry.PriorGaussian
