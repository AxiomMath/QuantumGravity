import QG.Scalar.Fields.Slices.ADMWaveFlux
import QG.Scalar.Fields.Reconstruction.WaveConeCutoff

/-! Domain of dependence for the ADM wave energy inside a constant enclosing
velocity ellipsoid. -/

noncomputable section

open Set
open scoped Matrix

namespace QG.Scalar.Fields

open ScalarModel

theorem admWaveEnergy_eq_zero {h : Mat3} (hh : h.PosDef) {U : ADMFirstOrderState} :
    admWaveEnergyPair h U U = 0 ↔ U = 0 := by
  constructor
  · intro he
    have hq := hh.inv.posSemidef.dotProduct_mulVec_nonneg U.2.1
    simp only [star_trivial] at hq
    have he' : U.1 ^ 2 + U.2.1 ⬝ᵥ (h⁻¹ *ᵥ U.2.1) + U.2.2 ^ 2 = 0 := by
      simpa [admWaveEnergyPair, admSpatialPair, pow_two] using he
    have hb : U.1 = 0 := by nlinarith [sq_nonneg U.2.2]
    have hu : U.2.2 = 0 := by nlinarith [sq_nonneg U.1]
    have hw : U.2.1 = 0 := by
      by_contra hn
      have hpos := hh.inv.dotProduct_mulVec_pos hn
      have hz : U.2.1 ⬝ᵥ (h⁻¹ *ᵥ U.2.1) = 0 := by simpa [hb,hu] using he'
      exact hpos.ne' (by simpa only [star_trivial] using hz)
    exact Prod.ext hb (Prod.ext hw hu)
  · rintro rfl
    simp [admWaveEnergyPair, admSpatialPair]

/-- Zero initial wave data imply zero normal derivative, gradient and field
inside the backward ellipsoid where the bulk energy inequality is homogeneous. -/
theorem adm_wave_vanishes_in_ellipsoid {h : Four → Mat3} {N : Function4}
    {V : Four → Axis → ℝ} {U : Four → ADMFirstOrderState}
    (T : Space3 →L[ℝ] Space3) (w y : Space3) {a b C δ κ : ℝ}
    (hab : a ≤ b) (hδ : 0 < δ) (hκ : 0 < κ) (hT : ∀ z, κ * ‖z‖ ≤ ‖T z‖)
    (hh : ∀ t ∈ Icc a b, ∀ x, (h (t,x)).PosDef)
    (hN : ∀ t ∈ Ico a b, ∀ x, 0 ≤ N (t,x))
    (hinit : ∀ x, ‖waveEllipsoidOffset T w y b (a,x)‖ < δ + (b-a) → U (a,x) = 0)
    (henclose : ∀ t ∈ Ico a b, ∀ x, ‖waveEllipsoidOffset T w y b (t,x)‖ < δ + (b-t) →
      ∀ v : Space3, (fun k => v k) ∈ admVelocities (h (t,x)) (N (t,x)) (V (t,x)) →
        ‖T (v-w)‖ ≤ 1)
    : let E : Function4 := fun p => admWaveEnergyPair (h p) (U p) (U p)
      let F : Axis → Function4 := fun k p => admWaveFlux (h p) (N p) (V p) (U p) k
      ContDiff ℝ 1 E → (∀ k, ContDiff ℝ 1 (F k)) →
      (∀ t ∈ Ico a b, ∀ x, ‖waveEllipsoidOffset T w y b (t,x)‖ < δ + (b-t) →
        d4 E 0 (t,x) + ∑ k, partialD (fun z => F k (t,z)) k x ≤ C * E (t,x)) →
      ∀ t ∈ Icc a b, ∀ x, ‖waveEllipsoidOffset T w y b (t,x)‖ < δ + (b-t) → U (t,x) = 0 := by
  intro E F hE hF hbulk t ht x hx
  apply (admWaveEnergy_eq_zero (hh t ht x)).mp
  exact wave_energy_vanishes_in_ellipsoid T w y hab hδ hκ hT hE hF
    (fun s hs z => admWaveEnergy_nonneg (hh s hs z) _)
    (fun z hz => (admWaveEnergy_eq_zero (hh a ⟨le_rfl,hab⟩ z)).mpr (hinit z hz))
    hbulk (fun s hs z hz => admWaveFlux_ellipsoid (hh s (Ico_subset_Icc_self hs) z)
      (hN s hs z) _ _ T w _ (henclose s hs z hz)) t ht x hx

end QG.Scalar.Fields
