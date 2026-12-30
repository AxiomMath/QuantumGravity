import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalAnnulus

/-! Passing the exact support of a Cartesian coefficient to the
realized row, through the measure-preserving spectator chart. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellFrame Canonical.CellRegion Canonical.RadialDelay
open private spectatorIncoming spectatorIncoming_preserving spectatorOutgoing
  spectatorOutgoing_preserving from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
variable {m n : ℕ} {R C : ℝ}
variable {E : S → ℝ} {K : Shell (m+1) × Shell ((n+1)+1) → ℂ}
variable (hE : Measurable E) (hR : 0 ≤ R) (hmK : Measurable K) (hC : ∀ z, ‖K z‖ ≤ C)
variable (hK : ∀ {z}, K z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

/-- A pointwise support implication for the coefficient gives the
corresponding essential support implication for the Hilbert row. -/
theorem spatialTrialSpectatorRow_support (t : ℝ)
    (u : Lp ℂ 2 (τ.prod (volume : Measure (Shell ((n+1)+1)))))
    {A : Set (S × Shell ((n+1)+1))} {B : Set (S × Shell (m+1))}
    (hu : ∀ᵐ z ∂τ.prod (volume : Measure (Shell ((n+1)+1))), z ∉ A → u z = 0)
    (hAB : ∀ (s : S) (P : Space3) (k : Shell m) (l : Shell (n+1)),
      K (atSpatial c P k, atSpatial c P l) ≠ 0 → (s,atSpatial c P l) ∈ A → (s,atSpatial c P k) ∈ B) :
    ∀ᵐ z ∂τ.prod (volume : Measure (Shell (m+1))),
      z ∉ B → spatialTrialSpectatorRow c τ hE hR hmK hC hK t u z = 0 := by
  let eo := spectatorOutgoing c (S := S) (m := m)
  let heo := spectatorOutgoing_preserving c τ (m := m)
  have hIn := (spectatorIncoming_preserving c τ (n := n)).quasiMeasurePreserving.ae hu
  have hRows := (quasiMeasurePreserving_fst (ν := (volume : Measure (Shell m)))).ae
    (ae_ae_of_ae_prod hIn)
  have ha : ∀ᵐ y ∂((τ.prod (trialSpatialMeasure c)).prod (volume : Measure (Shell m))),
      eo y ∉ B → spatialTrialSpectatorRow c τ hE hR hmK hC hK t u (eo y) = 0 := by
    filter_upwards [spatialTrialSpectatorRow_ae_eq c τ hE hR hmK hC hK t u, hRows]
      with y hy hRows
    intro hyB
    change spatialTrialSpectatorRow c τ hE hR hmK hC hK t u (y.1.1,atSpatial c y.1.2 y.2) = 0
    rw [hy, ← integral_zero (α := Shell n × Space3) (G := ℂ)
      (μ := (volume : Measure (Shell n)).prod volume)]
    apply integral_congr_ae
    filter_upwards [hRows] with z hz
    let l := atSpatial c y.1.2 (Fin.snoc z.1 z.2)
    let k := atSpatial c y.1.2 y.2
    change (y.1.1,l) ∉ A → u (y.1.1,l) = 0 at hz
    by_cases hk : K (k,l) = 0
    · simp only [k, l] at hk
      simp only [hk, zero_mul, mul_zero]
    · have hu0 := hz fun hl => hyB (hAB y.1.1 y.1.2 y.2 _ hk hl)
      simp only [l] at hu0
      simp only [hu0, mul_zero]
  filter_upwards [(heo.symm eo).quasiMeasurePreserving.ae ha] with z hz
  change eo (eo.symm z) ∉ B → _ at hz
  simpa only [eo.apply_symm_apply] using hz

variable {d : ℕ} (ν : Measure (Shell d)) [SFinite ν]

/-- If all changed legs are in the closed annulus, the measured row
takes an upper free-energy cut into the cut with the exact transfer
margin. This bound is uniform over the unchanged momenta. -/
theorem spatialTrialSpectatorRow_energySupport (j : ℕ) {r : ℝ} (hr : 0 < r) (L : ℝ)
    (hEs : Measurable (fun z : Shell d => ∑ i, ‖z i‖))
    (hAnn : ∀ {z}, K z ≠ 0 →
      (∀ i, z.1 i ∈ trialPhysicalAnnulus c j r) ∧ (∀ i, z.2 i ∈ trialPhysicalAnnulus c j r))
    (t : ℝ) (u : Lp ℂ 2 (ν.prod (volume : Measure (Shell ((n+1)+1)))))
    (hu : ∀ᵐ z ∂ν.prod (volume : Measure (Shell ((n+1)+1))),
      L < energy c (Fin.append z.1 z.2) → u z = 0) :
    ∀ᵐ z ∂ν.prod (volume : Measure (Shell (m+1))),
      L + (((m+1 : ℕ) : ℝ) + (((n+1)+1 : ℕ) : ℝ)) * (2 * bandScale j ^ 16) / r <
        energy c (Fin.append z.1 z.2) →
      spatialTrialSpectatorRow c ν hEs hR hmK hC hK t u z = 0 := by
  let price := (((m+1 : ℕ) : ℝ) + (((n+1)+1 : ℕ) : ℝ)) *
    (2 * bandScale j ^ 16) / r
  let A : Set (Shell d × Shell ((n+1)+1)) := {z | energy c (Fin.append z.1 z.2) ≤ L}
  let B : Set (Shell d × Shell (m+1)) := {z | energy c (Fin.append z.1 z.2) ≤ L + price}
  have hua : ∀ᵐ z ∂ν.prod (volume : Measure (Shell ((n+1)+1))), z ∉ A → u z = 0 :=
    hu.mono fun z hz hza => hz (lt_of_not_ge hza)
  have hab (s : Shell d) (P : Space3) (k : Shell m) (l : Shell (n+1))
      (hne : K (atSpatial c P k, atSpatial c P l) ≠ 0)
      (ha : (s,atSpatial c P l) ∈ A) : (s,atSpatial c P k) ∈ B := by
    have hb := trialPhysicalAnnulus_transfer c j hr (atSpatial c P k) (atSpatial c P l) s
      (hAnn hne).1 (hAnn hne).2
    change energy c (Fin.append s (atSpatial c P l)) ≤ L at ha
    change energy c (Fin.append s (atSpatial c P k)) ≤ L + price
    have hb' := (le_abs_self _).trans hb
    change _ ≤ price at hb'
    linarith only [ha, hb']
  apply (spatialTrialSpectatorRow_support c ν hEs hR hmK hC hK t u hua hab).mono
  intro z hz hout
  exact hz (not_le.mpr hout)

end QG.Scalar.Scattering
