import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialActiveSpin
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorSupport

/-! Energy support of the signed Cartesian row with every polarization
and every unchanged spectator retained. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion Canonical.RadialDelay

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
variable {m n : ℕ} {R C : ℝ} {E : S → ℝ}
variable {K : Spins (m+1) → Spins ((n+1)+1) → Shell (m+1) × Shell ((n+1)+1) → ℂ}
variable (hE : Measurable E) (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

/-- The row passes a support cut whenever each physical spin entry
passes it, with the original Cartesian measure. -/
theorem spatialTrialActiveSpinRow_support (t : ℝ)
    (u : TrialActiveSpinL2 τ ((n+1)+1))
    {A : Set (S × Shell ((n+1)+1))} {B : Set (S × Shell (m+1))}
    (hu : ∀ᵐ z ∂τ.prod (volume : Measure (Shell ((n+1)+1))), z ∉ A → u z = 0)
    (hAB : ∀ d e (s : S) (P : Space3) (k : Shell m) (l : Shell (n+1)),
      K d e (Canonical.CellFrame.atSpatial c P k, Canonical.CellFrame.atSpatial c P l) ≠ 0 →
      (s, Canonical.CellFrame.atSpatial c P l) ∈ A → (s, Canonical.CellFrame.atSpatial c P k) ∈ B) :
    ∀ᵐ z ∂τ.prod (volume : Measure (Shell (m+1))),
      z ∉ B → spatialTrialActiveSpinRow c τ hE hR hmK hC hK t u z = 0 := by
  let μ := τ.prod (volume : Measure (Shell ((n+1)+1)))
  let ν := τ.prod (volume : Measure (Shell (m+1)))
  let ui := trialSpinComponentEquiv μ u
  let v := spatialTrialSpinRow c τ hE hR hmK hC hK t ui
  have hIn (e : Spins ((n+1)+1)) : ∀ᵐ z ∂μ, z ∉ A → ui e z = 0 := by
    filter_upwards [hu, trialSpinComponentEquiv_ae_eq μ u e] with z hz he ha
    rw [he, hz ha]
    rfl
  have hOut (d : Spins (m+1)) : ∀ᵐ z ∂ν, z ∉ B →
      spatialTrialActiveSpinRow c τ hE hR hmK hC hK t u z d = 0 := by
    let F (e : Spins ((n+1)+1)) := spatialTrialSpectatorRow c τ hE hR (hmK d e) (hC d e) (hK d e) t (ui e)
    have hf := ae_all_iff.mpr fun e => spatialTrialSpectatorRow_support c τ hE hR
      (hmK d e) (hC d e) (hK d e) t (ui e) (hIn e) (hAB d e)
    filter_upwards [trialSpinComponentEquiv_symm_ae_eq ν v d, Lp.coeFn_finsetSum Finset.univ F, hf]
      with z hv hsum hf hz
    change (trialSpinComponentEquiv ν).symm v z d = 0
    rw [hv, show v d = ∑ e, F e from spatialTrialSpinRow_apply c τ hE hR hmK hC hK t ui d, hsum,
      Finset.sum_apply]
    exact Finset.sum_eq_zero fun e _ => hf e hz
  filter_upwards [ae_all_iff.mpr hOut] with z hz hB
  ext d
  exact hz d hB

/-- On the physical annulus the spin row preserves the exact energy
transfer margin, independent of all unchanged spectator momenta. -/
theorem spatialTrialActiveSpinRow_energySupport {d : ℕ} (τ : Measure (Shell d)) [SFinite τ]
    (j : ℕ) {r : ℝ} (hr : 0 < r) (L : ℝ)
    (hEs : Measurable (fun z : Shell d => ∑ i, ‖z i‖))
    (hAnn : ∀ a b {z}, K a b z ≠ 0 →
      (∀ i, z.1 i ∈ trialPhysicalAnnulus c j r) ∧ (∀ i, z.2 i ∈ trialPhysicalAnnulus c j r))
    (t : ℝ) (u : TrialActiveSpinL2 τ ((n+1)+1))
    (hu : ∀ᵐ z ∂τ.prod (volume : Measure (Shell ((n+1)+1))),
      L < energy c (Fin.append z.1 z.2) → u z = 0) :
    ∀ᵐ z ∂τ.prod (volume : Measure (Shell (m+1))),
      L + (((m+1 : ℕ) : ℝ) + (((n+1)+1 : ℕ) : ℝ)) * (2 * bandScale j ^ 16) / r <
        energy c (Fin.append z.1 z.2) →
      spatialTrialActiveSpinRow c τ hEs hR hmK hC hK t u z = 0 := by
  let p := (((m+1 : ℕ) : ℝ) + (((n+1)+1 : ℕ) : ℝ)) * (2 * bandScale j ^ 16) / r
  let A : Set (Shell d × Shell ((n+1)+1)) := {z | energy c (Fin.append z.1 z.2) ≤ L}
  let B : Set (Shell d × Shell (m+1)) := {z | energy c (Fin.append z.1 z.2) ≤ L+p}
  have hA : ∀ᵐ z ∂τ.prod (volume : Measure (Shell ((n+1)+1))), z ∉ A → u z = 0 :=
    hu.mono fun _ h hz => h (lt_of_not_ge hz)
  suffices hAB : ∀ a b (s : Shell d) (P : Space3) (k : Shell m) (l : Shell (n+1)),
      K a b (Canonical.CellFrame.atSpatial c P k, Canonical.CellFrame.atSpatial c P l) ≠ 0 →
      (s, Canonical.CellFrame.atSpatial c P l) ∈ A → (s, Canonical.CellFrame.atSpatial c P k) ∈ B by
    exact (spatialTrialActiveSpinRow_support c τ hEs hR hmK hC hK t u hA hAB).mono fun _ h hz =>
      h (not_le.mpr hz)
  intro a b s P k l hn hi
  have ht := (le_abs_self _).trans (trialPhysicalAnnulus_transfer c j hr
    (Canonical.CellFrame.atSpatial c P k) (Canonical.CellFrame.atSpatial c P l) s (hAnn a b hn).1 (hAnn a b hn).2)
  change energy c (Fin.append s (Canonical.CellFrame.atSpatial c P l)) ≤ L at hi
  change energy c (Fin.append s (Canonical.CellFrame.atSpatial c P k)) ≤ L + p
  change _ ≤ p at ht
  linarith only [hi, ht]

end QG.Scalar.Scattering
