import QG.Scalar.Dynamics.Radiation.ThinShells.SharpGuardAnnulus
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpGuardIncident

/-! The Volume II guard obstruction from the thin unshifted rows. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson QG.Scalar.Fields

variable {c : Constants} {x : Realized c}

/-- The normalized incident rows with rapid true-strip accuracy and unchanged
annular companions give both strict return obstructions. The incident,
outgoing and annular tests follow from the stated graph and geometric laws. -/
theorem sharpReturns_of_guard (w : Field x) (e : Canonical.Background x)
    (S : Sectors x.H) (shear : Shear c) (basis : WhiteBasis)
    (hx : x.θ.boundary = shear.boundary S basis)
    (U : Unitary x.H x.H) (hPrincipal : SmallGraphLoss x.F.energy U.symm)
    (hJoined : GraphControl x.F.energy (x.J.trans x.energyMap))
    (hInverse : SmallGraphLoss x.F.energy x.energyMap.symm)
    (hForward : SmallGraphLoss x.F.energy x.energyMap)
    (v : ℕ → x.H.E) (hNorm : ∀ᶠ i in atTop, ‖v i‖ = 1)
    (hStrip : SharpGuardRapidStrip v) {d : ℝ} (hd : 0 < d)
    (hShapes : ∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
      ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n (v i) k σ ≠ 0 →
        n = i^8+i^8+3 ∧ (∀ j, frequency c (k j) ≤ 2*a^(-1/4 : ℝ)) ∧
          d*a^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hReads : ∀ z : Label, commutingShift z = 0 → Annular (amplitude c.hbar z) →
      TensorOnly (amplitude c.hbar z) → 0 < normAmp (amplitude c.hbar z) →
      (∀ k, ρ ≤ ‖k‖ → amplitude c.hbar z k = 0) → SharpGuardCompanionReads S w z U v)
    {s : Set ℝ} (hs : IsOpen s) (hne : s.Nonempty) (hpos : s ⊆ Ioi 0) :
    Canonical.SharpReturns w e := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hWave : x.F.wave = S.wave := by rw [hF]; rfl
  obtain ⟨z, hAnn, hZero, hTensor, hNonzero, hSoft, hAnnular⟩ :=
    sharpGuard_annularTests_of_soft_companionReads S shear basis hx w U v hρ
  have hUnscaled := sharpGuard_unscaled_of_rapidStrip S hF v hNorm hStrip (by
    rw [hWave]
    exact hShapes.mono fun _ hi n => (hi n).mono fun _ hk σ hn =>
      ⟨(hk σ hn).1, (hk σ hn).2.1⟩) hJoined hInverse
  exact sharpReturns_of_guardRows_with_slack w e S shear basis hx z hZero hAnn hTensor
    U hPrincipal (sharpReturn_outgoing_of_energyMap S hF hForward) v
    (sharpGuardRows_of_rapidStrip v hNorm hStrip) hd hShapes hUnscaled
    (hAnnular (hReads z hZero hAnn hTensor hNonzero hSoft)) hs hne hpos

end QG.Scalar.Dynamics.Radiation
