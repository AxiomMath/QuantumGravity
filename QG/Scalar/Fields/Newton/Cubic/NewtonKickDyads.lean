import QG.Scalar.Laboratory.NewtonMeasuredBand
import QG.Scalar.Laboratory.NewtonMomentumWick

/-! The combined near-shell kick on the small incident joint-energy band. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay QG.Spectral
open QG.Scalar.Laboratory (NewtonWeight NewtonWickCentre)
open Canonical.CellRegion (scale)
open private gram_band_power from QG.Scalar.Laboratory.Newton.Densities.NewtonGramBand
open private wick_sum from QG.Scalar.Laboratory.NewtonMomentumWick

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {M : UpperMesh} {a C₀ : ℝ} {m : ℕ}
    {b ℓ : ℕ → ℝ} (d : Design c M) {A : CellRegion.Data x d.windows a m}

/-- A Wick centre supplies a single scalar for all incident vectors in the
small joint band and for every list enumerating the near shells. -/
theorem newton_kick_dyads (P : EinsteinStages A b ℓ C₀) (hP : P.controls)
    (hC : 0 < C₀) (hb : Tendsto b atTop atTop)
    (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    (hCost : ∀ᶠ r in atTop, newtonWickCost c a b ℓ (d.windows.stage r) ≤ r)
    (D : TrialShellBounds x.F.energy (P.rows d) (c.mass*a) (24*(c.mass/4800)/c.mass))
    {Q : Set Amp} (hQ : ∀ p ∈ Q, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' Q)) :
    ∃ ρ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ Q, ∀ {f : Amp},
      Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ ρ →
      Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
      normAmp (weightAmp (labelWeight 2) f) ≤ L^(1/1024:ℝ) →
      ∀ {q η : ℝ}, 0 ≤ η → NewtonWickCentre d P f L q η →
        let e := normAmp (toEnergy c f)^2
        ∃ t : ℝ, |t-q| ≤ 5*η ∧
          ∀ I : Finset ℕ, I.card ≤ 5 →
            (∀ i, i ∈ I ↔ L*e/4 ≤ c.mass*a*scale i ∧
              c.mass*a*scale i ≤ 4*(L*e)) →
            ∀ {v : x.H.E},
              (S.jointEnergy c.hbar 1).P (Iic (L^(1/256:ℝ))) v = v →
              ‖v‖ ≤ 1 →
              let u := S.scaling L (S.displacement (L • f) v)
              ‖(∑ i ∈ I, P.rows d i u) - (L*t-L*e) • u‖ ≤ 5*L^(1/8:ℝ) := by
  obtain ⟨ρW, hρW, hWick⟩ := newton_wick_dyad d P S hFree hCost hQ hCompact
  obtain ⟨ρB, hρB, hBand⟩ := QG.Scalar.Laboratory.newton_measured_band d P hP hC hb S hFree hQ hCompact
  obtain ⟨e₀, he₀, _, _, r, hr, hRange⟩ := newton_energy_range hQ hCompact
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hPower := gram_band_power (S.joint_nonnegative c.quantum zero_le_one)
    (p := 16) (q := 31/256) (by norm_num) (by norm_num)
  refine ⟨min ρW (min ρB r), lt_min hρW (lt_min hρB hr), ?_⟩
  filter_upwards [hWick, hBand, hPower, eventually_ge_atTop (2*(c.mass*a)/e₀),
    eventually_gt_atTop (0:ℝ)] with L hWickL hBandL hPowerL hL hL₀
  intro p hp f hE hClose hf hfw h₁₇ h₂ q η hη hCentre e
  have hCloseW : normAmp (toEnergy c f - p) ≤ ρW := hClose.trans (min_le_left _ _)
  have hCloseBR : normAmp (toEnergy c f - p) ≤ min ρB r := hClose.trans (min_le_right _ _)
  have he : e₀ ≤ e := (hRange p hp hE (hCloseBR.trans (min_le_right _ _))).1
  have hLarge : 2*(c.mass*a) ≤ L*e :=
    ((div_le_iff₀ he₀).mp hL).trans (mul_le_mul_of_nonneg_left he hL₀.le)
  obtain ⟨I, hI, hi, _⟩ := newton_far_shell D (mul_pos hL₀ (he₀.trans_le he))
  let g (i : ℕ) := newtonDyadValue d P f L i (newtonDyadWick d a b ℓ f L i)
  have hSum := wick_sum (q := q) (mul_pos hm A.a_pos) hLarge hη g I hI hi
    (fun i h => (hCentre i ((hi i).mp h)).2)
  refine ⟨e + ∑ i ∈ I, g i, hSum, ?_⟩
  intro J _ hj v hv hNorm u
  have hSame : I = J := Finset.ext fun i => (hi i).trans (hj i).symm
  subst J
  have hFreeGraph : (S.fock c.hbar).energy.graphBound 16 v (L^(31/256:ℝ)) :=
    NewtonWeight.joint.free (c := c) (S := S) (by norm_num) (hPowerL hv hNorm)
  have hRow (i : ℕ) (h : i ∈ I) :
      ‖P.rows d i u - (L*g i) • u‖ ≤ L^(1/8:ℝ) := by
    have hNear := (hi i).mp h
    have hColumns := hWickL p hp hE hCloseW hf hfw h₁₇ i hNear (hCentre i hNear).1 hFreeGraph
    exact hBandL p hp hE (hCloseBR.trans (min_le_left _ _)) hf hfw h₁₇ h₂ i hNear
      hv hNorm (newtonDyadWick d a b ℓ f L i) hColumns
  have hScalar : (∑ i ∈ I, (L*g i) • u) = (L*(e + ∑ i ∈ I, g i) - L*e) • u := by
    rw [← Finset.sum_smul, ← Finset.mul_sum]
    congr 1
    ring
  rw [← hScalar, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ I, L^(1/8:ℝ) := norm_sum_le_of_le _ hRow
    _ = (I.card : ℝ) * L^(1/8:ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 5 * L^(1/8:ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hI) (Real.rpow_nonneg hL₀.le _)

end QG.Scalar.Fields
