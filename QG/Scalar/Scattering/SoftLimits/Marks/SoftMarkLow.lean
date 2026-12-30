import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkWalk
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkLocal
import QG.Scalar.Scattering.Trees.Expansion.FastTreeReadout
import QG.Scalar.Scattering.DatedPackets.DatedLegFloor

/-! A low leg in the input forces the cubic end out of the high-leg projection. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Canonical Fields Recognition QG.Scalar.Integration.RegisteredSplitting
open private fastTreeReadout_recover from QG.Scalar.Scattering.Trees.Expansion.FastTreeReadout
open private floor_wave from QG.Scalar.Scattering.DatedPackets.DatedLegFloor

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H}
    {N : ℕ} {windows : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}
    {W : RadialDelay.Windows} {j₀ : ℕ} {clock : Fin 2 → ℕ → Op x.H}

private theorem softMarkLow_timed_zero {n : ℕ} (t : ℝ) {g : Sector n}
    {q : Shell n} (hg : g q = 0) : labTimedSector t g q = 0 := by
  funext i
  simp only [labTimedSector, hg, Pi.zero_apply, mul_zero]

/-- The low-leg condition survives all cubic end coefficients of the specified
degrees, with slack between the input and output exponents. -/
theorem DatedFlightColumns.cubicEnd_low {n : ℕ}
    (D : ∀ i : Fin n → MarkKind, DatedFlightColumns z S T i) (i : EndKind n)
    (hT : OrderedVertex S (lateShear c) T) (white : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (hs : Scheduled W j₀ windows) (hd : 25 ≤ windows.d) (hΓ : DatedRotation x S Z Γ)
    (hU : ∀ b, windows.DatedWindow C (ramp c) (profile c) S (clock b))
    (hl : ∀ b, windows.DatedLimit x S b (clock b) (Γ b)) (d : ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0))
    {price : ℕ → ℝ} (Y : ∀ j, DatedResidueFamily z n (a j*ρ)⁻¹ (price j))
    (t : ℕ → ℝ) (U : ℕ → Sector n) (hu : ∀ j, Ordered (cartesian c (U j)))
    (hann : ∀ᶠ j in atTop, ∃ δ > (0:ℝ),
      ∀ᵐ q ∂volume, cartesian c (U j) q ≠ 0 → ∀ b, ‖q b‖ ∈ Icc δ (a j*ρ))
    (hsmall : ∀ᶠ j in atTop, ∀ᵐ q ∂volume,
      cartesian c (U j) q ≠ 0 → ∃ b, ‖q b‖ ≤ (a j)^5) :
    ∀ᶠ j in atTop, ∀ k ≤ d,
      datedLegFloor S ((a j)^4) (cubicEnd D Γ (Y j) i (t j) (U j) k) = 0 := by
  obtain ⟨X, hWalk, hEq⟩ := annular_walk D i hT white hF hs hd hΓ hU hl d hρ ha Y t U hu hann
  let A := datedGapCut c W j₀ windows.d
  have hStage (l : ℕ) : (3 : ℝ) ≤ A.stage ((2 : ℝ) ^ (A.first + l)) ∧
      (A.stage ((2 : ℝ) ^ (A.first + l)) : ℝ) ≤
        1 + Real.log (1 + (2 : ℝ) ^ (A.first + l)) := by
    change (3 : ℝ) ≤ (W.stage ((2 : ℝ) ^ (windows.d + l)) : ℝ) ∧
      (W.stage ((2 : ℝ) ^ (windows.d + l)) : ℝ) ≤
        1 + Real.log (1 + (2 : ℝ) ^ (windows.d + l))
    rw [← hs.index l]
    exact windows.stage l
  have hTimed : ∀ᶠ j in atTop, ∀ᵐ q : Shell n ∂volume,
      labTimedSector (t j) (cartesian c (U j)) q ≠ 0 →
        ∃ b : Fin n, ‖q b‖ ≤ a j ^ (5 : ℝ) := by
    filter_upwards [hsmall] with j hj
    filter_upwards [hj] with q hq hne
    have h := hq (fun hz => hne (softMarkLow_timed_zero (t j) hz))
    simpa only [Real.rpow_ofNat] using h
  have hLow (k m : ℕ) : ∀ᶠ j in atTop, ∀ᵐ q : Shell m ∂volume,
      S.wave m (x.F.free (t j) (X j k)) q ≠ 0 → ∃ b : Fin m, ‖q b‖ ≤ (a j)^4 := by
    simpa only [Real.rpow_ofNat] using (hWalk k m).low_leg hStage ha
      (p := 5) (q := 4) (by norm_num) (by norm_num) () hTimed
  have hFinite : ∀ᶠ j in atTop, ∀ (k : Fin (d+1)) (m : Fin (n+d+1)), ∀ᵐ q : Shell m ∂volume,
      S.wave m (x.F.free (t j) (X j k)) q ≠ 0 → ∃ b : Fin m, ‖q b‖ ≤ (a j)^4 :=
    eventually_all.mpr fun k => eventually_all.mpr fun m => hLow k m
  filter_upwards [hEq, hFinite] with j hj hSmall k hk
  rw [hj k hk]
  apply S.ext
  intro m
  refine EventuallyEq.trans ?_ (Fields.wave_zero S m).symm
  have hRecover := fastTreeReadout_recover hF (t j) m (X j k)
  have hFloor := floor_wave S ((a j)^4) m (X j k)
  by_cases hm : m ≤ n+d
  · have hBand := hSmall ⟨k, by omega⟩ ⟨m, by omega⟩
    filter_upwards [hFloor, hRecover, hBand] with q hqFloor hqRecover hqBand
    rw [hqFloor, Pi.zero_apply]
    split
    · rename_i hAbove
      have hz : S.wave m (x.F.free (t j) (X j k)) q = 0 := by
        by_contra hne
        obtain ⟨b, hb⟩ := hqBand hne
        exact (not_le_of_gt (hAbove b)) hb
      rw [hqRecover]
      exact softMarkLow_timed_zero (-t j) hz
    · rfl
  · have hEmpty := (hWalk k m).ae_zero_above (by omega) j ()
    filter_upwards [hFloor, hRecover, hEmpty] with q hqFloor hqRecover hqEmpty
    rw [hqFloor, hqRecover, softMarkLow_timed_zero (-t j) hqEmpty, ite_self, Pi.zero_apply]

end QG.Scalar.Scattering
