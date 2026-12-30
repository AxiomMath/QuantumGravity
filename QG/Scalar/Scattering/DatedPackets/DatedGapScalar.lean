import QG.Scalar.Scattering.DatedPackets.DatedGapOpening
import QG.Scalar.Scattering.DatedPackets.DatedGapSum
import QG.Scalar.Scattering.DatedPackets.DatedScalarShear
import QG.Scalar.Scattering.DatedPackets.DatedFlightInputs

/-! The marked scalar opening with both dated physical filters. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open private datedFlight_single_band from QG.Scalar.Scattering.DatedPackets.DatedFlightInputs
open private single_wave_others from QG.Scalar.Scattering.Products.SingleRange
open private scalarOnly_lab from QG.Scalar.Fields.Returns.Gap.RareReturnBareIdentification
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private tensorScalarSector tensorScalarValue from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters

private theorem datedGap_scalar_combine (c : Constants) (A G : Space3 × Space3 → ℝ)
    (m : ℂ) (g : Amp) :
    Complex.I • tensorScalarSector (fun z i l => rarePairPrefactor c z i l *
      ((A z : ℂ) * ((m • g) (z.1 + z.2) sc / ((‖z.1‖ + ‖z.2‖ + ‖z.1 + z.2‖ : ℝ) : ℂ)))) +
      rareReturn_openingPairSector c 0 G g =
    tensorScalarSector (fun z i l =>
      let P := rarePairPrefactor c z i l
      let s := ((‖z.1‖ + ‖z.2‖ + ‖z.1 + z.2‖ : ℝ) : ℂ)
      (Complex.I * m * (A z : ℂ) * (P / s) +
        (G z : ℂ) * (P * (1 / (rareSplitGap z : ℂ) - 1 / s))) * g (z.1 + z.2) sc) := by
  have hKernel (z : Space3 × Space3) (i l : Axis) :
      let P := rarePairPrefactor c z i l
      let s := ((‖z.1‖ + ‖z.2‖ + ‖z.1 + z.2‖ : ℝ) : ℂ)
      Complex.I * (P * ((A z : ℂ) * ((m • g) (z.1 + z.2) sc / s))) +
        rareReturn_openingPairKernel c 0 G g z i l =
        (Complex.I * m * (A z : ℂ) * (P / s) +
          (G z : ℂ) * (P * (1 / (rareSplitGap z : ℂ) - 1 / s))) * g (z.1 + z.2) sc := by
    simp only [rareReturn_openingPairKernel, Pi.zero_apply, Complex.ofReal_zero, zero_mul, zero_add,
      Pi.smul_apply, smul_eq_mul, rareSplitGap, div_eq_mul_inv]
    ring
  simp only [Pi.smul_apply, smul_eq_mul] at hKernel
  funext k s
  rcases h₀ : s 0 with ⟨i, j⟩ | a <;> rcases h₁ : s 1 with ⟨l, m⟩ | b <;>
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, rareReturn_openingPairSector,
      tensorScalarSector, tensorScalarValue, h₀, h₁, mul_zero, zero_add]
  all_goals rw [← mul_div_assoc, ← add_div, hKernel]

namespace DatedGapSum

/-- The marked shear and the two chronological colours give the scalar
single's comoving count-two wave. The scale threshold is uniform on the
fixed incident annulus, including all three choices of mark. -/
theorem scalar {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {Γ : Fin 2 → Spectrum x.H}
    {b : ℕ} {E : ℝ} {B : Op x.H} (hB : DatedGapSum x S Γ b E B) (hE : 0 < E)
    (h : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w) (hd : 25 ≤ w.d)
    (hF : x.F = S.fock c.hbar) (p : Packets x) {U : Fin 2 → ℕ → Op x.H}
    (hU : ∀ i, w.DatedWindow C (QG.Scalar.Integration.RegisteredSplitting.ramp c) (QG.Scalar.Integration.RegisteredSplitting.profile c) S (U i))
    (hLimit : ∀ i, w.DatedLimit x S i (U i) (Γ i))
    {T : Op x.H} (hT : OrderedVertex S (lateShear c) T) (basis : WhiteBasis)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∀ᶠ L : ℝ in atTop, ∀ g, Amplitude g → ScalarOnly g → inBand r R g → ∀ j : MarkKind,
      let a := L • dilate L g
      let u := p.single a
      let v := p.single (fun k i => datedFlightMark j i * a k i)
      S.wave 2 ((S.scaling L).symm (orderedCount S 2 (Complex.I • T v + B u))) =ᵐ[volume]
        tensorScalarSector (fun z i l =>
          let P := rarePairPrefactor c z i l
          let s := ((‖z.1‖ + ‖z.2‖ + ‖z.1 + z.2‖ : ℝ) : ℂ)
          (Complex.I * datedFlightMark j sc * (rareShearFilter (lateShear c).cut L z : ℂ) *
            (P / s) + (rareGapFilter (lateShear c).cut (datedGapCut c W j₀ w.d) L z : ℂ) *
            (P * (1 / (rareSplitGap z : ℂ) - 1 / s))) * g (z.1 + z.2) sc) := by
  filter_upwards [datedGap_opening h hd hF p hU hLimit hr hR, eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (c.hbar * R / E)] with L hOpen hL hLarge g hg hs hb j
  intro a u v
  have ha : Amplitude a := line_valid (dilate_valid hL hg) L
  have hBand : inBand 0 (R / L) a := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hb]
      with k hk hOut
    have hUpper : R / L < ‖k‖ :=
      lt_of_not_ge fun h₀ => hOut ⟨norm_nonneg _, h₀⟩
    have hUpper' : R < ‖L • k‖ := by
      rw [norm_smul, Real.norm_of_nonneg hL.le, mul_comm]
      exact (div_lt_iff₀ hL).mp hUpper
    have hZero : g (L • k) = 0 := hk fun hm => (not_lt_of_ge hm.2) hUpper'
    funext i
    simp only [a, Pi.smul_apply, dilate, hZero, Pi.zero_apply, mul_zero, smul_zero]
  have hCap : c.hbar * (R / L) ≤ E := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hL).mpr
    simpa only [mul_comm E L] using (div_le_iff₀ hE).mp hLarge
  have hEnergy : boundedEnergy x E u :=
    boundedEnergy_mono hCap (datedFlight_single_band p ha hBand)
  have hCount : orderedCount S 1 u = u := by
    apply rareReturn_ordered_physical_pure S 1
    intro n hn
    change (S.fock c.hbar).wave n (p.single a) =ᵐ[volume] 0
    rw [← hF]
    exact single_wave_others p ha n hn
  have hEval := hB.eval u (orderedLow_of_count S (by omega : 1 ≤ 2+b) hCount) hEnergy
  obtain ⟨hGapCount, hGap⟩ := hOpen g hg hs hb
  have hCountB : orderedCount S 2 (B u) = B u := by rw [hEval]; exact hGapCount
  have hWaveB : S.wave 2 ((S.scaling L).symm (B u)) =ᵐ[volume]
      rareReturn_openingPairSector c 0 (rareGapFilter (lateShear c).cut (datedGapCut c W j₀ w.d) L) g := by
    rw [hEval]
    exact hGap
  let m := datedFlightMark j sc
  have hm : Amplitude (m • g) := amplitude_smul _ hg
  have hsm : ScalarOnly (m • g) := by
    filter_upwards [hs] with k hk i l
    simp only [Pi.smul_apply, hk i l, smul_zero]
  have hMark : v = p.single (L • dilate L (m • g)) := by
    apply (single_eq_iff p (datedFlight_mark p S hF j ha).1 (line_valid (dilate_valid hL hm) L)).mpr
    rw [dilate_smul_amp, smul_comm L m]
    filter_upwards [scalarOnly_lab hs hL] with k hk
    funext i
    rcases i with ⟨i,l⟩ | ⟨⟩
    · change datedFlightMark j (tt i l) * a k (tt i l) = m • a k (tt i l)
      rw [show a k (tt i l) = 0 from hk i l, mul_zero, smul_zero]
    · rfl
  have hShear := datedScalar_shear_positive p hT basis hF hL hm hsm
  rw [← hMark] at hShear
  rw [map_add, map_smul, hCountB, map_add, map_smul]
  refine (S.wave_add 2 _ _).trans
    ((((S.wave_smul 2 _ _).trans (hShear.const_smul _)).add hWaveB).trans ?_)
  rw [datedGap_scalar_combine]

end DatedGapSum

end QG.Scalar.Scattering
