import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationPhysicalPlane
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationContact

/-! The exact fixed-sector Wick comparison with the physical band floors. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition Oscillator

open private wickOccupation_total from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator
open private countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

/-- A numerical cap above the support of the local profile leaves the
middle ladder unchanged. It can therefore be raised to include the
whole original input sector when forming the uncut comparison. -/
theorem relativeEntry_wickOccupation_profile_cap {H : Hilbert} {d : ℕ}
    (T : Columns H (Occupation d)) (j : Fin d) {F : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hF : ∀ n, a < n → F n = 0) :
    relativeEntry_countMiddle T a j F = relativeEntry_countMiddle T b j F := by
  apply onTotal (wickOccupation_total T)
  rintro ⟨u,w⟩
  simp only [relativeEntry_countMiddle_apply]
  by_cases ha : level u ≤ a
  · rw [ite_eq_left ha, ite_eq_left (ha.trans hab)]
  · rw [ite_eq_right ha, hF _ (lt_of_not_ge ha)]
    simp

set_option maxHeartbeats 1600000 in
/-- The actual translated profile block and its uncut plane comparison on
one original Fock sector. The profile defect misses the low band-count
windows on both sides. Its ordered energy and squared-energy average
misses both energy floors on input, with all spectator coordinates retained. -/
theorem relativeEntry_wickOccupation_planeComparison {H : Hilbert} (S : Sectors H)
    {hbar e₀ : ℝ} (hh : 0 < hbar) (he₀ : 0 ≤ e₀)
    {ann : Set Space3} (ha : MeasurableSet ann) (hAnn : ∀ k ∈ ann, e₀ ≤ hbar * ‖k‖)
    {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hMeas : ∀ i a, Measurable (fun q => e i q a)) {M : ℝ}
    (hSup : ∀ i k a, ‖e i k a‖ ≤ M)
    (hs : ∀ i, ∀ᵐ k ∂volume, k ∉ ann → e i k = 0)
    (m cap : ℕ) (hm : m ≤ cap) (i j k : Fin d) {F : ℕ → ℝ} (hF : ∀ a, |F a| ≤ 1)
    {threshold : ℝ} (hOne : ∀ a : ℕ, (a : ℝ) < threshold → F a = 1)
    (eWidth sWidth : ℝ) {ψ : ℝ → ℂ} (hψ : Integrable ψ) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    let L (b : Space3) := relativeEntry_countAnnihilation S (m+1) (relativeEntry_countProbe_memLp (he i) b)
    let R (b : Space3) := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp (he k) b)
    let P := ((relativeEntry_countBandNumber ann ha).spectral S).P (Set.Iio (threshold + 1))
    let E := (S.fock hbar).energy
    let Sq := (relativeEntry_countSquareEnergy hbar).spectral S
    let avg := fun B : Op H => relativeEntry_countOrderedAverages E Sq eWidth sWidth B hψ
    ∃ B B₁ : Op H,
      (∀ u v, ⟪u, B v⟫_ℂ = ∫ b, ⟪L b u, countMiddleTranslate S hbar
        (relativeEntry_countMiddle T cap j F) b (R b v)⟫_ℂ) ∧
      (∀ u v, ⟪u, B₁ v⟫_ℂ / ((2 * Real.pi)^3 : ℝ) =
        ∫ x : Modes m, ∫ p : Space3 × RegularPairFibre,
          conj (regularPairProbe (e i) (e j) (regularPairChart p) *
            raw (S.wave (2+m) u) (regularPairChart p) x) *
          relativeEntry_wickSingleProfile (e k) (S.wave (1+m) v) (x,p.1)
            ∂volume.prod regularPairFibreMeasure ∂dm m) ∧
      (B - B₁).comp P = 0 ∧ P.comp (B - B₁) = 0 ∧
      (avg B - avg B₁).comp (E.P (Set.Iio (e₀ * (threshold + 1)))) = 0 ∧
      (avg B - avg B₁).comp (Sq.P (Set.Iio (e₀^2 * (threshold + 1)))) = 0 := by
  classical
  intro T L R P E Sq avg
  let C (G : ℕ → ℝ) (A : Op H) : Prop := ∀ u v,
    ⟪u, A v⟫_ℂ = ∫ b, ⟪L b u,
      countMiddleTranslate S hbar (relativeEntry_countMiddle T cap j G) b (R b v)⟫_ℂ
  have hB (G : ℕ → ℝ) (hG : ∀ a, |G a| ≤ 1) : ∃ A, C G A := by
    obtain ⟨A, _, hA⟩ := relativeEntry_countPhysical_block S hh.ne' T cap j G hG (m+1) m
      (he i) (he k) (fun a => ae_of_all _ fun q => hSup i q a)
      (fun a => ae_of_all _ fun q => hSup k q a)
    refine ⟨A, fun u v => (hA u v).trans (integral_congr_ae (ae_of_all _ fun b => ?_))⟩
    exact ContinuousLinearMap.adjoint_inner_right (L b) u _
  let A (G : ℕ → ℝ) := if hG : ∀ a, |G a| ≤ 1 then (hB G hG).choose else 0
  have hA (G) (hG : ∀ a, |G a| ≤ 1) : C G (A G) := by
    dsimp only [A]
    rw [dite_eq_left hG]
    exact (hB G hG).choose_spec
  have h1 : ∀ _ : ℕ, |(1 : ℝ)| ≤ 1 := fun _ => by norm_num
  refine ⟨A F, A (fun _ => 1), hA F hF, ?_, ?_⟩
  · intro u v
    rw [hA (fun _ => 1) h1 u v]
    exact relativeEntry_wickOccupation_physicalPlane S hh.ne' e he ho hMeas hSup m cap hm i j k u v
  have hBoth (G : ℕ → ℝ) (hG : G ∈ ({F, fun _ => 1} : Set (ℕ → ℝ))) : C G (A G) := by
    rcases hG with hG | hG
    · rw [hG]
      exact hA F hF
    · rw [Set.mem_singleton_iff.mp hG]
      exact hA (fun _ => 1) h1
  have hFloors := relativeEntry_wickOccupation_contactFloors S hh he₀ ha hAnn e he ho hs
    cap i j k hOne (m+1) m A hBoth eWidth sWidth hψ
  have hAvg (B B₁ : Op H) : avg (B - B₁) = avg B - avg B₁ := by
    unfold avg relativeEntry_countOrderedAverages
    rw [relativeEntry_countAverage_sub, relativeEntry_countAverage_sub]
  change (A F - A (fun _ => 1)).comp P = 0 ∧ P.comp (A F - A (fun _ => 1)) = 0 ∧
    (avg (A F - A (fun _ => 1))).comp (E.P (Set.Iio (e₀ * (threshold + 1)))) = 0 ∧
    (avg (A F - A (fun _ => 1))).comp (Sq.P (Set.Iio (e₀^2 * (threshold + 1)))) = 0 at hFloors
  rwa [hAvg] at hFloors

end QG.Scalar.Fields
