import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationPairProfile
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationSingleProfile
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationSpectatorPlane
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationUncut

/-! The uncut translated contact equals the spin-summed Wick term on its
Cartesian momentum plane, with the original Fock spectator integral. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Oscillator

open private countAnnihilation_other from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical
open private count_raw_memLp from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract
open private countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

private theorem wickRemoval_inner {H : Hilbert} (S : Sectors H) (m : ℕ)
    {K : Modes 1 → ℂ} (hK : MemLp K 2 (dm 1)) (w v : H.E) :
    ⟪relativeEntry_countAnnihilation S m hK w, v⟫_ℂ =
      sectorInner (S.wave m (relativeEntry_countAnnihilation S m hK w)) (S.wave m v) := by
  rw [← (S.inner _ _).tsum_eq, tsum_eq_single m]
  intro n hn
  rw [sectorInner_congr (countAnnihilation_other S m n hn hK w) (Filter.EventuallyEq.refl _ _)]
  simp [sectorInner]

private theorem wickSectorInner_integral {n : ℕ} {u v : Sector n}
    (hu : SymmetricSector u) (hv : SymmetricSector v) :
    sectorInner u v = ∫ x : Modes n, conj (u x.1 x.2) * v x.1 x.2 ∂dm n := by
  have hi : Integrable (fun x : Modes n => conj (u x.1 x.2) * v x.1 x.2) (dm n) := by
    refine ((sector_memLp hu).star.integrable_mul (sector_memLp hv)).congr ?_
    exact ae_of_all _ fun _ => rfl
  rw [dm, integral_prod _ hi]
  simp only [sectorInner, integral_count]

set_option maxHeartbeats 1600000 in
/-- One upward term of `sp:I:qu:translated` on its original sectors.
The capped middle factor with unit profile is exact for `m ≤ cap`. All
nonparticipating momenta and spins are integrated against `dm m`. The
normalization divides the translation integral by `(2π)^3`. -/
theorem relativeEntry_wickOccupation_physicalPlane {H : Hilbert} (S : Sectors H)
    {hbar : ℝ} (hh : hbar ≠ 0) {d : ℕ}
    (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hMeas : ∀ i a, Measurable (fun q => e i q a))
    {M : ℝ} (hSup : ∀ i k a, ‖e i k a‖ ≤ M)
    (m cap : ℕ) (hm : m ≤ cap) (i j k : Fin d) (u v : H.E) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    let L (b : Space3) := relativeEntry_countAnnihilation S (m+1)
      (relativeEntry_countProbe_memLp (he i) b)
    let R (b : Space3) := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp (he k) b)
    let K := regularPairProbe (e i) (e j)
    let g := relativeEntry_wickSingleProfile (e k) (S.wave (1+m) v)
    (∫ b, ⟪L b u, countMiddleTranslate S hbar
      (relativeEntry_countMiddle T cap j (fun _ => 1)) b (R b v)⟫_ℂ) / ((2 * Real.pi)^3 : ℝ) =
      ∫ x : Modes m, ∫ p : Space3 × RegularPairFibre,
        conj (K (regularPairChart p) * raw (S.wave (2+m) u) (regularPairChart p) x) * g (x,p.1)
          ∂volume.prod regularPairFibreMeasure ∂dm m := by
  intro T L R K g
  let J (b : Space3) := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp (he j) b)
  let U (p : Modes 2 × Modes m) := raw (S.wave (2+m) u) p.1 p.2
  have hg := relativeEntry_wickSingleProfile_spec S m (he k)
    (fun a => ae_of_all _ fun t => hSup k t a) v
  have hK := regularPairProbe_memLp (e i) (e j) (hMeas i) (hMeas j) (he i).1 (he j).1
  let C := M * Real.sqrt (∑ p : Spins 2, ∫ q, ‖e j q (p 1)‖ ^ 2)
  have hM : 0 ≤ M := (norm_nonneg (e i 0 sc)).trans (hSup i 0 sc)
  have hC : 0 ≤ C := mul_nonneg hM (Real.sqrt_nonneg _)
  have hKrow := ae_of_all volume (regularPairProbe_fibreSq (e i) (e j)
    (hMeas i) (hMeas j) (he j).1 (hSup i))
  have hPlane := relativeEntry_wickOccupation_spectatorPlane (μ := dm m) (K := K) (u := U)
    hK (count_raw_memLp (S.valid (2+m) u)) hC hKrow hg.1 hg.2.1 hg.2.2.1
  have hPoint (b : Space3) :
      ⟪L b u, countMiddleTranslate S hbar (relativeEntry_countMiddle T cap j (fun _ => 1)) b (R b v)⟫_ℂ =
        ∫ x : Modes m, conj (regularPairPosition K (fun a => U (a,x)) b) *
          regularRemovedFourier (fun P => g (x,P)) b ∂dm m := by
    rw [relativeEntry_wickOccupation_uncutContact S hh e he ho m cap hm i j k u v b]
    change ⟪J b (L b u), R b v⟫_ℂ = _
    rw [wickRemoval_inner, wickSectorInner_integral (S.valid _ _) (S.valid _ _)]
    apply integral_congr_ae
    have hPair : S.wave m (J b (L b u)) =ᵐ[volume] fun q p =>
        regularPairPosition K (fun a => U (a,(q,p))) b := by
      simpa only [J, L, U, K, Nat.add_comm 1 m] using
        relativeEntry_wickPairProfile_wave S m (he i) (he j) u b
    have hq := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell m)))
      (ν := (Measure.count : Measure (Spins m)))
    filter_upwards [hq.ae hPair, hq.ae (hg.2.2.2 b)] with x hl hr
    rw [congrFun hl x.2, congrFun hr x.2]
  simp_rw [hPoint]
  rw [hPlane]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (by positivity))

end QG.Scalar.Fields
