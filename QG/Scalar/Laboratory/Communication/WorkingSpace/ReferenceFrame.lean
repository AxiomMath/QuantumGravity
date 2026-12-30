import QG.Scalar.Laboratory.Dials.InstalledLowGram

/-! The installed occupation frame with both corrected working lists named
before the physical dilation. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.InstalledSupply
open QG.Scalar.Laboratory
open private referenceCut referenceCut_physical correctMomentum_cut_dilate from QG.Scalar.Laboratory.Controls.LowGram

variable {c : Constants} {x : Realized c}

/-- The working configuration after the reference cutoff, before dilation. -/
def referenceQ {ι : Type} (x : Realized c) (L : ℝ) (q : ι → Amp) : ι → Amp :=
  referenceCut x L ∘ q

/-- The working momentum after the reference cutoff and the exact mixed
Gram correction, before dilation. -/
def referenceP {ι : Type} [Fintype ι] (x : Realized c) (L : ℝ) (q p : ι → Amp) :
    ι → Amp :=
  correctMomentum (referenceQ x L q) (referenceQ x L p)

/-- On one dilation tail, retain the exact reference-axis formulas as well
as the clock and cutoff equalities on the supplied occupation frame. -/
theorem eventually_referenceFrame_of_clock_support {ι : Type} [Fintype ι]
    {w : Field x} (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) {m order : ℕ} {ε : ℝ} (hε : 0 < ε)
    {q p : (ι ⊕ Fin m) → Amp} (h : Shift q p)
    (hq : ∀ i, X (order + 1) (q i)) (hp : ∀ i, X (order + 1) (p i))
    (hqParity : ∀ i, realMate (q i) = (-1 : ℝ) • q i)
    (hpParity : ∀ i, realMate (p i) = p i) :
    ∀ᶠ L : ℝ in atTop, ∀ {A : OscFrame w ι} {j : ℕ}
      (U : Canonical.Timing.StockBand A j ε) (F : Canonical.Spares.Frame U.D m),
      F.q = dilate L ∘ q → F.p = dilate L ∘ p →
      Canonical.Spares.disjointClock F U.modes →
      (∀ s k z, z ∈ tsupport (U.modes.f s k) → c.length * ‖z‖ ≤ lowEdge x / 2) →
      (∀ i,
        let f := packetAmp c U.E j i
        Annular f ∧ pairAmp f f = 1 ∧ ∀ k ∈ tsupport f,
          lowEdge x ≤ c.length * ‖k‖ ∧
          |c.length * ‖k‖ - ScalarModel.Lab.bandSlot j i| < (j : ℝ) ^ (-3 : ℤ) ∧
          0 < ScalarModel.Lab.side i * k 2) →
      (∀ i l, i ≠ l →
        Disjoint (tsupport (packetAmp c U.E j i)) (tsupport (packetAmp c U.E j l))) →
      ∃ P : Frame U F order, P.χ = lowCutoff x ∧ P.clock = clockAmp U.modes ∧
        P.q = dilate L ∘ referenceQ x L q ∧ P.p = dilate L ∘ referenceP x L q p := by
  have hq1 (i : ι ⊕ Fin m) : X 1 (q i) := (QG.Scalar.Geometry.lower_X (by omega) (hq i)).1
  have hp1 (i : ι ⊕ Fin m) : X 1 (p i) := (QG.Scalar.Geometry.lower_X (by omega) (hp i)).1
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_installedLow_of_clock_support (x := x) h hq1 hp1 hqParity hpParity,
    eventually_priced_workingCorrection x h order hq hp hε,
    eventually_lowCutoff_gram_unit x h hq1 hp1]
    with L hL hLow hPrice hG A j U F hQ hP hD hSupport hPackets hSep
  have hCross (i : Clock U.r) (j : ι ⊕ Fin m) :
      pairAmp (clockAmp U.modes i) (dilate L (q j)) = 0 ∧
        pairAmp (clockAmp U.modes i) (dilate L (p j)) = 0 := by
    change pairAmp (clockAmp U.modes i) ((dilate L ∘ q) j) = 0 ∧
      pairAmp (clockAmp U.modes i) ((dilate L ∘ p) j) = 0
    rw [← hQ, ← hP]
    rcases i with ⟨⟨s, k⟩, d⟩
    cases d
    · exact ⟨(hD s k j).1, (hD s k j).2.1⟩
    · exact (hD s k j).2.2
  have hSpecies := correctMomentum_cut_species F.q F.p F.pairs F.species
    (χ := lowCutoff x) (by rw [hQ, hP]; exact hG)
  rw [hQ, hP] at hSpecies
  obtain ⟨hSkew, hSpan⟩ := hLow U.modes hSupport hCross
  obtain ⟨P, hχ, hqP, hpP, hClock⟩ :=
    QG.Scalar.Fields.installedFrame a S b hx w U F (lowCutoff_spec x)
      (q := cutAmp c (lowCutoff x) ∘ dilate L ∘ q)
      (p := correctMomentum (cutAmp c (lowCutoff x) ∘ dilate L ∘ q)
        (cutAmp c (lowCutoff x) ∘ dilate L ∘ p))
      (clock := clockAmp U.modes) (fun i => by rw [hQ, hP]; exact hSpecies i)
      (fun i => (clockAmp_valid U.modes i).2) hSkew
      (by rw [hQ, hP]; exact hSpan)
      (fun i k hk => by rw [hQ, hP]; exact hPrice i k hk)
      (fun i k _ => by
        have h0 : pricedAmp c k 0 = 0 := by funext z; simp [pricedAmp, weightedAmp]
        change Amplitude (pricedAmp c k (clockAmp U.modes i - clockAmp U.modes i)) ∧
          normAmp (pricedAmp c k (clockAmp U.modes i - clockAmp U.modes i)) ≤ ε
        rw [sub_self, h0, normAmp_zero]
        exact ⟨zero_amplitude, hε.le⟩) hPackets hSep
  exact ⟨P, hχ, hClock,
    hqP.trans (funext fun i => (referenceCut_physical x hL (q i)).symm),
    hpP.trans (funext (correctMomentum_cut_dilate x q p hL))⟩

end QG.Scalar.Measurements.Laboratory
