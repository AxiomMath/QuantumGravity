import QG.Scalar.Measurements.Laboratory.Calendar
import QG.Scalar.Laboratory.Communication.Probes.Placement
import QG.Scalar.Laboratory.Controls.LabApertureHigh

/-! One announcement on the elementary Hilbert space. Both the compact
lists and the high slots are fixed before the final cut is used. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Canonical.InstalledSupply

/-- The mesh can be fixed immediately after the positive error width.
The radius and dimension are chosen after seeing the mesh. -/
theorem exists_steps {k : ℕ} {ξ : ℝ} (h : 0 < ξ) :
    ∃ s : ℕ, linkCount k ^ 6 ≤ s ∧ 1 ≤ s * ξ := by
  obtain ⟨s, hs⟩ := exists_nat_ge (1 / ξ)
  exact ⟨max (linkCount k ^ 6) s, le_max_left _ _,
    (div_le_iff₀ h).mp (hs.trans (by exact_mod_cast le_max_right (linkCount k ^ 6) s))⟩

def Budget.packet {k : ℕ} (b : Budget k) := QG.Scalar.Laboratory.packetEnvelopes b.width b.pos

/-- The selected apparatus has genuine resolved high slots. The second
constant prices their Fourier radius, the first prices confinement. -/
theorem high_packets {c : Constants} (x : Realized c) :
    ∃ C > (0 : ℝ), ∃ U ≥ (1 : ℝ),
      ∀ (b : ∀ k, Budget k) (D : Calendar),
      (∀ᶠ j in atTop, (b (D.stage j)).ready j) →
      ∀ᶠ j in atTop,
        let E := (b (D.stage j)).packet
        let f := packetAmp c E j
        E.ξ ≤ D.δ j ∧ confined E C ∧
        (∀ i, Annular (f i) ∧ pairAmp (f i) (f i) = 1 ∧
          ∀ k ∈ tsupport (f i), lowEdge x ≤ c.length * ‖k‖ ∧
            |c.length * ‖k‖ - bandSlot j i| < (j : ℝ)^(-3:ℤ) ∧ 0 < side i * k 2) ∧
        (∀ i l, i ≠ l → Disjoint (tsupport (f i)) (tsupport (f l))) ∧
        (∀ i, resolvedSlot c j (max 1 (U / E.ξ)) (f i) (some i)) ∧
        ∀ i l, pairAmp (f i) (f l) = if i = l then 1 else 0 := by
  obtain ⟨C, hC, hPackets⟩ := QG.Scalar.Laboratory.normalizedPacketSupply x
  obtain ⟨U, hU, hHigh⟩ := QG.Scalar.Laboratory.eventually_labAperture_highModes x
  refine ⟨C, hC, U, hU, fun b D h => ?_⟩
  let ξ := fun j => (b (D.stage j)).width
  have hξ (j) : 0 < ξ j := (b (D.stage j)).pos
  have hw : ∀ᶠ j : ℕ in atTop, (j : ℝ)⁻¹ ≤ ξ j := h.mono fun _ hj => hj.2.1
  obtain ⟨conf, supply⟩ := hPackets ξ hξ hw
  filter_upwards [supply, hHigh ξ hξ hw] with j hj hslot
  exact ⟨(b (D.stage j)).narrow, conf j, hj.1, hj.2, hslot⟩

/-- The finite initial part needs no projection or compact request.
Select the family before the placement and on a single cofinal tail. -/
theorem announce {H : Hilbert} (b : ∀ k, Budget k)
    (test : ∀ j : ℕ, ℕ → Request H j → Prop)
    (ready : ∀ᶠ k in atTop, ∀ᶠ j in atTop, ∃ R, test j k R) :
    ∃ (D : Calendar) (N : ℕ) (R : ∀ j : Set.Ici N, Request H j.val),
      ∀ j, (b (D.stage j.val)).ready j.val ∧ test j.val (D.stage j.val) (R j) := by
  obtain ⟨D, h⟩ := exists_calendar b (fun j k => ∃ R, test j k R) ready
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  exact ⟨D, N, fun j => (hN j.val j.property).2.choose, fun j =>
    ⟨(hN j.val j.property).1, (hN j.val j.property).2.choose_spec⟩⟩

/-- Insert the one whole-image fit into the controller used by the
charged histories. The labels, low dial, kernel and projection are
definitionally the supplied ones. -/
def installedBand {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
    {A : OscFrame w ι} {j k r : ℕ} (b : Budget k)
    (D : Ordinary A) (modes : Canonical.Timing.DialBank x r)
    (orth : Canonical.Timing.clockPlane modes A)
    (d : Op x.H) (sym : Canonical.Timing.conjugateRows modes d)
    (labels : Labels x j) (B : Triangle) (R : Request x.H j)
    (shift : internalAction labels B d R.kernel)
    (P : Op x.H) (support : projection labels P)
    {f : Factors x} (hA : Assigned x f)
    (fixed : ∀ v, QG.Scalar.Integration.registeredLateProduct f (P v) = P v)
    (fit : R.PriorFit c x.F.energy (QG.Scalar.Integration.registeredPrincipalProduct f) P) :
    Canonical.Timing.StockBand A j (tolerance k) where
  labels := labels
  B := B
  E := b.packet
  narrow := b.narrow
  D := D
  r := r
  modes := modes
  orthogonal := orth
  d := d
  symmetry := sym
  kernel := R.kernel
  shifted := shift
  bounded := R.bounded
  P := P
  support := support
  fit := clockFit_of_placement hA R support fixed fit

end QG.Scalar.Measurements.Laboratory
