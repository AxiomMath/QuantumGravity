import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PackedRadialSpectrum
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PackedRadialBins
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PackedShapeDigits

/-! The complete live clock packing on any specified nonempty open
polygon shape patch. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw

namespace QG.Scalar.Microscopic

/-- One canonical packed clock on an open shape patch, with the original
finite-window eigenvalues, exact bin coefficients and unit shape digits. -/
theorem exists_physicalPackedClock (s : IdleLaw.Setting) (h : PackedRadialBins.Margin s)
    {U : Set Shape41} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ P : Packed s, P.χ = packingTaper ∧
      (P.n : ℝ) ≤ 3 * r s.1 ^ 4 * reserve s / Real.pi ∧
      (∀ i, MemLp (P.key i) 2 volume) ∧ ∀ j l, tsupport (P.digit j l) ⊆ U := by
  let D := packedRadialKeys s (PackedRadialBins.reserve_pos h)
  let key (i : Fin D.n) : Wave := D.vector i
  have hkey (i : Fin D.n) : MemLp (key i) 2 volume := Lp.memLp (D.vector i)
  let size (j : Fin (PackedRadialBins.bins s)) := (PackedRadialBins.binColumns h key hkey j).size
  obtain ⟨digit, hboxes, hsupp⟩ := PackedShapeDigits.exists_boxes (s := s) size hU hne
  let P := PackedRadialBins.toPacked h packingTaper packingTaper_window key hkey
    (fun j => ⟨D.eigenvalue j, (D.interval j).1, D.cutoff j⟩) D.unit D.full digit hboxes
  exact ⟨P, rfl, D.rank, hkey, hsupp⟩

/-- The bin construction and the retained clock packing apply uniformly
to every actual live key on all sufficiently large dyads. -/
theorem eventually_physicalPackedClock {c : Constants} {x : Realized c} {w : Field x}
    {f : Factors x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} :
    ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
      ∀ (U : Set Shape41), IsOpen U → U.Nonempty →
      ∃ P : Packed l.val, P.χ = packingTaper ∧
        (P.n : ℝ) ≤ 3 * r l.val.1 ^ 4 * reserve l.val / Real.pi ∧
        (∀ i, MemLp (P.key i) 2 volume) ∧ ∀ j l, tsupport (P.digit j l) ⊆ U := by
  filter_upwards [PackedRadialBins.eventually_margin (B := B)] with j hj l hl U hU hne
  exact exists_physicalPackedClock l.val (hj l hl) hU hne

end QG.Scalar.Microscopic
