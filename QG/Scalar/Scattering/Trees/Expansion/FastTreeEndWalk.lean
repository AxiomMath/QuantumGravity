import QG.Scalar.Scattering.Trees.Expansion.FastTreeClock
import QG.Scalar.Scattering.Trees.Expansion.FastTreeFinite
import QG.Scalar.Scattering.Trees.Expansion.FastTreeColourWalk

/-! The freely timed finite end has an ordered walk of its coefficient degree. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

private theorem fastTreeEndWalk_timed_congr {n : ℕ} (t : ℝ) {u v : Sector n}
    (h : u =ᵐ[volume] v) : labTimedSector t u =ᵐ[volume] labTimedSector t v := by
  filter_upwards [h] with k hk
  funext i
  simp only [labTimedSector, hk]

private theorem fastTreeEndWalk_timed_symm {n : ℕ} (t : ℝ) (u : Sector n) :
    labTimedSector t (symmetrize u) = symmetrize (labTimedSector t u) := by
  funext k i
  simp only [labTimedSector, symmetrize, total_perm, ← Finset.mul_sum, mul_div_assoc]

/-- The finite end is a sum of walks of the given coefficient degree in the freely timed frame. -/
theorem DatedFlightColumns.finiteEnd_walk
    {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H}
    {n : ℕ} {gap : RareGapCut}
    (D : ∀ l : Fin n → MarkKind, DatedFlightColumns z S T l)
    (hF : x.F = S.fock c.hbar) (K : ℕ) (B : ℕ → Fin 2 → Op x.H)
    (V : Fin 2 → FastTreeVertex) (β : Fin 2 → ℂ)
    (hB : ∀ b j, (V b).Realizes S c (lateShear c).cut gap j (β b) (B j b))
    {L r : ℕ → ℝ} (Y : ∀ j, DatedResidueFamily z n (L j) (r j))
    (t : ℕ → ℝ) (U : ℕ → Sector n) (hu : ∀ j, Ordered (cartesian c (U j)))
    (hshear : ∀ (l : Fin n → MarkKind) (k m : ℕ),
      FastTreeWalk c gap (fun j (_ : Unit) => labTimedSector (t j) (cartesian c (U j))) k
        (fun j _ => S.wave m ((D l).C k (t j) ((Y j l).forward.act (U j)))))
    (i : EndKind n) (k m : ℕ) :
    FastTreeWalk c gap (fun j (_ : Unit) => labTimedSector (t j) (cartesian c (U j))) k
      (fun j _ => S.wave m (x.F.free (t j) (finiteEnd D K (B j) (Y j) i (t j) (U j) k))) := by
  let X := fun j (_ : Unit) => labTimedSector (t j) (cartesian c (U j))
  change ∀ l k m, FastTreeWalk c gap X k
    (fun j _ => S.wave m ((D l).C k (t j) ((Y j l).forward.act (U j)))) at hshear
  change FastTreeWalk c gap X k
    (fun j _ => S.wave m (x.F.free (t j) (finiteEnd D K (B j) (Y j) i (t j) (U j) k)))
  cases i with
  | some l =>
    simp only [finiteEnd, map_sum, DatedPath.finiteColumn, delay_free_cancel]
    apply FastTreeWalk.wave_sum
    intro e he
    obtain ⟨hel, hes⟩ := Finset.mem_filter.mp he
    have hk : e.shear + e.first + e.second = k := by
      simpa only [DatedPath.weight, DatedPath.cubics, hes, Finset.card_empty, mul_zero, add_zero]
        using ((DatedPath.mem_layer e).mp hel).2
    rw [← hk]
    exact FastTreeWalk.colour hF (hB 1)
      (fun l' => FastTreeWalk.colour hF (hB 0) (hshear l e.shear) K e.first l') K e.second m
  | none =>
    cases k with
    | zero =>
      simp only [finiteEnd]
      by_cases hm : m = n
      · subst m
        apply (FastTreeWalk.start (c := c) (D := gap) (u := X)).symm.congr
        intro j _
        have hw : S.wave n (p.inject n (U j)) =ᵐ[volume] symmetrize (cartesian c (U j)) := by
          change (S.fock c.hbar).wave n (p.inject n (U j)) =ᵐ[volume] _
          rw [← hF]
          exact p.same n (U j) (hu j)
        have ht := (fastTreeClock_wave hF (t j) n (p.inject n (U j))).trans
          (fastTreeEndWalk_timed_congr (t j) hw)
        rw [fastTreeEndWalk_timed_symm] at ht
        exact ht.symm
      · apply FastTreeWalk.zero.congr
        intro j _
        have hw : S.wave m (p.inject n (U j)) =ᵐ[volume] 0 := by
          change (S.fock c.hbar).wave m (p.inject n (U j)) =ᵐ[volume] 0
          rw [← hF]
          exact p.others n (U j) (hu j) m (Ne.symm hm)
        have ht := (fastTreeClock_wave hF (t j) m (p.inject n (U j))).trans
          (fastTreeEndWalk_timed_congr (t j) hw)
        refine EventuallyEq.trans ?_ ht.symm
        exact .of_forall fun q => by
          funext a
          simp only [labTimedSector, Pi.zero_apply, mul_zero]
    | succ k =>
      simpa only [finiteEnd, Nat.succ_ne_zero, ite_false, map_zero] using
        (FastTreeWalk.wave_zero (c := c) (D := gap) (u := X) (d := k+1) S m)

end QG.Scalar.Scattering
