import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalBlocks
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftedRow
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalMarkerFactor
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachedMarker

/-! Row support of the positioned chart of the actual physical coefficients. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base
open scoped Classical ENNReal

namespace QG.Scalar.Binding.MovingPositionedRowTest

open MovingFilling (size)
open MovingFillingFamilies
open MovingFieldBridge (raw ae_shell_iff raw_ae)
open MovingPhysicalMarkerFactor (OrderedShell)
open private Positioned from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling

set_option maxHeartbeats 1500000

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b} {C τ : ℝ}
  {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)
  {first : ℕ} (hN : 0 < N (rowCell a))
  (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)

private abbrev branchMeasure (t : ℕ) : Measure (OrderedShell a.val t) :=
  (volume : Measure (Shell t)).prod ((volume : Measure (Shell a.val.hardCount)).prod volume)

/-- A nonzero branch coefficient has scalar filling spins and gives the
frozen row tests on the positioned chart. -/
theorem ordered_branch_reads
    (h10 : 10 ≤ a.val.scaleIndex) (hτ : τ ≤ 1 / 2048)
    (hfloor : 2 + C ≤ a.val.scale ^ (1 / 10 : ℝ))
    (v : MovingCellCoefficients.State a.val c first (N (rowCell a))) (t : ℕ) :
    ∀ᵐ q ∂branchMeasure a t, ∀ (σ : Spins t) (ρ : Spins (size a.val)),
      raw x F a hN hmargin v t (size a.val) q σ ρ ≠ 0 →
      ρ = vacancyScalarSpin (size a.val) ∧
        (Positioned c a.val q.2.2 →
          let idx := MovingCanonicalRow.fillingIndex a.val
          MovingCanonicalRow.Reads p c q.1 q.2.1 (fun i => q.2.2 (idx (.inl i)))
            (fun i => q.2.2 (idx (.inr (.inr i))))
            (Body.momentum c (fun i => q.2.2 (idx (.inr (.inl i))))) σ) := by
  have hgraph := (ae_shell_iff (a := a.val)).mp
    (MovingPhysicalBlocks.graph_support x F a hN hmargin v) t (size a.val)
  apply ae_all_iff.mpr
  intro σ
  apply ae_all_iff.mpr
  intro ρ
  filter_upwards [hgraph σ ρ, raw_ae x F a hN hmargin v σ ρ] with q hsupport hraw hn
  have hs := (hsupport (fun he => hn (hraw.trans he))).support F a h10 rfl
  have hscalar : ρ = vacancyScalarSpin (size a.val) := funext hs.fillingScalar
  refine ⟨hscalar, fun hpos => ?_⟩
  obtain ⟨i, hi, _⟩ := hs.digit
  change MovingMarkerFilling.fill F c a (size a.val) i q.2.2 ρ ≠ 0 at hi
  rw [MovingMarkerFilling.fill_at_size, hscalar] at hi
  let B := F.bands (rowCell a)
  have hb : MovingFilling.Bands p a.val :=
    ⟨B.scale, B.fillingInterior, B.lowSecond, B.secondPrimary, B.primaryFilling, B.fillingHard⟩
  exact MovingShiftedRow.positioned_wave_reads h10 hs.domain.1 hs.domain.2.1
    hb F.constant_pos.le hτ hfloor hs.enlarged hs.hardRatios
    (F.bin_spec a i).2.2 hpos hi σ

open MovingAttachedMarker (residualCount primaryLast)
open MovingBlockSymmetrization (orderedCoefficient)
open private appendBlocks appendBlocks_at from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization
open private primaryLast_ae primaryLast_slots residualIndex digitIndex secondaryIndex fillingSlot
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachedMarker

private theorem residual_slots {V : Type*} (a : Cell) {t : ℕ}
    (k : Fin (residualCount a t + 3) → V)
    (q : (Fin t → V) × (Fin a.hardCount → V) × (Fin (size a) → V))
    (hq : appendBlocks t a.hardCount (size a) q = k ∘ primaryLast a t) :
    Fin.append q.1 (Fin.append q.2.1 (Fin.append
      (fun i => q.2.2 (MovingCanonicalRow.fillingIndex a (.inl i)))
      (fun i => q.2.2 (MovingCanonicalRow.fillingIndex a (.inr (.inr i)))))) =
      k ∘ Fin.castAdd 3 := by
  obtain ⟨ht, hh, hd, hs, _⟩ := primaryLast_slots a k q hq
  funext j
  obtain ⟨i, rfl⟩ := (residualIndex a t).surjective j
  change appendBlocks t a.hardCount (a.scaleIndex ^ 8 * 2 + 3)
    (q.1, q.2.1, Fin.append
      (fun i => q.2.2 (MovingCanonicalRow.fillingIndex a (.inl i)))
      (fun i => q.2.2 (MovingCanonicalRow.fillingIndex a (.inr (.inr i)))))
    (residualIndex a t i) = k (Fin.castAdd 3 (residualIndex a t i))
  rw [appendBlocks_at]
  rcases i with i | (i | i)
  · exact ht i
  · exact hh i
  · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    rcases i with i | i
    · have h := hd (finProdFinEquiv.symm i)
      change q.2.2 (MovingCanonicalRow.fillingIndex a (.inl i)) =
        k (Fin.castAdd 3 (residualIndex a t
          (.inr (.inr (Fin.castAdd 3 (finProdFinEquiv (finProdFinEquiv.symm i))))))) at h
      simp only [Equiv.apply_symm_apply] at h
      simpa only [Sum.elim_inr, finSumFinEquiv_apply_left, Fin.append_left] using h
    · have h := hs i
      change q.2.2 (MovingCanonicalRow.fillingIndex a (.inr (.inr i))) =
        k (Fin.castAdd 3 (residualIndex a t (.inr (.inr (Fin.natAdd _ i))))) at h
      simpa only [Sum.elim_inr, finSumFinEquiv_apply_right, Fin.append_right] using h

private theorem append_const {V : Type*} {n l : ℕ} (v : V) :
    Fin.append (fun _ : Fin n => v) (fun _ : Fin l => v) = fun _ => v := by
  funext i
  exact Fin.addCases
    (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i

/-- The nonzero primary-last chart satisfies the frozen row test. The price
set is the full real line. -/
theorem primaryLast_row
    (h10 : 10 ≤ a.val.scaleIndex) (hτ : τ ≤ 1 / 2048)
    (hfloor : 2 + C ≤ a.val.scale ^ (1 / 10 : ℝ))
    (v : MovingCellCoefficients.State a.val c first (N (rowCell a))) (t : ℕ) :
    ∀ᵐ k : Shell (residualCount a.val t + 3) ∂volume, ∀ σ,
      MovingShiftedRow.positionedChart c a.val
        (orderedCoefficient (raw x F a hN hmargin v t (size a.val)))
        (k ∘ primaryLast a.val t) (σ ∘ primaryLast a.val t) ≠ 0 →
      let y := k ∘ Fin.natAdd (residualCount a.val t)
      let z := k ∘ Fin.castAdd 3
      Body.row p c a.val.scale true true (Body.momentum c y) z (σ ∘ Fin.castAdd 3) ∧
        Body.price p c a.val.scale true z ∈ (Set.univ : Set ℝ) := by
  apply primaryLast_ae (a := a.val) (t := t)
  filter_upwards [ordered_branch_reads x F a hN hmargin h10 hτ hfloor v t] with q hq σ hn
  let k := appendBlocks t a.val.hardCount (size a.val) q ∘ (primaryLast a.val t).symm
  have hK : appendBlocks t a.val.hardCount (size a.val) q = k ∘ primaryLast a.val t := by
    funext j
    simp [k, Function.comp_apply]
  obtain ⟨s, hs⟩ := (appendBlocks t a.val.hardCount (size a.val)).surjective
    (σ ∘ primaryLast a.val t)
  change MovingShiftedRow.positionedChart c a.val
    (orderedCoefficient (raw x F a hN hmargin v t (size a.val)))
    (k ∘ primaryLast a.val t) (σ ∘ primaryLast a.val t) ≠ 0 at hn
  rw [← hK, ← hs] at hn
  have htail : MovingShiftedRow.fillingTail a.val
      (appendBlocks t a.val.hardCount (size a.val) q) = q.2.2 := by
    funext j
    change (Fin.append q.1 (Fin.append q.2.1 q.2.2)) (Fin.natAdd t (Fin.natAdd a.val.hardCount j)) = _
    rw [Fin.append_right, Fin.append_right]
  unfold MovingShiftedRow.positionedChart at hn
  rw [htail] at hn
  have hpos : Positioned c a.val q.2.2 := by
    by_contra h
    exact hn (ite_eq_right h)
  have hu : orderedCoefficient (raw x F a hN hmargin v t (size a.val))
      (appendBlocks t a.val.hardCount (size a.val) q)
      (appendBlocks t a.val.hardCount (size a.val) s) ≠ 0 := fun he =>
    hn (by rw [ite_eq_left hpos, he, zero_div])
  simp only [orderedCoefficient, Equiv.symm_apply_apply] at hu
  split at hu
  · rename_i hh
    obtain ⟨hscalar, hread⟩ := hq s.1 s.2.2 hu
    have hmomentum := congrArg (Body.momentum c)
      (funext (primaryLast_slots a.val k q hK).2.2.2.2)
    have hres := residual_slots a.val k q hK
    have hspins := residual_slots a.val σ s hs
    rw [hh, hscalar] at hspins
    simp only [vacancyScalarSpin, append_const] at hspins
    have hrow := (hread hpos).row
    refine ⟨?_, Set.mem_univ _⟩
    change Body.row p c a.val.scale true true
      (Body.momentum c (k ∘ Fin.natAdd (residualCount a.val t))) (k ∘ Fin.castAdd 3)
      (σ ∘ Fin.castAdd 3)
    exact hmomentum ▸ hres ▸ hspins ▸ hrow
  · exact (hu rfl).elim

/-- The full positioned factor in the form used by shifted-row membership. -/
theorem positioned_factor
    (h10 : 10 ≤ a.val.scaleIndex) (hτ : τ ≤ 1 / 2048)
    (hfloor : 2 + C ≤ a.val.scale ^ (1 / 10 : ℝ))
    (v : MovingCellCoefficients.State a.val c first (N (rowCell a))) (t : ℕ) :
    ∃ (π : Equiv.Perm (Fin (residualCount a.val t + 3))) (g : Space3 → Sector (residualCount a.val t)),
      (fun k σ => (MovingAttachedMarker.chartSize a.val t ▸ MovingShiftedRow.positionedChart c a.val
        (orderedCoefficient (raw x F a hN hmargin v t (size a.val))) :
          Sector (residualCount a.val t + 3)) (k ∘ π) (σ ∘ π)) =ᵐ[volume]
      MovingShiftedRow.orderedTerm p c a.val.scale true true Set.univ g := by
  have hfill := (ordered_branch_reads x F a hN hmargin h10 hτ hfloor v t).mono
    (fun _ hq σ ρ hn => (hq σ ρ hn).1)
  obtain ⟨g, hg⟩ := MovingAttachedMarker.primaryLast_orderedTerm x F a hN hmargin v t hfill
    (primaryLast_row x F a hN hmargin h10 hτ hfloor v t)
  exact ⟨MovingAttachedMarker.primaryLastPerm a.val t, g, hg⟩

end QG.Scalar.Binding.MovingPositionedRowTest
