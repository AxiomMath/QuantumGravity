import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator

/-! The translated uncut contact is the physical two-removal pairing. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Oscillator QG.Spectral

open private countAnnihilation_other from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private countSpatial from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
open private countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

private theorem wickPhysicalRemoval_sector {H : Hilbert} (S : Sectors H)
    (m : ℕ) {p : Removal.Modes 1 → ℂ} (hp : MemLp p 2 (Removal.dm 1)) (v : H.E) :
    countNumberSector S m (relativeEntry_countAnnihilation S m hp v) =
      relativeEntry_countAnnihilation S m hp v := by
  apply S.ext
  intro n
  let w := relativeEntry_countAnnihilation S m hp v
  have h := ShellObservable.number.spectral_event S {(m : ℝ)} (measurableSet_singleton _) n w
  by_cases hn : n = m
  · subst n
    filter_upwards [h] with k hk
    exact hk.trans (by simp [ShellObservable.number, w])
  · have hw := countAnnihilation_other S m n hn hp v
    filter_upwards [h, hw] with k hk hkw
    change S.wave n (((ShellObservable.number.spectral S).P {(m : ℝ)}) w) k = S.wave n w k
    rw [hk, show S.wave n w k = _ from hkw]
    split <;> rfl

private theorem wickSpatial_cancel {H : Hilbert} (S : Sectors H) (hbar : ℝ)
    (b : Space3) (v : H.E) : countSpatial S hbar b (countSpatial S hbar (-b) v) = v := by
  rw [countSpatial, countSpatial, translations_add,
    show ((0, -b) + (0, -(-b)) : Four) = 0 by simp, translations_zero]

private theorem wickSpatial_inner {H : Hilbert} (S : Sectors H) (hbar : ℝ)
    (b : Space3) (u v : H.E) :
    ⟪u, countSpatial S hbar b v⟫_ℂ = ⟪countSpatial S hbar (-b) u, v⟫_ℂ := by
  calc
    _ = ⟪countSpatial S hbar b (countSpatial S hbar (-b) u), countSpatial S hbar b v⟫_ℂ := by
      rw [wickSpatial_cancel]
    _ = _ := (countSpatial S hbar b).inner_map_map _ _

/-- The uncut middle creator on input sector `m` equals the translated
adjoint removal. In the full matrix element this yields two removals of
the output vector and one removal of the input, with their original
sectors and spectator carrier. -/
theorem relativeEntry_wickOccupation_uncutContact {H : Hilbert} (S : Sectors H)
    {hbar : ℝ} (hh : hbar ≠ 0) {d : ℕ}
    (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (m cap : ℕ) (hm : m ≤ cap) (i j k : Fin d) (u v : H.E) (b : Space3) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    let L := relativeEntry_countAnnihilation S (m+1) (relativeEntry_countProbe_memLp (he i) b)
    let R := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp (he k) b)
    let J := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp (he j) b)
    ⟪L u, countMiddleTranslate S hbar (relativeEntry_countMiddle T cap j (fun _ => 1)) b (R v)⟫_ℂ =
      ⟪J (L u), R v⟫_ℂ := by
  intro T L R J
  let U := countSpatial S hbar b
  let U' := countSpatial S hbar (-b)
  let M := relativeEntry_countMiddle T cap j (fun _ => 1)
  let A (l : Fin d) := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp (he l) 0)
  have hR : R v = U (A k (U' v)) := relativeEntry_countAnnihilation_spatial S hh m (he k) v b
  have hJ : J (L u) = U (A j (U' (L u))) :=
    relativeEntry_countAnnihilation_spatial S hh m (he j) (L u) b
  have hM : M (A k (U' v)) = (A j).adjoint (A k (U' v)) := by
    have h := DFunLike.congr_fun (relativeEntry_wickOccupation_uncutCreator S e he ho m cap hm j)
      (A k (U' v))
    change M (countNumberSector S m (A k (U' v))) = (A j).adjoint (A k (U' v)) at h
    rwa [wickPhysicalRemoval_sector] at h
  change ⟪L u, U (M (U' (R v)))⟫_ℂ = ⟪J (L u), R v⟫_ℂ
  rw [hR, hJ, show U' (U (A k (U' v))) = A k (U' v) from by
    simpa only [neg_neg] using wickSpatial_cancel S hbar (-b) (A k (U' v)),
    hM, show ⟪U (A j (U' (L u))), U (A k (U' v))⟫_ℂ =
      ⟪A j (U' (L u)), A k (U' v)⟫_ℂ from U.inner_map_map _ _]
  rw [wickSpatial_inner, ContinuousLinearMap.adjoint_inner_right]

end QG.Scalar.Fields
