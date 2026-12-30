import QG.Canonical.BlackHoles.TravelSplit
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedRead
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingShortFlight

/-! The change in the free centre phase acts only on the travelling insert. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.ReleasedColumn (TravelSplit chartSupported travelChart)
open QG.Canonical.SpatialInput (translate)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedFreeShift

open private wave_bounded from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingShortFlight
open private right_pull_mul from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedRead

variable {c : Constants} {x : Realized c} {j : ℕ} {S : Split x.H x.H x.H}
    (T : TravelSplit x j S) {R u : ℝ} {X Y : Space3} {U V : Unitary x.H x.H}

private theorem band_character (Y : Space3) {n : ℕ} (k : Shell n)
    (hk : ∀ i, outerBand R (frequency c (k i))) :
    character c.hbar (0, c.length • Y) (freeTotal c.hbar k) =
      cis (-⟪Y, momentumBand c R k⟫_ℝ) := by
  have hband : momentumBand c R k = c.length • ∑ i, k i := by
    simp only [momentumBand, hk, ite_true, Finset.smul_sum]
  have harg : (0 * (freeTotal c.hbar k).1 - ⟪c.length • Y, (freeTotal c.hbar k).2⟫_ℝ) / c.hbar =
      -⟪Y, momentumBand c R k⟫_ℝ := by
    rw [hband, QG.Boson.freeTotal_space, ← Finset.smul_sum]
    simp only [zero_mul, zero_sub, real_inner_smul_left, real_inner_smul_right]
    field_simp [c.quantum.ne']
  exact congrArg cis harg

private theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Changing the centre from `X - Y` to `X` adds the original physical
translation by `Y` on the full travelling Fock factor. -/
theorem insert_shift
    (hchart : ∀ k ∈ travelChart c j, outerBand R (frequency c k))
    (hU : ∀ v, freePhase x R u X v (U v))
    (hV : ∀ v, freePhase x R u (X - Y) v (V v)) (t : T.band.E) :
    U (T.insert t) = translate x Y (V (T.insert t)) := by
  have ht : chartSupported x j (T.insert t) := by
    have ht' : T.insert t ∈ Set.range T.insert := ⟨t, rfl⟩
    simpa only [T.bandRange, Set.mem_ofPred_eq] using ht'
  let F := x.F
  let sectors : QG.Boson.Sectors x.H := ⟨F.wave, F.valid, F.inner, F.full⟩
  apply sectors.ext
  intro n
  change x.F.wave n (U (T.insert t)) =ᵐ[volume]
    x.F.wave n (translate x Y (V (T.insert t)))
  have htranslate := wave_bounded x (QG.Recognition.charBB c.hbar (0, c.length • Y))
    n (V (T.insert t))
  filter_upwards [hU (T.insert t) n, hV (T.insert t) n, htranslate, ht n] with k hu hv hy hk
  funext a
  rw [hu a, show translate x Y (V (T.insert t)) =
    x.F.charge.bounded (character c.hbar (0, c.length • Y)) (V (T.insert t)) from rfl, hy]
  simp only [Pi.smul_apply, smul_eq_mul, hv a]
  by_cases hs : ∃ i, k i ∉ travelChart c j
  · simp only [hk hs, Pi.zero_apply, mul_zero]
  · have hb (i : Fin n) : outerBand R (frequency c (k i)) :=
      hchart _ (not_not.mp (fun hi => hs ⟨i, hi⟩))
    rw [band_character Y k hb, ← mul_assoc, ← cis_add]
    congr 2
    rw [inner_sub_left]
    ring

/-- The same shift applies after regrouping any two matching premodulation
columns, with the translation acting on the right factor. -/
theorem regroup_shift
    (hchart : ∀ k ∈ travelChart c j, outerBand R (frequency c k))
    (hU : ∀ v, freePhase x R u X v (U v))
    (hV : ∀ v, freePhase x R u (X - Y) v (V v))
    {W W' Z Z' : Op x.H} (hZ : T.modulates U W Z) (hZ' : T.modulates V W' Z')
    {v v' : x.H.E} (hbefore : S.right.pull W v = S.right.pull W' v') :
    T.regroup (S.right.pull Z v) = S.right.pull (translate x Y) (T.regroup (S.right.pull Z' v')) := by
  have hmod := T.modulationOnCarrier hZ v
  obtain ⟨A, hA, _⟩ := hZ
  have hAV (t : T.band.E) : T.insert (unitaryOp A t) =
      (translate x Y * unitaryOp V) (T.insert t) :=
    (hA t).trans (insert_shift T hchart hU hV t)
  have hregroup (a : x.H.E) : S.right.pull (unitaryOp U) (T.regroup a) =
      S.right.pull (translate x Y * unitaryOp V) (T.regroup a) :=
    (T.onTravel (unitaryOp A) (unitaryOp U) hA a).symm.trans
      (T.onTravel (unitaryOp A) (translate x Y * unitaryOp V) hAV a)
  rw [hmod, T.modulationOnCarrier hZ' v', hbefore, hregroup, ← right_pull_mul, mul_apply_eq_comp]

end QG.Scalar.Binding.OccupiedFreeShift
