import QG.Scalar.Scattering.Reserves.FittedFibreEnvelopeSections
import QG.Scalar.Scattering.Reserves.ReserveLargeAssembly

/-! Localized physical reserve columns belong to their exact canonical lanes. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.Canonical
open scoped Classical ENNReal

namespace QG.Scalar.Scattering

open CellReserve RadialDelay LogMass CellProfiles
open private fourSection_wave from QG.Scalar.Scattering.Reserves.FittedFibreEnvelopeSections
open private cartesian_reserveProfile_cut from QG.Scalar.Scattering.Reserves.FittedFibreEnvelopeRange
open private reserveOccupationShell reserveOccupationSpin from QG.Scalar.Scattering.Reserves.ReserveHalfFibreColumns
open private reserveShellCongr from QG.Scalar.Scattering.Reserves.ReserveAxialMultiplicity

private theorem tensorRange_relabel {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j a b : ℕ}
    {x : Realized c} {p : Profile c M ϑ j} {shapes : Space3 → Set (Shell b)} {v : x.H.E}
    (hab : a = b) (hv : tensorRange x p (fun P => reserveShellCongr hab ⁻¹' shapes P) v) :
    tensorRange x p shapes v := by
  subst b
  exact hv

/-- A finite-measure section of a four-particle column belongs to the chosen
active four-particle lane. -/
theorem exists_fieldFourReserveSection {c : Constants} {M : UpperMesh} (x : Realized c)
    (C : Blocks M) (ϑ : Cutoff) (hres : 1 ≤ C.Eres) (j : ℕ) (hj : C.active j)
    (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) {B : Set Space3}
    (hB : MeasurableSet B) (hEligible : B ⊆ {P | eligible c M j P}) (hFin : volume B < ⊤) :
    let V := physicalReserveData x C ϑ hres
    ∃ v : trialPositive x, v.val ∈ V.fourSpace j ∧
      ∀ᵐ P : Space3 ∂volume, trialPositiveBundle x v P =
        B.indicator (fourReserveInternalColumn c M ϑ j right s odd k) P := by
  let V := physicalReserveData x C ϑ hres
  obtain ⟨v, hFour, hBundle⟩ := exists_fourReservePhysicalSection x M ϑ j right s odd k hB hEligible hFin
  have hWave := fourSection_wave x M ϑ j right s odd k hB hEligible hFin v hBundle
  have hN : x.F.number.P {(4 : ℝ)} v.val = v.val := congrArg Subtype.val hFour
  let u := fourReserveShapeColumn right s odd k
  have hRange : tensorRange x (fourProfile c M ϑ j) (fun _ => unitShapes 4) v.val := by
    refine ⟨?_, fun P q => if P ∈ B then (Complex.I ^ s) • u P q else 0, ?_, ?_⟩
    · intro l hl
      have hne : (l : ℝ) ≠ 4 := by exact_mod_cast hl
      have hw := x.F.count {(4 : ℝ)} (measurableSet_singleton _) l v.val
      rw [hN] at hw
      exact hw.mono fun q hq => by
        change x.F.wave l v.val q = (0 : Spins l → ℂ)
        simpa only [mem_singleton_iff, hne, ite_false] using hq
    · intro P q hq
      simp only [u, fourReserveShapeColumn_support right s odd k P q hq, smul_zero, ite_self]
    · refine hWave.trans (ae_of_all _ fun q => ?_)
      rw [cartesian_reserveProfile_cut (n := 2)]
      rfl
  have hLane := ((V.four j hj).lane.exactRange v.val).mpr hRange
  refine ⟨v, ?_, hBundle⟩
  change v.val ∈ V.fourSpace j
  rw [Data.fourSpace, dite_eq_left (show V.blocks.active j from hj)]
  exact hLane

local notation "count[" m "]" => (2 + (m + 1)) + 1

/-- A finite-measure section of a large-count column belongs to the chosen
active large-count lane. -/
theorem exists_fieldLargeReserveSection {c : Constants} {M : UpperMesh} (x : Realized c)
    (C : Blocks M) (ϑ : Cutoff) (hres : 1 ≤ C.Eres) (j m : ℕ)
    (hj : C.active j) (hm : (C.d j)^8 < (m : ℝ))
    (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) {B : Set Space3}
    (hB : MeasurableSet B) (hEligible : B ⊆ {P | eligible c M j P}) (hFin : volume B < ⊤) :
    let V := physicalReserveData x C ϑ hres
    ∃ v : trialPositive x, v.val ∈ V.largeSpace j m ∧
      ∀ᵐ P : Space3 ∂volume, trialPositiveBundle x v P =
        B.indicator (largeReserveInternalColumn (c := c) C ϑ j m right s odd k) P := by
  let V := physicalReserveData x C ϑ hres
  have hfloor := reserve_threshold_floor C hres j hj
  obtain ⟨v, hw, hz, hBundle⟩ := exists_largeReservePhysicalSection x C ϑ j m right s odd k hfloor
    hB hEligible hFin
  let p := largeProfile c M ϑ j m
  let u : Space3 → Shell count[m] → Spins count[m] → ℂ := reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k
  have hcount : count[m] = m+4 := by omega
  let shapes := reserveLargeShapes (c := c) C ϑ j m
  have hRange : tensorRange x p shapes v.val := by
    apply tensorRange_relabel hcount
    refine ⟨hz, fun P q => if P ∈ B then (Complex.I ^ s) • u P q else 0, ?_, ?_⟩
    · intro P q hq
      by_cases hP : P ∈ B
      · have hside : reserveHalfShapes (c := c) C ϑ j m right P ⊆ shapes P := by
          change _ ⊆ reserveLargeShapes (c := c) C ϑ j m P
          rw [← (reserveHalfShapes_partition (c := c) (ϑ := ϑ) (j := j) (m := m) C P).2]
          cases right
          · exact subset_union_left
          · exact subset_union_right
        have hq' : reserveOccupationShell m q ∉ reserveHalfShapes (c := c) C ϑ j m right P :=
          fun h => hq (hside h)
        have hu : u P q = 0 := by
          have hZero := (reserveHalfAxialColumn_properties (c := c) C ϑ j m hfloor
            right s odd k P (hEligible hP)).1 _ hq'
          funext i
          change (reserveHalfAxialColumn (c := c) C ϑ j m right s odd k P
            (reserveOccupationShell m q)).ofLp (reserveOccupationSpin m i) = 0
          rw [hZero]
          rfl
        simp only [ite_eq_left hP, hu, smul_zero]
      · simp only [ite_eq_right hP]
    · refine hw.trans (ae_of_all _ fun q => ?_)
      exact (cartesian_reserveProfile_cut (n := (m + 1) + 1) p u B (Complex.I ^ s) q).symm
  have hLane := ((V.large j m hj hm).lane.exactRange v.val).mpr hRange
  refine ⟨v, ?_, hBundle⟩
  change v.val ∈ V.largeSpace j m
  rw [Data.largeSpace, dite_eq_left (show V.blocks.active j ∧ (V.blocks.d j)^8 < (m : ℝ)
    from ⟨hj, hm⟩)]
  exact hLane

end QG.Scalar.Scattering
