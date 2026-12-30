import QG.Scalar.Fields.Probes.Moments.ResponseOccupiedCosine

/-! Keep the actual admitted and reserve components of the original inverse sine column. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Spectral

namespace QG.Scalar.Fields

open QG.Boson QG.Scalar.Microscopic
open QG.Canonical.BH.IdleLaw (Feed Live)
open QG.Canonical.BindingRanges (emissionPrice)
open RadialEmissionBank (PhysicalSources physicalLevel_energy)
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private energy_fixes_superset r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
open private response_projection_supported from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_initial_mixed_price_of_caps from QG.Scalar.Fields.Probes.Moments.ResponseInitialSineMoment
open private oldColumnEnergy_projection from QG.Scalar.Fields.Probes.Moments.ResponseOccupiedCosine

variable {c : Constants} {x : Realized c} {F : Barrier}
  {w : Field x} {J : ℝ} {f : Factors x} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b}
  (A : PhysicalStationaryOpening.Family B)
  (G : ∀ s : Live B, Feed p (A.table.atKey s))
  (windows : ∀ s : Live B, PhysicalPolygonResidualSupport.Windows s.val (G s).bodies.C)
  (S : PhysicalSources x)
  (actions : (PhysicalSelectedEmissionCopies.source A G windows S).PhysicalIntertwining)

private abbrev inputs :=
  PhysicalSelectedEmissionCopies.factorInputs A G windows S actions

/-- Each original sine component has both maximal graphs with the same
order-23/15 price measured against its own Hilbert norm. -/
theorem response_initial_sine_components_mixed_price
    (FockRows : Sectors x.H) (hF : x.F = FockRows.fock c.hbar) :
    ∃ C ≥ (1 : ℝ), ∀ (j : ℕ) (u : x.H.E) (side : Bool),
      let out := (inputs A G windows S actions).source.level 0 (j, side) u
      let price := C * r j ^ (23/15 : ℝ)
      ∃ z m, Graph ((FockRows.fock c.hbar).energy.power (1/2)) out z ∧
        ResponseMomentGraph FockRows 2 out m ∧ ‖z‖ ≤ price * ‖out‖ ∧ ‖m‖ ≤ price * ‖out‖ := by
  let E := inputs A G windows S actions
  let banks := PhysicalSelectedEmissionCopies.bank A G windows S actions
  obtain ⟨lo, hLo, hi, hHi, hAdmitted⟩ :=
    PhysicalPolygonEnergyProjection.source_admitted_bands A G windows S
  obtain ⟨M, hM, hMoment⟩ :=
    response_initial_sine_component_moment_support FockRows hF A G windows S actions
  let C := c.mass * hi
  have hHi₀ : 0 ≤ hi := by linarith
  have hC : 0 ≤ C := mul_nonneg mass_pos.le hHi₀
  have hCap j (u : x.H.E) (side : Bool) :
      ∀ᵐ e ∂x.F.energy.law (E.source.level 0 (j, side) u), e ≤ C * r j ^ (5/3 : ℝ) := by
    let v := E.source.level 0 (j, side) u
    let top := C * r j ^ (5/3 : ℝ)
    have hFixed : x.F.energy.P (Iic top) v = v := by
      cases side
      · change x.F.energy.P (Iic top) (E.source.level 0 (j, false) u) = _
        rw [E.defectLevel]
        apply energy_fixes_superset x measurableSet_Icc measurableSet_Iic _
          (physicalLevel_energy banks false 0 j u)
        intro e he
        refine he.2.trans ?_
        have hr := r_one_le j
        have hr' : r j ≤ r j ^ (5/3 : ℝ) := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr
            (show (1 : ℝ) ≤ 5/3 by norm_num)
        rw [show top = c.mass * (hi * r j ^ (5/3 : ℝ)) by dsimp [top, C]; ring]
        apply mul_le_mul_of_nonneg_left _ mass_pos.le
        calc
          emissionPrice false j + 1 = 8 * r j + 1 := rfl
          _ ≤ hi * r j := by nlinarith only [hHi, hr]
          _ ≤ _ := mul_le_mul_of_nonneg_left hr' hHi₀
      · exact energy_fixes_superset x measurableSet_Icc measurableSet_Iic
          (fun _ h => h.2) (hAdmitted 0 j u)
    have hSupp := response_projection_supported x.F.energy (F := Iic top) measurableSet_Iic v
    rw [hFixed] at hSupp
    exact hSupp
  obtain ⟨D, hD, hGraphs⟩ := response_initial_mixed_price_of_caps FockRows hF hC hM
    (fun j (u : x.H.E × Bool) => E.source.level 0 (j, u.2) u.1)
    (fun j u => hCap j u.1 u.2) (fun j u => hMoment j u.1 u.2)
  exact ⟨D, hD, fun j u side => hGraphs j (u, side)⟩

/-- The reserve lives in its literal dimensionful strip above 8r.
The overlap constant is one, uniformly in sector and shell tuple. -/
theorem response_initial_sine_reserve_carrier
    (FockRows : Sectors x.H) (hF : x.F = FockRows.fock c.hbar) :
    let D (j : ℕ) := Icc (c.mass * emissionPrice false j) (c.mass * (emissionPrice false j + 1))
    (∀ j, MeasurableSet (D j)) ∧
    (∀ j u, ((responseOldColumnEnergy c).spectral FockRows).P (D j)
      ((inputs A G windows S actions).source.level 0 (j, false) u) =
        (inputs A G windows S actions).source.level 0 (j, false) u) ∧
    (∀ (I : Finset ℕ) n (k : Shell n),
      ∑ j ∈ I, ‖ind (D j) ((responseOldColumnEnergy c).value n k)‖^2 ≤ 1) := by
  intro D
  let E := inputs A G windows S actions
  let l (j : ℕ) := c.mass * emissionPrice false j
  let u (j : ℕ) := c.mass * (emissionPrice false j + 1)
  have hm : 0 < c.mass := mass_pos
  have hBand : BandMultiplicity (fun j => Icc (l j) (u j)) ((1 : ℕ) : ℝ) :=
    ClockBlocks.dyadicBandMultiplicity l u (a := 8 * c.mass) (b := 9 * c.mass) (L := 1)
      (by positivity) (by norm_num; linarith) (fun j => by
        change 8 * c.mass * r j ≤ c.mass * (8 * r j)
        ring_nf; exact le_rfl) (fun j => by
        have hr := r_one_le j
        change c.mass * (8 * r j + 1) ≤ 9 * c.mass * r j
        nlinarith only [mul_le_mul_of_nonneg_left hr hm.le])
  have h : BandMultiplicity D 1 := by simpa only [D, l, u, Nat.cast_one] using hBand
  refine ⟨fun _ => measurableSet_Icc, ?_, ?_⟩
  · intro j v
    change ((responseOldColumnEnergy c).spectral FockRows).P (D j) (E.source.level 0 (j, false) v) = _
    rw [oldColumnEnergy_projection FockRows hF measurableSet_Icc, E.defectLevel]
    exact physicalLevel_energy (PhysicalSelectedEmissionCopies.bank A G windows S actions) false 0 j v
  · intro I n k
    let e := (responseOldColumnEnergy c).value n k
    refine (Finset.sum_le_sum fun j _ => ?_).trans (h I e)
    change ‖ind (D j) e‖^2 ≤ (D j).indicator (fun _ => (1 : ℝ)) e
    by_cases he : e ∈ D j <;> simp [ind, he]

end QG.Scalar.Fields
