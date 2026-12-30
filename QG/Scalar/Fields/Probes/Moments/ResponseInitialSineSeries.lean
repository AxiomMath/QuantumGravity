import QG.Scalar.Fields.Probes.Moments.ResponseInitialSineComponents
import QG.Scalar.Fields.Probes.Moments.ResponseInitialAdmittedCarrier
import QG.Scalar.Fields.Probes.Moments.ResponseInitialAdmittedSeries

/-! Sum the actual completed sine columns in both graphs of the initial cut. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Spectral

namespace QG.Scalar.Fields

open QG.Boson QG.Scalar.Microscopic
open QG.Canonical.BH.IdleLaw (Feed Live)
open RadialEmissionBank (PhysicalSources FactorInputs)
open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
open private response_moment_graph_spectral from QG.Scalar.Fields.Probes.Moments.ResponseMomentGraphCut
open private graph_add from QG.Scalar.Scattering.Radial.RadialTranslateComposition

set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- The admitted row and the physical reserve use their own supports.
Their graph norms together are paid by the square budget of the
unseparated completed sine columns. -/
theorem response_initial_dyad_series
    {w : Field x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {b : Radius} {p : Body.Calibration b}
    (A : PhysicalStationaryOpening.Family B)
    (G : ∀ s : Live B, Feed p (A.table.atKey s))
    (windows : ∀ s : Live B, PhysicalPolygonResidualSupport.Windows s.val (G s).bodies.C)
    (S : PhysicalSources x)
    (actions : (PhysicalSelectedEmissionCopies.source A G windows S).PhysicalIntertwining)
    (FockRows : Sectors x.H) (hF : x.F = FockRows.fock c.hbar) :
    let E := PhysicalSelectedEmissionCopies.factorInputs A G windows S actions
    ∃ C ≥ (0 : ℝ), ∀ (v : ℕ → x.H.E) (R : ℝ), 0 ≤ R →
      (∀ j, E.source.level 0 (j, true) (v j) + E.source.level 0 (j, false) (v j) = v j) →
      (∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ (23/15 : ℝ) * ‖v j‖)^2 ≤ R^2) →
      ∃ V z m, HasSum v V ∧ Graph ((FockRows.fock c.hbar).energy.power (1/2)) V z ∧
        ResponseMomentGraph FockRows 2 V m ∧ ‖z‖ + ‖m‖ ≤ C * R := by
  intro E
  obtain ⟨K, hK, hGraph⟩ :=
    response_initial_sine_components_mixed_price A G windows S actions FockRows hF
  obtain ⟨hD, hFix, hOverlap⟩ :=
    response_initial_sine_reserve_carrier A G windows S actions FockRows hF
  refine ⟨4 * K, by positivity, ?_⟩
  intro v R hR hParts hSquare
  let weight (j : ℕ) := K * r j ^ (23/15 : ℝ)
  let budget (j : ℕ) := (weight j * ‖v j‖)^2
  have hWeight j : 1 ≤ weight j :=
    one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow (r_one_le j) (by norm_num))
  have hFinite (I : Finset ℕ) : ∑ j ∈ I, budget j ≤ (K * R)^2 := by
    calc
      _ = K^2 * ∑ j ∈ I, (r j ^ (23/15 : ℝ) * ‖v j‖)^2 := by
        simp only [budget, weight, mul_assoc, mul_pow, Finset.mul_sum]
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hSquare I) (sq_nonneg _)
  have hBudget : Summable budget := summable_of_sum_le (fun j => sq_nonneg _) hFinite
  have hTotal : Real.sqrt (∑' j, budget j) ≤ K * R := by
    have h := Real.sqrt_le_sqrt (Real.tsum_le_of_sum_le (fun j => sq_nonneg (weight j * ‖v j‖)) hFinite)
    rwa [Real.sqrt_sq (mul_nonneg (zero_le_one.trans hK) hR)] at h
  let a (j : ℕ) := E.source.level 0 (j, true) (v j)
  let e (j : ℕ) := E.source.level 0 (j, false) (v j)
  have hComponent j side : ‖E.source.level 0 (j, side) (v j)‖ ≤ ‖v j‖ := by
    have hProj := E.source.projection 0 (j, side)
    have hP := IsStarProjection.norm_le _ ⟨hProj.2, hProj.1⟩
    exact ((E.source.level 0 (j, side)).le_of_opNorm_le hP (v j)).trans_eq (one_mul _)
  have hAdmitted j := hGraph j (v j) true
  choose za ma hza hma hzaN hmaN using hAdmitted
  obtain ⟨hAdmittedApart, hZApart, hMApart⟩ :=
    response_admitted_level_graph_orthogonality A G windows FockRows hF v za ma hza hma
  have hToBudget (j : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ weight j * ‖a j‖) :
      t^2 ≤ budget j := pow_le_pow_left₀ ht
    (ht'.trans (mul_le_mul_of_nonneg_left (hComponent j true) (zero_le_one.trans (hWeight j)))) 2
  obtain ⟨haSum, zA, mA, hzA, hmA, hNA⟩ :=
    response_admitted_moment_series FockRows a za ma budget hAdmittedApart hZApart hMApart hBudget
      (fun j => hToBudget j _ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) (hWeight j)))
      (fun j => ⟨hza j, hToBudget j _ (norm_nonneg _) (hzaN j)⟩)
      (fun j => ⟨hma j, hToBudget j _ (norm_nonneg _) (hmaN j)⟩)
  have hReserveBudget (j : ℕ) : (weight j * ‖e j‖)^2 ≤ budget j :=
    pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans (hWeight j)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hComponent j false) (zero_le_one.trans (hWeight j))) 2
  obtain ⟨heSum, zE, mE, hzE, hmE, hNE⟩ :=
    response_retained_moment_series FockRows (hbar := c.hbar) (fun _ => responseOldColumnEnergy c) _ hD
      zero_le_one hOverlap e (fun j => hFix j (v j)) weight hWeight
      (hBudget.of_nonneg_of_le (fun _ => sq_nonneg _) hReserveBudget)
      (fun j => hGraph j (v j) false)
  have hE : Real.sqrt (∑' j, (weight j * ‖e j‖)^2) ≤ K * R :=
    (Real.sqrt_le_sqrt (Summable.tsum_le_tsum hReserveBudget
      (hBudget.of_nonneg_of_le (fun _ => sq_nonneg _) hReserveBudget) hBudget)).trans hTotal
  have hJoin := (haSum.hasSum.add heSum.hasSum).congr_fun (fun j => (hParts j).symm)
  refine ⟨_, zA + zE, mA + mE, hJoin, graph_add hzA hzE, ?_, ?_⟩
  · apply (response_moment_graph_spectral FockRows 2 _ _).mpr
    exact graph_add ((response_moment_graph_spectral FockRows 2 _ _).mp hmA)
      ((response_moment_graph_spectral FockRows 2 _ _).mp hmE)
  · rw [mul_assoc]
    simp only [Real.sqrt_one, mul_one] at hNE
    linarith only [norm_add_le zA zE, norm_add_le mA mE, hNA, hNE,
      mul_le_mul_of_nonneg_left hTotal (by norm_num : (0 : ℝ) ≤ 2),
      mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 2)]

/-- The two physical dyad projections control every completed clock
column, including implementations which use a separately registered bank. -/
theorem response_initial_second_series
    {w : Field x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {b : Radius} {p : Body.Calibration b}
    (A : PhysicalStationaryOpening.Family B)
    (G : ∀ s : Live B, Feed p (A.table.atKey s))
    (windows : ∀ s : Live B, PhysicalPolygonResidualSupport.Windows s.val (G s).bodies.C)
    (S : PhysicalSources x)
    (actions : (PhysicalSelectedEmissionCopies.source A G windows S).PhysicalIntertwining)
    {src : PhysicalSources x} {E : RadialEmissionBank.FactorInputs src}
    (clock : PhysicalClockFactor.Inputs E f)
    (cover : ∀ j u,
      let T := PhysicalSelectedEmissionCopies.factorInputs A G windows S actions
      T.source.level 0 (j, true) ((clock.defect j).second u) +
        T.source.level 0 (j, false) ((clock.defect j).second u) = (clock.defect j).second u)
    (FockRows : Sectors x.H) (hF : x.F = FockRows.fock c.hbar) :
    ∃ C ≥ (0 : ℝ), ∀ (u : ℕ → x.H.E) (R : ℝ), 0 ≤ R →
      let v (j : ℕ) := (clock.defect j).second (u j)
      (∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ (23/15 : ℝ) * ‖v j‖)^2 ≤ R^2) →
      ∃ V z m, HasSum v V ∧ Graph ((FockRows.fock c.hbar).energy.power (1/2)) V z ∧
        ResponseMomentGraph FockRows 2 V m ∧ ‖z‖ + ‖m‖ ≤ C * R := by
  obtain ⟨C, hC, hSeries⟩ := response_initial_dyad_series A G windows S actions FockRows hF
  exact ⟨C, hC, fun u R hR => hSeries _ R hR (fun j => cover j (u j))⟩

/-- Specialize the completed second-column synthesis to the sine output
of the inverse on the original late clock source. -/
theorem response_initial_sine_series
    {w : Field x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {b : Radius} {p : Body.Calibration b}
    (A : PhysicalStationaryOpening.Family B)
    (G : ∀ s : Live B, Feed p (A.table.atKey s))
    (windows : ∀ s : Live B, PhysicalPolygonResidualSupport.Windows s.val (G s).bodies.C)
    (S : PhysicalSources x)
    (actions : (PhysicalSelectedEmissionCopies.source A G windows S).PhysicalIntertwining)
    (clock : PhysicalClockFactor.Inputs (PhysicalSelectedEmissionCopies.factorInputs
      A G windows S actions) f)
    (shifts : PhysicalClockFactor.ShiftInputs clock)
    (FockRows : Sectors x.H) (hF : x.F = FockRows.fock c.hbar) :
    ∃ C ≥ (0 : ℝ), ∀ (u : x.H.E) (R : ℝ), 0 ≤ R →
      let v (j : ℕ) := response_initialClockColumn clock u (j, true)
      (∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ (23/15 : ℝ) * ‖v j‖)^2 ≤ R^2) →
      ∃ V z m, HasSum v V ∧ Graph ((FockRows.fock c.hbar).energy.power (1/2)) V z ∧
        ResponseMomentGraph FockRows 2 V m ∧ ‖z‖ + ‖m‖ ≤ C * R := by
  obtain ⟨C, hC, hSeries⟩ :=
    response_initial_second_series A G windows S actions clock (response_initial_second_fixed_of_shifts clock shifts) FockRows hF
  exact ⟨C, hC, fun u R hR => hSeries (fun j => PhysicalClockFactor.sine clock j u) R hR⟩

end QG.Scalar.Fields
