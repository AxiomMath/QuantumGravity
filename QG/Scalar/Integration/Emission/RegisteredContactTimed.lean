import QG.Scalar.Integration.Emission.RegisteredContactLogical
import QG.Scalar.Integration.Emission.RegisteredContactReady
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTimedEntrance

/-! Select the physical design and the threshold of the two Haar
tests before the common realization. The barrier fixes the flight
allowance. The ordered menus may depend on the later realization. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical.BH.IdleLaw (Live entry)
open QG.Scalar.Microscopic QG.Scalar.Microscopic.StationaryFirstZeroTrace QG.Scalar.Microscopic.StationaryFirstZeroSelection
open QG.Scalar.Microscopic.PhysicalStationaryOpening QG.Scalar.Microscopic.MainMassReference QG.Scalar.Microscopic.MainMassFlight QG.Scalar.Evaporation.TerminalSparseFlight
open Records (degreeLines refiningMesh)
open private meshReciprocal meshReciprocal_bounds from QG.Scalar.BlackHoles.Records.Histories.Mesh
open private survival_on_net from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTimedEntrance
open private roundedCutoffExponent_pos from QG.Scalar.BlackHoles.Microscopic.Residence.RoundedStageTable

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

universe u

/-- Bounds used by the signed table on one dyad. The occupied rank
budget, cutoff growth and both tests share the same entrance. -/
def TimedEntrance {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} (B : Canonical.BH.System w f J F)
    (k : ℕ) (D : StageDesign) (q δ : ℝ) (j : ℕ) : Prop :=
  D.datedExitReady B k j ∧
    ∀ l : Live B, l.val.1 = j → ∀ L : LivePartnerLayout B.clock.s l.val,
      let d := D.mesh L k
      l.val.2.1 ^ 2 + 1/16 * r l.val.1 ^ 2 ≤ d.rate * mass l.val (entry d B) ^ 2 ∧
      (((entry d B) + 1 : ℕ) : ℝ) ≤ r j ^ (2 + roundedCutoffExponent k) ∧
      ∃ R : ReadyContact B d L rfl, ∀ M : OrderedStageMenu.{u} B d (1/16),
        ∃ T : EarlyEntrance R M.entrance M.enter M.levels q,
          ((T.cutoff + 1 : ℕ) : ℝ) * period d ≤ (1 + d.ε) * l.val.2.1 ^ 3 *
            (travelTime (mainMassRate d F) (mass l.val (entry d B) / l.val.2.1) d.x₀ +
              sparseTime k + δ)

/-- The same design is ready on every later system with this barrier,
with arbitrary lower requests on its constant. -/
theorem exists_timed_design (F : Barrier) (k : ℕ) {A δ : ℝ} (q Cmin : ℝ)
    (hA : 8 * Real.pi + 2 < A) (hδ : 0 < δ) :
    ∃ D : StageDesign, D.A = A ∧ Cmin ≤ D.C ∧
      ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {w : Field x}
        {f : Factors x} {J : ℝ} (B : Canonical.BH.System w f J F), TimedEntrance.{u} B k D q δ j := by
  let ρ := (refiningMesh k).rate
  let a := meshReciprocal k
  have hρ : 0 < ρ := (refiningMesh k).positive.2.2.2.2.2.1
  have ha : 0 < a := (meshReciprocal_bounds k).1
  have hthird : 0 < a / 2 / 3 := by positivity
  obtain ⟨Cf, hf⟩ := staged_survival F k hδ
  obtain ⟨Cl, hl⟩ := stationaryTransition_zero_uniform_largeMass ρ a (a/2)
    ((k : ℝ)+2) ((degreeLines k).card : ℝ) 1 hρ ha (half_pos ha) (by positivity)
    (Nat.cast_nonneg _) zero_lt_one
  obtain ⟨D, hA', hmin, hready⟩ := exists_ready_design k (max Cmin (max Cf Cl)) A hA
  have hC := (le_max_right _ _).trans hmin
  obtain ⟨Mt, γ, hγ, hhit⟩ := hf D ((le_max_left _ _).trans hC)
  obtain ⟨Ml, β, hβ, hzero⟩ := hl D.C (zero_lt_one.trans D.C_gt_one)
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine ⟨D, hA', (le_max_left _ _).trans hmin, ?_⟩
  filter_upwards [hr.eventually_ge_atTop (3 * max Mt Ml), hready, eventually_entryCapacity k D,
    eventually_entry_cutoff_growth D.C (a/2) (half_pos ha) (roundedCutoffExponent_pos k),
    eventually_entry_cutoff_growth D.C (a/2) (half_pos ha) zero_lt_one,
    eventually_exists_occupiedEntranceRows (show (0 : ℝ) < 1/16 by norm_num) hρ hthird,
    eventually_logical_net hρ hthird hβ q, survival_on_net (F := F) hρ hthird hγ q]
    with j hj hready hcap hgrowth hcount hnet hfirst hs c x w f J B
  refine ⟨(hready B).1, ?_⟩
  intro l hkey L d
  obtain ⟨R⟩ := (hready B).2 l hkey L
  refine ⟨hcap B l hkey L, hgrowth B l hkey d le_rfl le_rfl, R, ?_⟩
  intro M
  have hM : r l.val.1 / 3 ≤ l.val.2.1 := by
    have hr₀ : 0 ≤ r l.val.1 := by unfold r; positivity
    linarith only [l.property.2.1.1, hr₀]
  have hmax : max Mt Ml ≤ l.val.2.1 := by rw [← hkey] at hj; linarith only [hM, hj]
  have hm : a / 2 / 3 * r j ≤ mass l.val (entry d B) := by
    rw [← hkey]
    exact (show a / 2 / 3 * r l.val.1 = (a / 2) * (r l.val.1 / 3) by ring).le.trans
      ((mul_le_mul_of_nonneg_left hM (half_pos ha).le).trans R.entryBand.1)
  have hw : 1 ≤ d.high - d.low := by
    change 1 ≤ (k : ℝ) + 2 - meshReciprocal k
    linarith only [(meshReciprocal_bounds k).2, Nat.cast_nonneg (α := ℝ) k]
  let root := entryUpperRoot R.base (show main d (entry d B) from R.entryBand)
  obtain ⟨N, hN, htail, hdate⟩ := hhit L ((le_max_left _ _).trans hmax)
    R.allocation root R.base R.exterior R.entryBand
  have hgap : M.entropy + 1/16 * r j ^ 2 ≤ d.rate * mass l.val (entry d B) ^ 2 := by
    rw [← hkey]
    exact M.rankGap
  obtain ⟨Q, hQ, _, hhalf, hunit, hsize⟩ := hnet l.val hkey d (entry d B) M.entropy M.space
    le_rfl hm M.rank hgap (M.entrance.frames.enter.comp M.enter)
  let _ : Nonempty Q := hQ.to_subtype
  let rows := entranceTestRows (fun i : Q => M.entrance.frames.enter (M.enter i))
  rw [← hkey] at hsize
  have hc : ((root.val + 1 : ℕ) : ℝ) ≤ r j ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num]
    exact hcount B l hkey d le_rfl le_rfl
  have hlogical := hfirst l.val hkey hM d R.allocation root R.base R.exterior le_rfl hm hc
    R.separation (F := F) (hzero ((le_max_right _ _).trans hmax) d le_rfl le_rfl le_rfl le_rfl
      le_rfl hw ((le_max_right _ _).trans hC) le_rfl) x B.H M.levels M.upper rows hunit hsize
  have hsurvive := hs l.val hkey hM d R.allocation root R.base R.exterior N le_rfl hm htail
    M.levels M.upper rows hunit hsize
  exact ⟨⟨M.upper, N, hN, Q, hQ, hhalf, hlogical, hsurvive⟩, hdate⟩

end QG.Scalar.Integration.RegisteredEmission
