import QG.Geometry.Hamiltonian.RelativeEnergy
import QG.Geometry.Constraints.EnergyCone

/-! The chart and its weighted estimates for every pair of positive constants. An optional
upper radius lets other local calculations use the same chart on a smaller ball. The
solution map is fixed. -/

noncomputable section
open Filter
open scoped Topology ENNReal
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

variable {c : Constants}

theorem smallData_mono {r R : ℝ} (hr : r ≤ R) {z : Label} (hz : smallData r z) :
    smallData R z := lt_of_lt_of_le hz (ENNReal.ofReal_le_ofReal hr)

structure ChartBounds (C : Chart c) : Prop where
  solution : C.solve = einsteinSolve c
  analytic (Z : FreeData 5) (hz : ‖Z‖ < C.radius) :
    AnalyticAt ℝ (einsteinGerm c 5).solve Z ∧ AnalyticAt ℝ (einsteinGerm c 5).energy Z
  quadratic : ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ C.radius → ∀ z, smallData ε z →
    potentialNorm (C.solve z) ≤ ENNReal.ofReal (K * ε^2)
  relative : ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ C.radius → ∀ z, smallData ε z →
    |C.energy z - freeEnergy z| ≤ K * ε * freeEnergy z

theorem chart_below (c : Constants) {R : ℝ} (hR : 0 < R) :
    ∃ C : Chart c, C.radius ≤ R ∧ ChartBounds C := by
  obtain ⟨r, ρ, hr, hρ, hb⟩ := einstein_branch c
  obtain ⟨s, hs, hcone⟩ := einstein_cone c
  obtain ⟨t, ht, hrig⟩ := einstein_rigid c
  obtain ⟨a, _, ha, _, hra⟩ := (einsteinGerm c 5).radius
  obtain ⟨b, K, hbp, hK, hquad⟩ := einstein_estimate c
  obtain ⟨d, L, hdp, hL, hrel⟩ := einstein_relative c
  let ε := min (min r (min s t)) (min (min a b) (min d R))
  have he : 0 < ε := lt_min (lt_min hr (lt_min hs ht)) (lt_min (lt_min ha hbp) (lt_min hdp hR))
  have he' : (ε ≤ r ∧ ε ≤ s ∧ ε ≤ t) ∧ (ε ≤ a ∧ ε ≤ b) ∧ ε ≤ d ∧ ε ≤ R := by
    simpa only [le_min_iff] using (show ε ≤ min (min r (min s t)) (min (min a b) (min d R))
      from le_rfl)
  obtain ⟨⟨er, es, et⟩, ⟨ea, eb⟩, ed, eR⟩ := he'
  let C : Chart c := {
    radius := ε
    ball := ρ
    radii := ⟨he, hρ⟩
    solve := einsteinSolve c
    origin := (einsteinGerm c 5).atLabel_origin
    branch := fun z hz => hb z (smallData_mono er hz)
    positive := fun z hz => ⟨hcone z (smallData_mono es hz), hrig z (smallData_mono et hz)⟩ }
  refine ⟨C, eR, rfl, ?_, ⟨K, hK, fun δ hd h => hquad δ hd (le_trans h eb)⟩,
    ⟨L, hL, fun δ hd h => hrel δ hd (le_trans h ed)⟩⟩
  intro Z hz
  have ha' := hra Z (hz.trans_le ea)
  exact ⟨ha'.1, ha'.2.1⟩

/-- This choice is made before the series, test plane or regulator. -/
def einsteinChart (c : Constants) : Chart c :=
  (chart_below c (show (0 : ℝ) < 1 by norm_num)).choose

theorem einstein_bounds (c : Constants) : ChartBounds (einsteinChart c) :=
  (chart_below c (show (0 : ℝ) < 1 by norm_num)).choose_spec.2

theorem einstein_analytic (c : Constants) {g k : ℕ} (b : Series) (B : Resolution g k) :
    AnalyticData (einsteinChart c) b B := chart_analytic_data _ b B

theorem einstein_jets (c : Constants) {g k : ℕ} (b : Series) (B : Resolution g k) :
    ∃ P : ℕ → SymbolPoly (g+k), (∀ d, Jet (einsteinChart c) b B d (P d)) ∧
      ∀ d D, d ≤ D → P d <+: P D :=
  ⟨jetList _ b B, chart_jets _ b B, fun _ _ => chart_prefix _ b B⟩

end QG.Geometry
