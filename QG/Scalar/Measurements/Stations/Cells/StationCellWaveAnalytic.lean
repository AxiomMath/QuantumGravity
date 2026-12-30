import QG.Scalar.Measurements.Stations.Cells.StationCellCalculus
import QG.Scalar.Measurements.Stations.Cells.StationCellWave

/-! Analyticity of the actual rescaled moment rows, through zero width. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The finite analytic input for d steps of the transverse recursion.
The potentials are the constant and linear parts in the angular eigenvalue. -/
structure StationCellWave.Analytic (W : P → StationCellWave) (U : Set P) (d : ℕ) : Prop where
  width : AnalyticOnNhd ℝ (fun p => (W p).width) U
  jac : AnalyticOnNhd ℝ (fun z : P × ℝ => (W z.1).jac z.2) (U ×ˢ StationCellInterval)
  rate : AnalyticOnNhd ℝ (fun z : P × ℝ => (W z.1).rate z.2) (U ×ˢ StationCellInterval)
  potential : ∀ i < d, ∀ s, AnalyticOnNhd ℝ
    (fun z : P × ℝ => (W z.1).potential i s z.2) (U ×ˢ StationCellInterval)

variable {W : P → StationCellWave} {U : Set P} {d : ℕ} {f : P → ℝ → ℝ}

private theorem stationCell_analytic_near {g : P × ℝ → ℝ}
    (hg : AnalyticOnNhd ℝ g (U ×ˢ StationCellInterval)) {p : P} (hp : p ∈ U) :
    ∀ᶠ q in 𝓝 p, ∀ x ∈ StationCellInterval, AnalyticAt ℝ g (q,x) :=
  isCompact_Icc.eventually_forall_of_forall_eventually
    (fun x hx => (hg (p,x) ⟨hp,hx⟩).eventually_analyticAt)

private theorem stationCell_wave_near (h : StationCellWave.Analytic W U d)
    {p : P} (hp : p ∈ U) : ∃ V : Set P, IsOpen V ∧ p ∈ V ∧ StationCellWave.Analytic W V d := by
  have hPot : ∀ᶠ q in 𝓝 p, ∀ i : Fin d, ∀ s : Bool, ∀ x ∈ StationCellInterval,
      AnalyticAt ℝ (fun z : P × ℝ => (W z.1).potential i.val s z.2) (q,x) :=
    eventually_all.mpr fun i => eventually_all.mpr fun s =>
      stationCell_analytic_near (h.potential i.val i.isLt s) hp
  obtain ⟨V,hV,hOpen,hpV⟩ := mem_nhds_iff.mp (((h.width p hp).eventually_analyticAt).and
    ((stationCell_analytic_near h.jac hp).and ((stationCell_analytic_near h.rate hp).and hPot)))
  refine ⟨V,hOpen,hpV,fun q hq => (hV hq).1,fun z hz => (hV hz.1).2.1 _ hz.2,
    fun z hz => (hV hz.1).2.2.1 _ hz.2,?_⟩
  exact fun i hi s z hz => (hV hz.1).2.2.2 ⟨i,hi⟩ s _ hz.2

private theorem stationCell_wave_load (h : StationCellWave.Analytic W U d)
    {j : ℕ} (hj : j < d)
    (prev : ∀ i ≤ j, ∀ k, StationCellRegular U (fun p => (W p).jet (f p) i k)) (k : ℕ) :
    StationCellRegular U (fun p => (W p).load (f p) j k) := by
  unfold StationCellWave.load StationCellWave.source
  refine (StationCellRegular.of_analytic h.jac).mul ?_
  apply StationCellRegular.sum
  intro i _
  refine (StationCellRegular.parameter (v := fun p => (j.choose i.val : ℝ) *
    (W p).width^(j+2-i.val)) (fun p hp => analyticAt_const.mul ((h.width p hp).pow _))).mul ?_
  have hV (s : Bool) : StationCellRegular U (fun p => (W p).potential (j-i.val) s) :=
    StationCellRegular.of_analytic (h.potential (j-i.val) ((Nat.sub_le _ _).trans_lt hj) s)
  have hJ := prev i.val (Nat.le_of_lt_succ i.isLt)
  unfold stationCellProduct
  refine ((hV false).mul (hJ k)).add ((hV true).mul ?_)
  by_cases hk : k = 0
  · simp only [ite_eq_left hk]
    exact StationCellRegular.fixed contDiff_const
  simp only [ite_eq_right hk]
  exact hJ (k-1)

/-- Every spatial derivative of each polynomial jet coefficient is
analytic in the parameters on the whole scaled interval. -/
theorem StationCellWave.Analytic.jet (h : StationCellWave.Analytic W U d)
    (hf : StationCellRegular U f) {j : ℕ} (hj : j ≤ d) (k : ℕ) :
    StationCellRegular U (fun p => (W p).jet (f p) j k) := by
  induction j using Nat.strong_induction_on generalizing k with
  | h j ih =>
    cases j with
    | zero =>
      by_cases hk : k = 0
      · simpa only [StationCellWave.jet_zero,ite_eq_left hk] using hf
      simp only [StationCellWave.jet_zero,ite_eq_right hk]
      exact StationCellRegular.fixed contDiff_const
    | succ j =>
      have hJ (i : ℕ) (hi : i ≤ j) (l : ℕ) := ih i (Nat.lt_succ_of_le hi)
        (hi.trans (Nat.le_of_succ_le hj)) l
      have hL := stationCell_wave_load h (Nat.lt_of_succ_le hj) hJ k
      simp only [StationCellWave.jet_succ]
      exact (((StationCellRegular.fixed (u := fun _ => -(1/2:ℝ)) contDiff_const).mul
        (StationCellRegular.of_analytic h.rate)).mul (hJ j le_rfl k).deriv).add
        ((StationCellRegular.fixed (u := fun _ => (1/2:ℝ)) contDiff_const).mul hL.primitive)

theorem StationCellWave.Analytic.load (h : StationCellWave.Analytic W U d)
    (hf : StationCellRegular U f) {j : ℕ} (hj : j < d) (k : ℕ) :
    StationCellRegular U (fun p => (W p).load (f p) j k) :=
  stationCell_wave_load h hj (fun _ hi => h.jet hf (hi.trans hj.le)) k

/-- The row is the integral of the recursively computed load for the
fixed smooth bump, even at a boundary of the parameter product. -/
theorem StationCellWave.Analytic.moment (h : StationCellWave.Analytic W U d)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {j : ℕ} (hj : j < d) (k : ℕ) :
    AnalyticOnNhd ℝ (fun p => (W p).moment g j k) U := by
  intro p hp
  obtain ⟨V,hV,hpV,hA⟩ := stationCell_wave_near h hp
  exact (hA.load (StationCellRegular.fixed hg) hj k).integral hV p hpV

end QG.Scalar.Measurements.Stations
