import QG.Scalar.Measurements.Stations.Cells.StationCellMomentLinear
import QG.Scalar.Measurements.Stations.Cells.StationCellProfiles
import QG.Scalar.Measurements.Stations.Cells.StationCellWaveAnalytic

/-! The moment matrix on paired bump profiles for `sp:III:jetcell`. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 700000

/-- One condition at each angular degree through j+1 in the jth load. -/
abbrev StationCellIndex (d : ℕ) := Σ j : Fin d, Fin (j.val + 2)

variable {d n : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {W : P → StationCellWave} {U : Set P}

/-- Compute the coefficient rows on the fixed pairs before selecting
the prior, the cell centres or the number of rows. -/
def stationCellMatrix (d : ℕ) (W : P → StationCellWave) (F : StationCellBasis n) (p : P) :
    Matrix (StationCellIndex d) (Fin n × Bool) ℝ :=
  Matrix.of fun j i => (W p).moment (F.test i) j.1.val j.2.val

theorem StationCellWave.Analytic.matrix (h : StationCellWave.Analytic W U d)
    (F : StationCellBasis n) (j : StationCellIndex d) (i : Fin n × Bool) :
    AnalyticOnNhd ℝ (fun p => stationCellMatrix d W F p j i) U :=
  h.moment (F.smooth i).1 j.1.isLt j.2.val

/-- The matrix kernel cancels the actual integral of every recursively
computed load. Linearity is applied on the closed cell. -/
theorem StationCellWave.Analytic.cancel (h : StationCellWave.Analytic W U d)
    (F : StationCellBasis n) {p : P} (hp : p ∈ U) {a : Fin n × Bool → ℝ}
    (ha : (stationCellMatrix d W F p).mulVec a = 0) :
    ∀ j, j < d → ∀ k, k < j + 2 → (W p).moment (stationCellMix F.test a) j k = 0 := by
  intro j hj k hk
  have hD (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (l : ℕ) (hl : l < j) (m : ℕ)
      (x : ℝ) (hx : x ∈ StationCellInterval) :
      DifferentiableAt ℝ ((W p).jet g l m) x :=
    ((h.jet (StationCellRegular.fixed hg) (hl.trans hj).le m).1 p hp x hx).differentiableAt
      (by simp)
  have hC (i : Fin n × Bool) (l : ℕ) (hl : l ≤ j) (m : ℕ) :
      ContinuousOn ((W p).load (F.test i) l m) StationCellInterval :=
    fun x hx => ((h.load (StationCellRegular.fixed (F.smooth i).1)
      (hl.trans_lt hj) m).1 p hp x hx).continuousAt.continuousWithinAt
  refine ((W p).moment_linear a F.test j k
    (hD _ (stationCellMix_smooth F.test F.smooth a).1)
    (fun i => hD _ (F.smooth i).1) hC).trans ?_
  have hz := congrFun ha (⟨⟨j,hj⟩,⟨k,hk⟩⟩ : StationCellIndex d)
  simpa only [Matrix.mulVec_apply_eq_sum,stationCellMatrix,Matrix.of_apply,Pi.zero_apply,
    mul_comm] using hz

/-- For orders zero through eight there are 54 rows, before stacking
the quarter turn. The kernel construction uses 55 pairs. -/
theorem stationCellIndex_nine : Fintype.card (StationCellIndex 9) = 54 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => j+2) 9]
  norm_num [Finset.sum_range_succ]

/-- A single basis and centre for the two simultaneous moment systems
on the full box and all sufficiently small signed widths. -/
theorem stationCellSelect {G A B E R : ℝ} {Y : Set ℝ}
    (hG : 0 < G) (hY : IsOpen Y) (hY' : Y.Nonempty)
    (hA : 0 < A) (hB : 0 < B) (hE : 0 < E) (hR : 0 < R)
    {W : StationCellPoint → StationCellWave}
    (h : StationCellWave.Analytic W (stationCellDomain Y A B E R) 9) :
    ∃ F : StationCellBasis 55, ∃ y ∈ Y,
      ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ᶠ r in 𝓝[>] (0 : ℝ), Nonempty (StationCellChoice (stationCellMatrix 9 W F)
        (stationCellDomain Y A B E R) G b (Real.pi*G*η^2,a) y r) := by
  obtain ⟨F⟩ := stationCellBasis 55
  exact ⟨F,stationCellChoice hG hY hY' hA hB hE hR (stationCellMatrix 9 W F)
    (by rw [stationCellIndex_nine]; norm_num) (h.matrix F)⟩

section Selected

variable {W : StationCellPoint → StationCellWave} {U : Set StationCellPoint}
  {G b y r : ℝ} {u : ℝ × ℝ} {F : StationCellBasis n}
  (T : StationCellChoice (stationCellMatrix d W F) U G b u y r)

theorem StationCellChoice.moments (h : StationCellWave.Analytic W U d) (s : Bool)
    {p : StationCellPlace} (hp : p ∈ stationCellRegion u y r) :
    ∀ j, j < d → ∀ k, k < j + 2 →
      (W (stationCellParam G b p)).moment (T.profile F s p) j k = 0 :=
  h.cancel F (T.inside hp) (T.constraints s hp)

/-- Arbitrary real linear combinations of the two axes still belong
to the common kernel, before any choice of harmonic. -/
theorem StationCellChoice.combine {p : StationCellPlace} (hp : p ∈ stationCellRegion u y r)
    (s t : ℝ) :
    (stationCellMatrix d W F (stationCellParam G b p)).mulVec
      (fun i => s * T.coeff p i + t * stationCellQuarter (T.coeff p) i) = 0 := by
  change (stationCellMatrix d W F (stationCellParam G b p)).mulVec
    (s • T.coeff p + t • stationCellQuarter (T.coeff p)) = 0
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, (T.kernel p hp).1,
    (T.kernel p hp).2, smul_zero, smul_zero, add_zero]

end Selected

end QG.Scalar.Measurements.Stations
