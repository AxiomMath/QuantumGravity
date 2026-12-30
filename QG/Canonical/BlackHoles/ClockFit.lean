import QG.ScalarModel.BlackHoles.MassLabels
import QG.Canonical.BlackHoles.HighClock
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Volume IV · Use the fitted energy and orbit in the scalar switch, the true solution at
the reference sphere, and the measured centre in the actual wait. Keep the unfolded
fraction operator before folding the outcomes. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace QG.Canonical.BH
open ScalarModel ScalarModel.BH ScalarModel.Null

variable {c : Constants} {x : Realized c} {w : Field x}
  {J : ℝ} {f : Factors x} (d : HighClock x f J)

def partition (b : ℝ) (Z : Spectrum x.H) :=
  ∃ T : Op x.H, Z.operator = everywhere T ∧
    ∀ v, HasSum (fun i => d.s.χ i b ^ 2 • d.data.Z i v) (T v)

theorem partition.graph {b : ℝ} {Z : Spectrum x.H} (h : partition d b Z)
    (v u : x.H.E) :
    Graph Z.operator v u ↔ HasSum (fun i => d.s.χ i b ^ 2 • d.data.Z i v) u := by
  obtain ⟨T, eq, sums⟩ := h
  rw [eq]
  constructor
  · rintro ⟨_, rfl⟩
    exact sums v
  · exact fun hu => ⟨Submodule.mem_top, (sums v).unique hu⟩

/-- Native symbols take amplitude arguments. The reference curve below
uses energy coordinates. The two conversions use the same Planck units. -/
structure Fits where
  energy : ℕ → Amp → ℝ
  fraction : ℕ → Amp → ℝ

def native (R : ℝ) (j : ℕ) (y : Amp) :=
  (R / r j) • dilate (R / r j) (toAmp units y)

def fitted (s : Schedule) (b : Fits) (R : ℝ) (y : Amp) :=
  ∑' j, s.χ j (R * e₀ y) ^ 2 * (r j / R) * b.energy j (native R j y)

/-- Constrain the principal functions by matrix elements of the chosen
operators on the same coherent columns. The sharper energy and slope
calibration after correction is separately required by launchFits. -/
def onColumn (b : Fits) (R : ℝ) (j : ℕ) (y : Amp) (ε : ℝ) :=
  let h := d.data.windows
  let z := native R j y
  let u := x.F.D (r j • dilate (length c (r j)) z) x.F.o
  (d.s.χ j (R * e₀ y) ≠ 0 →
    u ∈ (h.fit j).operator.domain ∧ |rawMean (h.fit j) u - b.energy j z| ≤ ε) ∧
  (active R j → |(ev u (h.Z j)).re - b.fraction j z| ≤ ε)

def motion (s : Schedule) (b : Fits) (R : ℝ) (z : ℝ → Amp) (t : ℝ) :=
  SmoothEnergy (z t) ∧ Amplitude (toAmp units (z t)) ∧
  ∀ v, Annular v → ∃ a : ℝ,
    HasDerivAt (fun u => 2 * (pairAmp (toAmp units (z u)) v).im) a t ∧
    HasDerivAt (fun h : ℝ => fitted s b R (z t + h • toEnergy units v)) a 0

def endpoint (s : Schedule) (j : ℕ) := r j * s.h j / 4

def deficit (s : Schedule) (R u : ℝ) (z : ℝ → Amp) (t : ℝ) :=
  1 - ∑' j, s.χ j u ^ 2 * s.q (R * e₀ (z (t/R)) / (r j * s.Λ j))

/-- Cover the plateau and the intervals between all contributing starts.
Activation determines the later measurement date. -/
def commonPlateau (s : Schedule) (R u : ℝ) (z : ℝ → Amp) :=
  2 * r s.floor ≤ u ∧
  (∀ j, s.χ j u ≠ 0 → active R j) ∧
  ∀ j, active R j →
    IntervalIntegrable (deficit s R u z) volume 0 (endpoint s j) ∧
    ∀ k, active R k → ∀ t,
      t ∈ Set.uIcc (endpoint s j) (endpoint s k) ∨
      t ∈ Set.Icc (endpoint s j) (14 * r j * s.h j) →
      ∀ m, s.χ m u ≠ 0 → 2 * r m * s.Λ m < R * e₀ (z (t/R))

variable {s : Schedule} {R u : ℝ} {z : ℝ → Amp} {j k : ℕ}

theorem commonPlateau.zero (h : commonPlateau s R u z)
    (hj : s.χ j u ≠ 0) (hk : s.χ k u ≠ 0) :
    Set.EqOn (deficit s R u z) (fun _ => 0) (Set.uIcc (endpoint s j) (endpoint s k)) := by
  intro t ht
  have hu := h.1
  have hp : 0 < r s.floor := by unfold r; positivity
  have part := s.inactive.2.2.2.2 u (by linarith)
  rw [s.inactive.2.2.2.1 u hu, zero_pow (by decide : 2 ≠ 0), sub_zero] at part
  apply sub_eq_zero.mpr
  rw [← part.tsum_eq]
  apply tsum_congr
  intro m
  by_cases hm : s.χ m u = 0
  · simp [hm]
  have hΛ := (s.slow s.Λ (by simp)).2.2 m
  have high := (h.2.2 j (h.2.1 j hj)).2 k (h.2.1 k hk) t (Or.inl ht) m hm
  have high' : 2 ≤ R * e₀ (z (t/R)) / (r m * s.Λ m) := by
    apply (le_div_iff₀ (by unfold r; positivity)).mpr
    rw [← mul_assoc]
    exact high.le
  rw [s.trigger.1.2.2.2.2 _ high', mul_one]

theorem commonPlateau.same (h : commonPlateau s R u z)
    (hj : s.χ j u ≠ 0) (hk : s.χ k u ≠ 0) :
    (∫ t in (0:ℝ)..endpoint s j, deficit s R u z t) =
    ∫ t in (0:ℝ)..endpoint s k, deficit s R u z t := by
  have hzero := h.zero hj hk
  have htail : IntervalIntegrable (deficit s R u z) volume (endpoint s j) (endpoint s k) :=
    intervalIntegrable_const.congr (hzero.symm.mono Set.uIoc_subset_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.2.2 j (h.2.1 j hj)).1 htail,
    intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero, add_zero]

end QG.Canonical.BH
