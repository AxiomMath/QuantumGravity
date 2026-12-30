import QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadSupport
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadBins

/-! Uniform open recoil balls for the physical energy insertion of the
first and assigned chain heads. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges (scale stripWindow)

namespace QG.Scalar.Binding.BindingHeadGeometry

open private block_lower_ge from QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadSupport

/-- The open ball has room for the entire closed row-momentum support. -/
def radius (m : ℕ) : ℝ := scale m / 40

private theorem scale_four {m : ℕ} (hm : 1024 ≤ m) : 4 ≤ scale m := by
  have hm' : (1024 : ℝ) ≤ m := by exact_mod_cast hm
  have h4 : (4 : ℝ) ≤ m := by linarith
  exact h4.trans (le_self_pow₀ (by linarith) (by norm_num : 4 ≠ 0))

theorem rowBall_subset {m : ℕ} (hm : 1024 ≤ m) :
    {q : Space3 | ‖q‖ ≤ scale m / 50} ⊆ Metric.ball 0 (radius m) := by
  intro q hq
  change ‖q‖ ≤ scale m / 50 at hq
  rw [Metric.mem_ball, dist_zero_right]
  unfold radius
  linarith only [hq, scale_four hm]

private theorem firstStrip_scale_le {m : ℕ} (hm : 1024 ≤ m) {d : ℝ}
    (hd : d ∈ stripWindow (BindingHeadSupport.firstStrip m)) : scale m ≤ d := by
  have ha : 1 ≤ scale m := by linarith only [scale_four hm]
  calc
    _ = (scale m)^(1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (scale m)^(5/3:ℝ) := Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
    _ ≤ (BindingHeadSupport.firstStrip m : ℝ) := Nat.le_ceil _
    _ ≤ d := hd.1

/-- The first chain's entire strip supports one common open source ball. -/
theorem firstStrip_recoilBall {m : ℕ} (hm : 1024 ≤ m) :
    stripWindow (BindingHeadSupport.firstStrip m) ×ˢ Metric.ball 0 (radius m) ⊆
      vacancyRegion (stripWindow (BindingHeadSupport.firstStrip m)) := by
  rintro ⟨d, q⟩ ⟨hd, hq⟩
  have hscale := firstStrip_scale_le hm hd
  have hq' : ‖q‖ < radius m := by simpa only [Metric.mem_ball, dist_zero_right] using hq
  refine ⟨hd, ?_⟩
  change ‖q‖ < d / 10
  unfold radius at hq'
  linarith only [hq', hscale, scale_four hm]

private theorem assignedStrip_lower {m i : ℕ} (hm : 1024 ≤ m)
    (hi : (stripWindow i ∩ RowTableBlocks.window m).Nonempty)
    {d : ℝ} (hd : d ∈ stripWindow i) : scale m / 2 - 1 < d := by
  obtain ⟨e, he, hw⟩ := hi
  have he' : scale m / 2 ≤ e := (block_lower_ge hm).trans hw.1
  exact (sub_lt_iff_lt_add.mpr (he'.trans_lt he.2)).trans_le hd.1

/-- Every assigned strip meeting the compressed block has one common open
recoil ball, also valid on every refined bin inside the strip. -/
theorem assignedStrip_recoilBall {m i : ℕ} (hm : 1024 ≤ m)
    (hi : (stripWindow i ∩ RowTableBlocks.window m).Nonempty) :
    stripWindow i ×ˢ Metric.ball 0 (radius m) ⊆ vacancyRegion (stripWindow i) := by
  rintro ⟨d, q⟩ ⟨hd, hq⟩
  have hlo := assignedStrip_lower hm hi hd
  have hq' : ‖q‖ < radius m := by simpa only [Metric.mem_ball, dist_zero_right] using hq
  refine ⟨hd, ?_⟩
  change ‖q‖ < d / 10
  unfold radius at hq'
  linarith only [hq', hlo, scale_four hm]

theorem bin_subset (i : ℕ) (k : Fin (BindingMesh.count i)) :
    BindingMesh.bin i k ⊆ stripWindow i := by
  rw [← BindingMesh.bin_cover i]
  exact subset_iUnion (BindingMesh.bin i) k

theorem bin_measure (i : ℕ) (k : Fin (BindingMesh.count i)) :
    0 < (volume : Measure ℝ) (BindingMesh.bin i k) ∧
      (volume : Measure ℝ) (BindingMesh.bin i k) < ⊤ := by
  rw [BindingMesh.bin, Real.volume_Ico]
  refine ⟨ENNReal.ofReal_pos.mpr (sub_pos.mpr ?_), ENNReal.ofReal_lt_top⟩
  exact Real.log_lt_log (BindingMesh.endpoint_pos i k)
    (BindingMesh.endpoint_strictMono i (Nat.lt_succ_self k))

variable {c : Constants} {b : Radius} {p : Body.Calibration b} {x : Realized c}
  {j : ℕ} (G : FixedCompression.Inputs p x j)

/-- The first chain's actual source row is fixed by the chosen open recoil
event. -/
theorem fixedRow_ball {m : ℕ} (hm : 1024 ≤ m) :
    RowMomentum.cut x (Metric.ball 0 (radius m)) * G.fixedRow m = G.fixedRow m :=
  BindingHeadSupport.fixedRow_cut G Metric.isOpen_ball.measurableSet (rowBall_subset hm)

/-- The same open recoil event fixes every refined component. -/
theorem component_ball {a : BindingHeadBins.Index} (hm : 1024 ≤ a.1) :
    RowMomentum.cut x (Metric.ball 0 (radius a.1)) * BindingHeadBins.projection G a =
      BindingHeadBins.projection G a := by
  rw [BindingHeadBins.projection,
    ← (FixedCompression.blockSpectral G a.1
      (show MeasurableSet (BindingHeadBins.window a.2) from measurableSet_Ico)).eq,
    ← mul_assoc, fixedRow_ball G hm]

end QG.Scalar.Binding.BindingHeadGeometry
