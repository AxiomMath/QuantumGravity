import QG.Recognition.Moments

/-! Tail control gives convergence of the actual square-root vectors,
hence all their complex polarized pairings. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H : Hilbert} {B : Spectrum H} {v w : H.E}

theorem rootGap {e : ℝ} (he : 0 ≤ e) (b : ℝ) :
    ‖rad e - clippedRoot b e‖ ^ 2 ≤ e - clip b e := by
  rw [rad, clippedRoot, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h := Real.sqrt_le_sqrt (clipLtId he b)
  nlinarith [Real.sq_sqrt he, Real.sq_sqrt (clipNonneg b e), Real.sqrt_nonneg (clip b e)]

theorem rootResidual (hp : B.nonnegative) (hw : Graph B.root v w) {b : ℝ} (hb : 0 ≤ b) :
    dist w (B.bounded (clippedRoot b) v) ^ 2 ≤
      (∫ x, x ∂B.law v) - ∫ x, clip b x ∂B.law v := by
  let := B.finite v
  have hi := (rootDom hp v).mp hw.choose
  obtain ⟨hr, rfl⟩ := (graphSpectral B radMeas).mp hw
  have hg := bbLp (B.law v) (clippedBB hb)
  let h : Represents (fromSpectral B).action v (B.law v) := (fromSpectral B).repr v
  rw [dist_eq_norm, boundedEval B (clippedBB hb)]
  change ‖h.iso (sqRep (B.law v) rad) - h.iso (sqRep (B.law v) (clippedRoot b))‖ ^ 2 ≤ _
  rw [← map_sub, LinearIsometry.norm_map, ← sqSub hr hg, sqNorm (hr.sub hg),
    ← integral_sub hi (clipInt _ hb)]
  exact integral_mono_ae (sqInt (hr.sub hg)) (hi.sub (clipInt _ hb))
    ((positiveAE hp v).mono fun _ h => rootGap h b)

variable {hbar : ℝ} {A : Arrays hbar} {C : Continuum hbar} {J : Identifications A C}

theorem rootTransfer (hp : Products A C J) {u y : ∀ i, (A.H i).E} {x z : C.H.E}
    (hu : Tendsto (fun i => J i (u i)) A.grid.tail (𝓝 x))
    (hg : ∀ i, Graph (A.osc i).dyn.energy.root (u i) (y i))
    (hz : Graph C.D.energy.root x z)
    (ht : QG.Targets.FirstMomentTail A.grid.tail (fun i => (A.osc i).dyn.energy.law (u i))) :
    Tendsto (fun i => J i (y i)) A.grid.tail (𝓝 z) := by
  let μ := fun i => (A.osc i).dyn.energy.law (u i)
  let ν := C.D.energy.law x
  have hμ (i : A.grid.Index) : IsFiniteMeasure (μ i) := (A.osc i).dyn.energy.finite _
  have hi (i : A.grid.Index) : Integrable (fun e => e) (μ i) :=
    (rootDom (A.osc i).dyn.positive _).mp (hg i).choose
  have hv := (rootDom C.D.positive x).mp hz.choose
  have hq := positiveAE C.D.positive x
  have hw : WeakReadings A.grid.tail μ ν := weakEnergy hp hu
  have hm := meanOfTails (fun i => positiveAE (A.osc i).dyn.positive (u i)) hq hi hw hv ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := ε/3
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨b, hb, he⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((clipTendsto hq hv).eventually_const_lt
      (show (∫ e, e ∂ν) - r^2 < ∫ e, e ∂ν from sub_lt_self _ (sq_pos_of_pos hr)))).exists
  have hd : (∫ e, e ∂ν) - (∫ e, clip b e ∂ν) < r^2 := by linarith
  have ha := (hm.sub (clipReading hw hb)).eventually_lt_const hd
  have hf := includedMoving hp [.energy _ (clippedContinuous b) (clippedBB hb)] hu
  filter_upwards [ha, Metric.tendsto_nhds.mp hf r hr] with i h1 h2
  let p := (A.osc i).dyn.energy.bounded (clippedRoot b) (u i)
  let q := C.D.energy.bounded (clippedRoot b) x
  have hy : dist (y i) p < r := (sq_lt_sq₀ dist_nonneg hr.le).mp
    ((rootResidual (A.osc i).dyn.positive (hg i) hb).trans_lt h1)
  have hx : dist z q < r := (sq_lt_sq₀ dist_nonneg hr.le).mp
    ((rootResidual C.D.positive hz hb).trans_lt hd)
  change dist (J i p) q < r at h2
  apply lt_of_le_of_lt (dist_triangle4 _ (J i p) q _)
  rw [(J i).isometry.dist_eq, dist_comm q]
  exact (add_lt_add (add_lt_add hy h2) hx).trans_le (by unfold r; linarith)

end QG.Recognition
