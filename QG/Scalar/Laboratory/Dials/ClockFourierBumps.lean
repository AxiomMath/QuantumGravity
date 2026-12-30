import QG.Boson.TensorTests.Screen
import QG.Boson.Products
import QG.ScalarModel.Amplitudes
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.Separation.Hausdorff

/-! Disjoint compact transverse-traceless Fourier bumps inside the positive axial band. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Classical ContDiff Topology

namespace QG.Scalar.Laboratory.ClockFourier

open ScalarModel Boson Boson.TensorTests

/-- The strict support margins stay inside one compact radial annulus
and away from the reflected clock band. -/
def positiveBand (R : ℝ) : Set Space3 := {k | R / 4 < k 2 ∧ ‖k‖ < R}

private theorem norm_axis (i : Axis) : ‖axis i‖ = 1 := by
  simp [axis, PiLp.norm_single]

private theorem axis_apply (i j : Axis) : axis i j = if j = i then 1 else 0 := by
  simp [axis, PiLp.single_apply]

private theorem exists_positive_patch {R : ℝ} (hR : 0 < R) :
    ∃ (b : Component) (p : Space3) (r : ℝ), 0 < r ∧
      ball p r ⊆ {k ∈ positiveBand R | screenCoordinate (tt 0 0) k b ≠ 0} := by
  let p : Space3 := (R / 2) • axis 2
  have hp (i : Axis) : p i = if i = 2 then R / 2 else 0 := by
    simp [p, PiLp.smul_apply, axis_apply, mul_ite]
  have hp2 : p 2 = R / 2 := hp 2
  have hp0 : p ≠ 0 := by
    intro h
    simp [h] at hp2
    linarith
  have hn : ‖p‖ = R / 2 := by
    simp [p, norm_smul, norm_axis, hR.le]
  let w (b : Component) : ℂ := if b = tt 0 0 then 1 else if b = tt 1 1 then -1 else 0
  have hw : Screen p w := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [w, tt]
    · norm_num [w, tt, Fin.sum_univ_three]
    · intro j
      rw [Fin.sum_univ_three]
      fin_cases j <;> norm_num [w, tt, hp]
  obtain ⟨b, hb⟩ : ∃ b, screenCoordinate (tt 0 0) p b ≠ 0 := by
    by_contra! h
    have he := screenCoordinate_pair hp0 hw (tt 0 0)
    simp [w, h] at he
  have haxis : Continuous (fun k : Space3 => k 2) := PiLp.continuous_apply 2 _ _
  have hpaxis : ∀ᶠ k in 𝓝 p, R / 4 < k 2 :=
    haxis.continuousAt.eventually (Ioi_mem_nhds (show R / 4 < p 2 by rw [hp2]; linarith))
  have hpnorm : ∀ᶠ k in 𝓝 p, ‖k‖ < R :=
    continuous_norm.continuousAt.eventually (Iio_mem_nhds (show ‖p‖ < R by rw [hn]; linarith))
  have hpb : ∀ᶠ k in 𝓝 p, screenCoordinate (tt 0 0) k b ≠ 0 :=
    ((contDiffAt_screenCoordinate (tt 0 0) b hp0).continuousAt).eventually_ne hb
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((hpaxis.and hpnorm).and hpb)
  exact ⟨b, p, r, hr, hball⟩

private theorem exists_centres {I : Type*} [Fintype I] (p : Space3) {r : ℝ} (hr : 0 < r) :
    ∃ z : I → Space3, Function.Injective z ∧ ∀ i, z i ∈ ball p r := by
  let d : ℝ := r / (Fintype.card I + 1)
  have hd : 0 < d := by positivity
  let e := Fintype.equivFin I
  let z (i : I) := p + ((e i : ℕ) * d : ℝ) • axis 2
  refine ⟨z, ?_, fun i => ?_⟩
  · intro i j hij
    have hcoord := congrArg (fun k : Space3 => k 2) hij
    have he : ((e i : ℕ) : ℝ) = ((e j : ℕ) : ℝ) := by
      apply mul_right_cancel₀ hd.ne'
      simpa [z, PiLp.add_apply, PiLp.smul_apply, axis_apply] using hcoord
    exact e.injective (Fin.ext (Nat.cast_inj.mp he))
  · have he : ((e i : ℕ) : ℝ) < (Fintype.card I : ℝ) + 1 := by
      exact_mod_cast (e i).isLt.trans (Nat.lt_succ_self _)
    have hd' : ((Fintype.card I : ℝ) + 1) * d = r := by
      dsimp only [d]
      field_simp
    rw [mem_ball, dist_eq_norm]
    simp only [z, add_sub_cancel_left, norm_smul, norm_axis, mul_one,
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hd.le)]
    exact (mul_lt_mul_of_pos_right he hd).trans_eq hd'

private theorem exists_bump_at {U : Set Space3} (hU : IsOpen U) {p : Space3} (hp : p ∈ U) :
    ∃ b : ContDiffBump p, tsupport b ⊆ U := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  let b : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  exact ⟨b, b.tsupport_eq ▸ (closedBall_subset_ball (half_lt_self hr)).trans hball⟩

private def projectedBump {p : Space3} (β : ContDiffBump p) : Amp :=
  fun k => (β k : ℂ) • screenCoordinate (tt 0 0) k

private theorem projectedBump_support {p : Space3} (β : ContDiffBump p) :
    tsupport (projectedBump β) ⊆ tsupport β := by
  apply closure_mono
  intro k hk
  contrapose! hk
  simp [projectedBump, Function.notMem_support.mp hk]

private theorem projectedBump_smooth {p : Space3} (β : ContDiffBump p)
    (h0 : 0 ∉ tsupport β) (a : Component) :
    ContDiff ℝ ∞ (fun k => projectedBump β k a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro k
  by_cases hk : k = 0
  · subst k
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h0] with k hk
    simp [projectedBump, hk]
  · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp k β.contDiff.contDiffAt).mul
      (contDiffAt_screenCoordinate (tt 0 0) a hk)

private theorem projectedBump_amplitude {p : Space3} (β : ContDiffBump p)
    (h0 : 0 ∉ tsupport β) : Amplitude (projectedBump β) := by
  refine ⟨fun a => (projectedBump_smooth β h0 a).continuous.memLp_of_hasCompactSupport ?_,
    Eventually.of_forall fun k => screen_smul _ (screenCoordinate_screen _ _)⟩
  have hb : HasCompactSupport (fun k => (β k : ℂ)) := by
    rw [HasCompactSupport, show tsupport (fun k => (β k : ℂ)) = tsupport β by
      apply congrArg closure
      ext k
      simp [Function.mem_support]]
    exact β.hasCompactSupport
  exact hb.mul_right (f' := fun k => screenCoordinate (tt 0 0) k a)

theorem annular_of_positiveBand {R : ℝ} (hR : 0 < R) {f : Amp} (hf : Amplitude f)
    (hs : ∀ i, ContDiff ℝ ∞ (fun k => f k i)) (hb : tsupport f ⊆ positiveBand R) : Annular f := by
  refine ⟨hf, fun i m => (hs i).of_le (by simp), R / 4, R, by positivity, by linarith,
    fun k hk => image_eq_zero_of_notMem_tsupport (fun ht => hk ?_)⟩
  obtain ⟨hpos, hout⟩ := hb ht
  have hcoord : ‖k 2‖ ≤ ‖k‖ := PiLp.norm_apply_le k 2
  rw [Real.norm_of_nonneg (le_of_lt ((by positivity : 0 < R / 4).trans hpos))] at hcoord
  exact ⟨hpos.le.trans hcoord, hout.le⟩

/-- As many disjoint nonzero smooth TT Fourier bumps as requested in the
same strict radial and axial bands. -/
theorem exists_disjoint_bumps (I : Type*) [Fintype I] {R : ℝ} (hR : 0 < R) :
    ∃ f : I → Amp,
      (∀ i, Amplitude (f i) ∧ (∀ a, ContDiff ℝ ∞ (fun k => f i k a)) ∧
        (∀ k, f i k sc = 0) ∧ tsupport (f i) ⊆ positiveBand R ∧ f i ≠ 0) ∧
      Pairwise (fun i j => Disjoint (tsupport (f i)) (tsupport (f j))) := by
  obtain ⟨a, p, r, hr, hpatch⟩ := exists_positive_patch hR
  obtain ⟨z, hz, hzball⟩ := exists_centres (I := I) p hr
  obtain ⟨U, hU, hsep⟩ := (Set.finite_range z).t2_separation
  have hb (i : I) : ∃ β : ContDiffBump (z i), tsupport β ⊆ U (z i) ∩ ball p r :=
    exists_bump_at ((hU (z i)).2.inter isOpen_ball) ⟨(hU (z i)).1, hzball i⟩
  choose β hβ using hb
  have hsup (i : I) := projectedBump_support (β i)
  have hs (i : I) : tsupport (β i) ⊆ positiveBand R :=
    fun _ hk => (hpatch (hβ i hk).2).1
  have h0 (i : I) : 0 ∉ tsupport (β i) := by
    intro hk
    have h := (hs i hk).1
    change R / 4 < (0 : ℝ) at h
    linarith
  refine ⟨fun i => projectedBump (β i), fun i => ?_, fun i j hij => ?_⟩
  · refine ⟨projectedBump_amplitude (β i) (h0 i), projectedBump_smooth (β i) (h0 i),
      fun k => ?_, (hsup i).trans (hs i), ?_⟩
    · simp [projectedBump, sc, tt, screenCoordinate]
    · intro he
      have h := congrArg (fun f : Amp => f (z i) a) he
      have hbOne : β i (z i) = 1 := (β i).one_of_mem_closedBall (mem_closedBall_self (β i).rIn_pos.le)
      apply (hpatch (hzball i)).2
      simpa [projectedBump, hbOne] using h
  · exact (hsep (mem_range_self i) (mem_range_self j) (fun h => hij (hz h))).mono
      ((hsup i).trans ((hβ i).trans Set.inter_subset_left))
      ((hsup j).trans ((hβ j).trans Set.inter_subset_left))

end QG.Scalar.Laboratory.ClockFourier
