import QG.Canonical.BlackHoles.PolygonView
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Smooth normalized packet digits on an open shape patch, and their
signed copies for the physical polygon chart. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate
open QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Packed Shape41 reserve)
open QG.Canonical PolygonView

namespace QG.Scalar.Microscopic.PackedShapeDigits

private theorem radius_pos (s : IdleLaw.Setting) : 0 < r s.1 ^ (-1 / 2 : ℝ) := by
  unfold r
  positivity

/-- Scalar packets supported inside a prescribed shape patch. -/
structure Packet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set Shape41) where
  wave : Shape41 → E
  smooth : ∀ n : ℕ, ContDiff ℝ n wave
  compact : HasCompactSupport wave
  supported : tsupport wave ⊆ U
  unit : (∫ y, ‖wave y‖ ^ 2) = 1

private theorem Packet.continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Shape41} (f : Packet E U) : Continuous f.wave :=
  (f.smooth 0).continuous

private theorem real_square_integral {U : Set Shape41} (f : Packet ℝ U) :
    (∫ y, f.wave y ^ 2) = 1 := by
  simpa only [Real.norm_eq_abs, sq_abs] using f.unit

private theorem real_square_integrable {U : Set Shape41} (f : Packet ℝ U) :
    Integrable (fun y => f.wave y ^ 2) := by
  have hc : HasCompactSupport (fun y : Shape41 => f.wave y ^ 2) :=
    f.compact.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  exact (f.continuous.pow 2).integrable_of_hasCompactSupport hc

/-- The bump with the stated outer radius, divided by its positive L² norm. -/
def realBump (x : Shape41) (ρ : ℝ) (hρ : 0 < ρ) : Packet ℝ (Metric.closedBall x ρ) := by
  let b : ContDiffBump x := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  let A : ℝ := ∫ y, b y ^ 2
  have hA : 0 < A := by
    have hcompact : HasCompactSupport (fun y : Shape41 => b y ^ 2) :=
      b.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (μ := volume) (f := fun y : Shape41 => b y ^ 2) (x := x)
      (b.continuous.pow 2) hcompact (fun y => sq_nonneg (b y)) ?_
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
    norm_num
  let f : Shape41 → ℝ := fun y => b y / Real.sqrt A
  have hs : tsupport f ⊆ tsupport b :=
    tsupport_comp_subset (g := fun t : ℝ => t / Real.sqrt A) (zero_div _) (b : Shape41 → ℝ)
  refine ⟨f, fun _ => b.contDiff.div_const _, ?_, ?_, ?_⟩
  · exact b.hasCompactSupport.of_isClosed_subset isClosed_closure hs
  · exact hs.trans (b.tsupport_eq.subset)
  · calc
      (∫ y, ‖f y‖ ^ 2) = ∫ y, b y ^ 2 / A := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          simp only [f, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hA.le]
      _ = (∫ y, b y ^ 2) / A := integral_div A _
      _ = 1 := div_self hA.ne'

/-- Use the real packet as a complex digit. -/
def ofReal {U : Set Shape41} (f : Packet ℝ U) : Packet ℂ U := by
  have hs : tsupport (fun y => (f.wave y : ℂ)) ⊆ tsupport f.wave :=
    tsupport_comp_subset Complex.ofReal_zero _
  exact ⟨fun y => f.wave y, fun n => Complex.ofRealCLM.contDiff.comp (f.smooth n),
    f.compact.of_isClosed_subset isClosed_closure hs, hs.trans f.supported,
    by simpa only [Complex.norm_real] using f.unit⟩

/-- Enlarge the declared support of a packet. -/
def Packet.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Set Shape41} (f : Packet E U) (h : U ⊆ V) : Packet E V :=
  ⟨f.wave, f.smooth, f.compact, f.supported.trans h, f.unit⟩

private def direction : Shape41 := Pi.single 0 1

private theorem norm_direction : ‖direction‖ = 1 := by
  simp [direction, Pi.norm_single]

private def step (ε : ℝ) (n : ℕ) : ℝ := ε / 2 * (1 / 2 : ℝ) ^ n

private theorem step_pos {ε : ℝ} (hε : 0 < ε) (n : ℕ) : 0 < step ε n := by
  unfold step
  positivity

private theorem step_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) : step ε n ≤ ε / 2 := by
  unfold step
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

private theorem step_le_half {ε : ℝ} (hε : 0 < ε) {n m : ℕ} (h : n < m) :
    step ε m ≤ step ε n / 2 := by
  rw [← show step ε (n + 1) = step ε n / 2 by simp [step, pow_succ, div_eq_mul_inv, mul_assoc]]
  unfold step
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt h))
    (by positivity)

private def ballCenter (x : Shape41) (ε : ℝ) (n : ℕ) : Shape41 :=
  x + step ε n • direction

private theorem closedBall_inside (x : Shape41) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    Metric.closedBall (ballCenter x ε n) (step ε n / 8) ⊆ Metric.ball x ε := by
  intro y hy
  have hdist : dist (ballCenter x ε n) x = step ε n := by
    rw [dist_eq_norm, ballCenter, add_sub_cancel_left, norm_smul, norm_direction,
      Real.norm_eq_abs, abs_of_pos (step_pos hε n), mul_one]
  have htri := dist_triangle y (ballCenter x ε n) x
  have hwidth := Metric.mem_closedBall.mp hy
  exact Metric.mem_ball.mpr (by linarith only [htri, hwidth, hdist, step_le hε n, hε])

private theorem closedBalls_disjoint (x : Shape41) {ε : ℝ} (hε : 0 < ε) :
    Pairwise (fun n m : ℕ => Disjoint (Metric.closedBall (ballCenter x ε n) (step ε n / 8))
      (Metric.closedBall (ballCenter x ε m) (step ε m / 8))) := by
  have ordered {n m : ℕ} (hnm : n < m) :
      Disjoint (Metric.closedBall (ballCenter x ε n) (step ε n / 8))
        (Metric.closedBall (ballCenter x ε m) (step ε m / 8)) := by
    refine disjoint_left.mpr fun y hny hmy => ?_
    have hm := step_le_half hε hnm
    have hn := step_pos hε n
    have hdist : dist (ballCenter x ε n) (ballCenter x ε m) = step ε n - step ε m := by
      rw [dist_eq_norm, ballCenter, ballCenter, add_sub_add_left_eq_sub, ← sub_smul,
        norm_smul, norm_direction, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hm, hn]),
        mul_one]
    have htriangle := dist_triangle_left (ballCenter x ε n) (ballCenter x ε m) y
    rw [hdist] at htriangle
    linarith only [htriangle, Metric.mem_closedBall.mp hny, Metric.mem_closedBall.mp hmy, hm, hn]
  intro n m hnm
  rcases lt_or_gt_of_ne hnm with h | h
  · exact ordered h
  · exact (ordered h).symm

/-- A countable supply of disjoint real packets in any nonempty open
shape patch. The construction places all packets in one interior ball. -/
theorem exists_realPackets (ι : Type*) [Countable ι] {U : Set Shape41}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ f : ι → Packet ℝ U, Pairwise (fun i j => Disjoint (tsupport (f i).wave) (tsupport (f j).wave)) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let g (i : ι) := realBump (ballCenter x ε (e i)) (step ε (e i) / 8) (by positivity [step_pos hε (e i)])
  refine ⟨fun i => (g i).mono ((closedBall_inside x hε (e i)).trans hball), ?_⟩
  intro i j hij
  exact (closedBalls_disjoint x hε (he.ne hij)).mono (g i).supported (g j).supported

/-- The digit family in the literal `Packed.boxes` format, with each
topological support contained in the supplied nonempty open patch. -/
theorem exists_digits {s : IdleLaw.Setting} (ι : Type*) [Countable ι] {U : Set Shape41}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ digit : ι → Shape41 → ℂ,
      (∀ i, (∀ n : ℕ, ContDiff ℝ n (digit i)) ∧ (∫ y, ‖digit i y‖ ^ 2) = 1 ∧
        tsupport (digit i) ⊆ U ∧
        ∃ y, tsupport (digit i) ⊆ Metric.ball y (r s.1 ^ (-1 / 2 : ℝ))) ∧
      Pairwise (fun i j => Disjoint (tsupport (digit i)) (tsupport (digit j))) := by
  obtain ⟨x, hx⟩ := hne
  let V := U ∩ Metric.ball x (r s.1 ^ (-1 / 2 : ℝ))
  have hV : IsOpen V := hU.inter Metric.isOpen_ball
  have hxV : x ∈ V := ⟨hx, Metric.mem_ball_self (radius_pos s)⟩
  obtain ⟨f, hdis⟩ := exists_realPackets ι hV ⟨x, hxV⟩
  let digit (i : ι) := ofReal (f i)
  refine ⟨fun i => (digit i).wave, ?_, ?_⟩
  · intro i
    exact ⟨(digit i).smooth, (digit i).unit, (digit i).supported.trans inter_subset_left,
      x, (digit i).supported.trans inter_subset_right⟩
  · intro i j hij
    exact (hdis hij).mono (tsupport_comp_subset Complex.ofReal_zero _)
      (tsupport_comp_subset Complex.ofReal_zero _)

/-- Digits for the dependent bin and column indices of `Packed.boxes`. -/
theorem exists_boxes {s : IdleLaw.Setting} {bins : ℕ} (size : Fin bins → ℕ)
    {U : Set Shape41} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ digit : ∀ j, Fin (size j) → Shape41 → ℂ,
      (∀ j l, (∀ n : ℕ, ContDiff ℝ n (digit j l)) ∧ (∫ y, ‖digit j l y‖ ^ 2) = 1 ∧
        (∃ y, tsupport (digit j l) ⊆ Metric.ball y (r s.1 ^ (-1 / 2 : ℝ))) ∧
        ∀ k m, (Sigma.mk j l : Σ j, Fin (size j)) ≠ ⟨k, m⟩ →
          Disjoint (tsupport (digit j l)) (tsupport (digit k m))) ∧
      ∀ j l, tsupport (digit j l) ⊆ U := by
  obtain ⟨digit, hd, hsep⟩ := exists_digits (s := s) (Σ j, Fin (size j)) hU hne
  refine ⟨fun j l => digit ⟨j, l⟩, ?_, fun j l => (hd ⟨j, l⟩).2.2.1⟩
  intro j l
  obtain ⟨hs, hn, _, hr⟩ := hd ⟨j, l⟩
  exact ⟨hs, hn, hr, fun k m h => hsep h⟩

private theorem wave_zero {E : Type*} [Zero E] {f : Shape41 → E} {y : Shape41}
    (hy : y ∉ tsupport f) : f y = 0 :=
  Function.notMem_support.mp (fun hz => hy (subset_tsupport f hz))

private theorem product_zero {E : Type*} [MulZeroClass E] {f g : Shape41 → E}
    (h : Disjoint (tsupport f) (tsupport g)) (y : Shape41) : f y * g y = 0 := by
  by_cases hy : y ∈ tsupport f
  · rw [wave_zero (fun hz => disjoint_left.mp h hy hz), mul_zero]
  · rw [wave_zero hy, zero_mul]

/-- Two disjoint real unit packets give the complex unit packet
`(f + I g) / sqrt 2` with vanishing integral of its square. -/
def nullPacket {U : Set Shape41} (f g : Packet ℝ U)
    (hdis : Disjoint (tsupport f.wave) (tsupport g.wave)) :
    { z : Packet ℂ U // (∫ y, z.wave y ^ 2) = 0 ∧
      tsupport z.wave ⊆ tsupport f.wave ∪ tsupport g.wave } := by
  let d := Real.sqrt 2
  have hd : d ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdC : (↑d : ℂ) ^ 2 = 2 := by exact_mod_cast hd
  let z : Shape41 → ℂ := fun y => ↑(f.wave y / d) + ↑(g.wave y / d) * Complex.I
  have hs : tsupport z ⊆ tsupport f.wave ∪ tsupport g.wave := by
    apply closure_minimal _ (isClosed_closure.union isClosed_closure)
    intro y hy
    by_contra! hz
    rw [mem_union, not_or] at hz
    exact hy (by simp [z, wave_zero hz.1, wave_zero hz.2])
  have hf := real_square_integrable f
  have hg := real_square_integrable g
  have hnorm (y : Shape41) : ‖z y‖ ^ 2 = (f.wave y ^ 2 + g.wave y ^ 2) / 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, z, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    rw [← _root_.sq, ← _root_.sq, div_pow, div_pow, hd]
    ring
  have hsquare (y : Shape41) : z y ^ 2 = ↑((f.wave y ^ 2 - g.wave y ^ 2) / 2 : ℝ) := by
    have hz : f.wave y * g.wave y = 0 := product_zero hdis y
    rcases mul_eq_zero.mp hz with h | h
    · simp [z, h, mul_pow, div_pow, hdC]
      ring
    · simp [z, h, div_pow, hdC]
  refine ⟨⟨z, ?_, ?_, hs.trans (union_subset f.supported g.supported), ?_⟩, ?_, hs⟩
  · intro n
    exact (Complex.ofRealCLM.contDiff.comp ((f.smooth n).div_const d)).add
      ((Complex.ofRealCLM.contDiff.comp ((g.smooth n).div_const d)).mul contDiff_const)
  · exact (f.compact.union g.compact).of_isClosed_subset isClosed_closure hs
  · calc
      (∫ y, ‖z y‖ ^ 2) = ∫ y, (f.wave y ^ 2 + g.wave y ^ 2) / 2 :=
        integral_congr_ae (Eventually.of_forall hnorm)
      _ = ((∫ y, f.wave y ^ 2) + ∫ y, g.wave y ^ 2) / 2 := by
        rw [integral_div (2 : ℝ) (fun y => f.wave y ^ 2 + g.wave y ^ 2), integral_add hf hg]
      _ = 1 := by rw [real_square_integral f, real_square_integral g]; norm_num
  · change (∫ y, z y ^ 2) = 0
    calc
      (∫ y, z y ^ 2) = ∫ y, (↑((f.wave y ^ 2 - g.wave y ^ 2) / 2 : ℝ) : ℂ) :=
        integral_congr_ae (Eventually.of_forall hsquare)
      _ = (↑(((∫ y, f.wave y ^ 2) - ∫ y, g.wave y ^ 2) / 2 : ℝ) : ℂ) := by
        rw [integral_complex_ofReal (f := fun y => (f.wave y ^ 2 - g.wave y ^ 2) / 2)]
        rw [integral_div (2 : ℝ) (fun y => f.wave y ^ 2 - g.wave y ^ 2), integral_sub hf hg]
      _ = 0 := by rw [real_square_integral f, real_square_integral g]; norm_num

section Mirror

variable {s : IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → IdleLaw.Order}
variable (A : PolygonView.Chart s μ shape)

private theorem mirror_continuousOn : ContinuousOn A.mirror A.patch :=
  (A.mirrorSmooth 0).continuousOn

private theorem mirror_support {U : Set Shape41} (hU : U ⊆ A.patch) (f : Packet ℂ U) :
    tsupport (f.wave ∘ A.mirror) ⊆ A.mirror '' tsupport f.wave := by
  have hcompact := f.compact.image_of_continuousOn
    ((mirror_continuousOn A).mono (f.supported.trans hU))
  apply closure_minimal _ hcompact.isClosed
  intro y hy
  exact ⟨A.mirror y, subset_tsupport f.wave hy, A.reflection y⟩

private theorem integral_whole_of_zero_outside {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Shape41 → E} {U : Set Shape41} (hU : MeasurableSet U)
    (hf : ∀ y ∉ U, f y = 0) : (∫ y in U, f y) = ∫ y, f y := by
  rw [← integral_indicator hU]
  congr 1
  funext y
  by_cases hy : y ∈ U
  · exact indicator_of_mem hy _
  · rw [indicator_of_notMem hy, hf y hy]

private theorem integral_mirror {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Shape41 → E} (hc : Continuous f) (hf : ∀ y ∉ A.patch, f y = 0) :
    (∫ y, f (A.mirror y)) = ∫ y, f y := by
  have hzero (y : Shape41) (hy : y ∉ A.patch) : f (A.mirror y) = 0 := by
    apply hf
    intro hm
    exact hy (A.reflection y ▸ A.mirrorPatch hm)
  calc
    (∫ y, f (A.mirror y)) = ∫ y in A.patch, f (A.mirror y) :=
      (integral_whole_of_zero_outside A.openPatch.measurableSet hzero).symm
    _ = ∫ y, f y ∂Measure.map A.mirror (volume.restrict A.patch) :=
      (integral_map A.mirrorVolume.measurable.aemeasurable hc.aestronglyMeasurable).symm
    _ = ∫ y in A.patch, f y := by rw [A.mirrorVolume.map_eq]
    _ = ∫ y, f y := integral_whole_of_zero_outside A.openPatch.measurableSet hf

/-- Transport a compactly supported packet by the chart mirror using
the chart's local smoothness and measure preservation. -/
def reflectedPacket {U : Set Shape41} (hU : U ⊆ A.patch) (f : Packet ℂ U) :
    Packet ℂ (A.mirror '' U) := by
  let g := f.wave ∘ A.mirror
  have hs := mirror_support A hU f
  have hpatch : tsupport g ⊆ A.patch :=
    hs.trans (image_subset_iff.mpr fun y hy => A.mirrorPatch (hU (f.supported hy)))
  refine ⟨g, ?_, ?_, hs.trans (image_mono f.supported), ?_⟩
  · intro n
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ A.patch
    · exact (f.smooth n).contDiffAt.comp y ((A.mirrorSmooth n).contDiffAt (A.openPatch.mem_nhds hy))
    · have hz : (0 : Shape41 → ℂ) =ᶠ[𝓝 y] g := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (fun h => hy (hpatch h))] with z hz
        exact (wave_zero hz).symm
      exact contDiffAt_const.congr_of_eventuallyEq hz.symm
  · have hc := f.compact.image_of_continuousOn ((mirror_continuousOn A).mono (f.supported.trans hU))
    exact hc.of_isClosed_subset isClosed_closure hs
  · change (∫ y, ‖f.wave (A.mirror y)‖ ^ 2) = 1
    rw [integral_mirror A (f := fun y => ‖f.wave y‖ ^ 2) (f.continuous.norm.pow 2)]
    · exact f.unit
    · intro y hy
      simp [wave_zero (fun h => hy (hU (f.supported h)))]


/-- A family along the two spatial signs. Its square vanishes under
integration separately on each of the two mirror copies. -/
structure SignedPackets (ι : Type*) (U : Set Shape41) where
  packet : Bool → ι → Packet ℂ A.patch
  located : ∀ m i, tsupport (packet m i).wave ⊆ if m then A.mirror '' U else U
  radius : ∀ m i, ∃ x, tsupport (packet m i).wave ⊆ Metric.ball x (r s.1 ^ (-1 / 2 : ℝ))
  mirror : ∀ m i y, (packet (!m) i).wave (A.mirror y) = (packet m i).wave y
  null : ∀ m i, (∫ y, (packet m i).wave y ^ 2) = 0
  separate : ∀ m, Pairwise (fun i j =>
    Disjoint (tsupport (packet m i).wave) (tsupport (packet m j).wave))

/-- Pair two disjoint real packets for each index, then pull back by
the physical mirror. The supplied support bounds keep each pair inside
one common ball on either reflected branch. -/
def signedPacketsOfReal {ι : Type*} {U : Set Shape41} (hpatch : U ⊆ A.patch)
    (b : ι × Bool → Packet ℝ U)
    (hb : Pairwise (fun i j => Disjoint (tsupport (b i).wave) (tsupport (b j).wave)))
    (hRadius : ∀ i, ∃ x, tsupport (b (i, false)).wave ∪ tsupport (b (i, true)).wave ⊆
      Metric.ball x (r s.1 ^ (-1 / 2 : ℝ)))
    (hMirrorRadius : ∀ i, ∃ x, A.mirror '' (tsupport (b (i, false)).wave ∪
      tsupport (b (i, true)).wave) ⊆ Metric.ball x (r s.1 ^ (-1 / 2 : ℝ))) :
    SignedPackets A ι U := by
  have hmir : A.mirror '' U ⊆ A.patch := image_subset_iff.mpr fun _ hy => A.mirrorPatch (hpatch hy)
  let z (i : ι) := nullPacket (b (i, false)) (b (i, true))
    (hb (by simp : (i, false) ≠ (i, true)))
  let f (i : ι) := (z i).val
  have hsep : Pairwise (fun i j => Disjoint (tsupport (f i).wave) (tsupport (f j).wave)) := by
    intro i j hij
    refine Disjoint.mono (z i).property.2 (z j).property.2 ?_
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      exact hb (fun he => hij (congrArg Prod.fst he))
  let packet : Bool → ι → Packet ℂ A.patch
    | false, i => (f i).mono hpatch
    | true, i => (reflectedPacket A hpatch (f i)).mono hmir
  refine ⟨packet, ?_, ?_, ?_, ?_, ?_⟩
  · intro m i
    cases m
    · exact (f i).supported
    · exact (reflectedPacket A hpatch (f i)).supported
  · intro m i
    cases m
    · obtain ⟨x, hx⟩ := hRadius i
      exact ⟨x, (z i).property.2.trans hx⟩
    · obtain ⟨x, hx⟩ := hMirrorRadius i
      exact ⟨x, (mirror_support A hpatch (f i)).trans ((image_mono (z i).property.2).trans hx)⟩
  · intro m i y
    cases m
    · change (f i).wave (A.mirror (A.mirror y)) = (f i).wave y
      rw [A.reflection]
    · rfl
  · intro m i
    cases m
    · exact (z i).property.1
    · change (∫ y, (f i).wave (A.mirror y) ^ 2) = 0
      rw [integral_mirror A (f := fun y => (f i).wave y ^ 2) ((f i).continuous.pow 2)]
      · exact (z i).property.1
      · intro y hy
        simp [wave_zero (fun h => hy (hpatch ((f i).supported h)))]
  · intro m i j hij
    cases m
    · exact hsep hij
    · apply Disjoint.mono (mirror_support A hpatch (f i)) (mirror_support A hpatch (f j))
      apply disjoint_left.mpr
      intro y hy hz
      obtain ⟨a, ha, rfl⟩ := hy
      obtain ⟨c, hc, he⟩ := hz
      have hca := A.reflection.injective he
      subst c
      exact disjoint_left.mp (hsep hij) ha hc

/-- Shrink the original patch against the ball about its center and
the inverse image of the ball about its mirror. This gives the literal
radius bound on both copies even when the mirror distorts distances. -/
theorem exists_signedPackets (ι : Type*) [Countable ι] {U : Set Shape41}
    (hU : IsOpen U) (hne : U.Nonempty) (hpatch : U ⊆ A.patch) :
    Nonempty (SignedPackets A ι U) := by
  obtain ⟨x, hx⟩ := hne
  let R := r s.1 ^ (-1 / 2 : ℝ)
  let B := Metric.ball x R
  let C := Metric.ball (A.mirror x) R
  let V := (U ∩ B) ∩ (A.patch ∩ A.mirror ⁻¹' C)
  have hV : IsOpen V := (hU.inter Metric.isOpen_ball).inter
    ((mirror_continuousOn A).isOpen_inter_preimage A.openPatch Metric.isOpen_ball)
  have hxV : x ∈ V := ⟨⟨hx, Metric.mem_ball_self (radius_pos s)⟩,
    hpatch hx, Metric.mem_ball_self (radius_pos s)⟩
  have hVU : V ⊆ U := fun _ hy => hy.1.1
  have hVB : V ⊆ B := fun _ hy => hy.1.2
  have hVC : A.mirror '' V ⊆ C := image_subset_iff.mpr fun _ hy => hy.2.2
  obtain ⟨b, hb⟩ := exists_realPackets (ι × Bool) hV ⟨x, hxV⟩
  refine ⟨signedPacketsOfReal A hpatch (fun i => (b i).mono hVU) hb ?_ ?_⟩
  · intro i
    exact ⟨x, (union_subset (b (i, false)).supported (b (i, true)).supported).trans hVB⟩
  · intro i
    exact ⟨A.mirror x, (image_mono
      (union_subset (b (i, false)).supported (b (i, true)).supported)).trans hVC⟩

private theorem mate_of_product {U V W : Set Shape41} (f : Packet ℂ U) (g : Packet ℂ V)
    (h : Packet ℂ W) (hm : ∀ y, g.wave (A.mirror y) = h.wave y)
    (hz : (∫ y, f.wave y * h.wave y) = 0) : A.mateOrthogonal f.wave g.wave := by
  have he : (fun y => conj (f.wave y) * A.timeReverse g.wave y) =
      fun y => conj (f.wave y * h.wave y) := by
    funext y
    rw [Chart.timeReverse, hm, map_mul]
  unfold Chart.mateOrthogonal
  dsimp only
  rw [he]
  constructor
  · have hf : Continuous (fun y => conj (f.wave y * h.wave y)) :=
      Complex.continuous_conj.comp (f.continuous.mul h.continuous)
    have hcompact : HasCompactSupport (fun y => conj (f.wave y * h.wave y)) :=
      (f.compact.mul_right (f' := h.wave)).comp_left (g := conj) (map_zero _)
    exact hf.integrable_of_hasCompactSupport hcompact
  · rw [integral_conj (f := fun y => f.wave y * h.wave y), hz, map_zero]

private theorem bilinearOfDisjoint {U V : Set Shape41} (f : Packet ℂ U) (g : Packet ℂ V)
    (h : Disjoint (tsupport f.wave) (tsupport g.wave)) :
    (∫ y, f.wave y * g.wave y) = 0 := by
  simp only [product_zero h, integral_zero]


private theorem coordinates_reflect {y : Shape41} {ζ : ℝ} (hy : A.hasCoordinates y ζ) :
    A.hasCoordinates (A.mirror y) ζ := by
  intro P hP g hg
  have hf := hy (-P) (by simpa only [norm_neg] using hP) g hg
  unfold Chart.hasScalarFiber at hf ⊢
  rw [A.reflectedOdd]
  ext ξ
  have he :
      (g,P,ζ,A.mirror y,ξ) ∈ A.domain (A.oddShape y) ↔
        (g,-P,ζ,y,-ξ) ∈ A.domain (A.oddShape y) := by
    constructor
    · intro h
      simpa [reflect, Row.frame, Row.momentum, Row.energy, Row.shape, Row.scalar,
        A.reflection y] using (A.reflected _ _ h).1
    · intro h
      simpa [reflect, Row.frame, Row.momentum, Row.energy, Row.shape, Row.scalar] using
        (A.reflected _ _ h).1
  change (g,P,ζ,A.mirror y,ξ) ∈ A.domain (A.oddShape y) ↔ _
  rw [he, ← mem_ofPred_eq (p := fun ξ => (g,-P,ζ,y,ξ) ∈ A.domain (A.oddShape y)), hf]
  cases A.oddShape y
  · simp
  · simp [A.scalarProfile.2.1 ξ]

/-- The geometric input is an actual nonempty arm patch on the
unreflected spatial side, carrying the specified energy fibers. -/
structure PhysicalPatch (arm : PolygonView.Arm) (odd : Bool) (energies : Set ℝ) where
  region : Set Shape41
  isOpen : IsOpen region
  nonempty : region.Nonempty
  subsetPatch : region ⊆ A.patch
  signs : ∀ y ∈ region, A.signs y = (false, odd)
  armAt : ∀ y ∈ region, A.armAt y = arm
  reflectedArmAt : ∀ y ∈ region, A.armAt (A.mirror y) = arm
  coordinates : ∀ y ∈ region, ∀ ζ ∈ energies, A.hasCoordinates y ζ

private theorem located_physical {ι : Type*} {arm : PolygonView.Arm} {odd : Bool}
    {energies : Set ℝ} (Q : PhysicalPatch A arm odd energies) (D : SignedPackets A ι Q.region)
    (m : Bool) (i : ι) (y : Shape41) (hy : y ∈ tsupport (D.packet m i).wave) :
    A.armAt y = arm ∧ A.signs y = (m, odd) ∧ y ∈ A.patch ∧
      ∀ ζ ∈ energies, A.hasCoordinates y ζ := by
  cases m
  · have hz : y ∈ Q.region := D.located false i hy
    exact ⟨Q.armAt y hz, Q.signs y hz, Q.subsetPatch hz, Q.coordinates y hz⟩
  · obtain ⟨z, hz, rfl⟩ : y ∈ A.mirror '' Q.region := D.located true i hy
    have hsign := Q.signs z hz
    refine ⟨Q.reflectedArmAt z hz, ?_, A.mirrorPatch (Q.subsetPatch hz), ?_⟩
    · change (A.isMirror (A.mirror z), A.oddShape (A.mirror z)) = (true, odd)
      rw [(A.reflectedSigns z).1, A.reflectedOdd]
      change (A.isMirror z, A.oddShape z) = (false, odd) at hsign
      exact congrArg (fun p : Bool × Bool => (!p.1, p.2)) hsign
    · intro ζ hζ
      exact coordinates_reflect A (Q.coordinates z hz ζ hζ)

/-- The arm patches supplied by the physical chart. Live arms have
coordinates on all pulse supports. Spent arms retain every date label,
including the absent date, across the entire radial window. -/
structure PhysicalPatches (p : Packed s) where
  live : ∀ (a : Fin 2) (odd : Bool),
    PhysicalPatch A (.live a) odd (⋃ j : Fin p.bins, tsupport (p.pulse j))
  spent : ∀ (a : Fin 3) (odd : Bool) (t : Option ℕ),
    PhysicalPatch A (.spent a t) odd (Icc (reserve s / 2) (2 * reserve s))

private def livePackets {p : Packed s} (Q : PhysicalPatches A p) (a : Fin 2) (odd : Bool) :
    SignedPackets A (Σ j, Fin (p.size j)) (Q.live a odd).region :=
  Classical.choice (exists_signedPackets A _ (Q.live a odd).isOpen (Q.live a odd).nonempty
    (Q.live a odd).subsetPatch)

private def spentPackets {p : Packed s} (Q : PhysicalPatches A p) (a : Fin 3) (odd : Bool)
    (t : Option ℕ) : SignedPackets A Unit (Q.spent a odd t).region :=
  Classical.choice (exists_signedPackets A _ (Q.spent a odd t).isOpen (Q.spent a odd t).nonempty
    (Q.spent a odd t).subsetPatch)

private theorem live_product_zero {p : Packed s} (Q : PhysicalPatches A p)
    (L : ∀ (a : Fin 2) odd, SignedPackets A (Σ j, Fin (p.size j)) (Q.live a odd).region)
    (a : Fin 2)
    (e d : PartnerFrame.Signs) (i j : Σ k, Fin (p.size k)) :
    (∫ y, ((L a e.2).packet e.1 i).wave y *
      ((L a d.2).packet d.1 j).wave y) = 0 := by
  by_cases hs : e = d
  · subst d
    by_cases hij : i = j
    · subst j
      simpa only [pow_two] using (L a e.2).null e.1 i
    · exact bilinearOfDisjoint _ _ ((L a e.2).separate e.1 hij)
  · apply bilinearOfDisjoint
    refine disjoint_left.mpr fun y hy hz => hs ?_
    have hye := (located_physical A (Q.live a e.2) (L a e.2) e.1 i y hy).2.1
    have hyd := (located_physical A (Q.live a d.2) (L a d.2) d.1 j y hz).2.1
    exact hye.symm.trans hyd

private theorem spent_product_zero {p : Packed s} (Q : PhysicalPatches A p)
    (S : ∀ (a : Fin 3) odd t, SignedPackets A Unit (Q.spent a odd t).region)
    (a : Fin 3)
    (e d : PartnerFrame.Signs) (t u : Option ℕ) :
    (∫ y, ((S a e.2 t).packet e.1 ()).wave y *
      ((S a d.2 u).packet d.1 ()).wave y) = 0 := by
  by_cases h : e = d ∧ t = u
  · obtain ⟨rfl, rfl⟩ := h
    simpa only [pow_two] using (S a e.2 t).null e.1 ()
  · apply bilinearOfDisjoint
    refine disjoint_left.mpr fun y hy hz => h ?_
    obtain ⟨he, hes, _, _⟩ :=
      located_physical A (Q.spent a e.2 t) (S a e.2 t) e.1 () y hy
    obtain ⟨hd, hds, _, _⟩ :=
      located_physical A (Q.spent a d.2 u) (S a d.2 u) d.1 () y hz
    exact ⟨hes.symm.trans hds, (PolygonView.Arm.spent.inj (he.symm.trans hd)).2⟩

/-- Assemble the canonical signed shape assignments from the supplied
live and spent packets, preserving their supports and phases. -/
def shapesOfPackets {p : Packed s} (Q : PhysicalPatches A p)
    (L : ∀ (a : Fin 2) odd, SignedPackets A (Σ j, Fin (p.size j)) (Q.live a odd).region)
    (S : ∀ (a : Fin 3) odd t, SignedPackets A Unit (Q.spent a odd t).region) :
    PolygonView.Shapes A p where
  live a e j l := ((L a e.2).packet e.1 ⟨j, l⟩).wave
  spent a e t := ((S a e.2 t).packet e.1 ()).wave
  liveLaw a e j l := by
    let D := L a e.2
    let i : Σ k, Fin (p.size k) := ⟨j, l⟩
    refine ⟨(D.packet e.1 i).smooth, (D.packet e.1 i).unit, D.radius e.1 i, ?_,
      fun k m h => D.separate e.1 h⟩
    intro y hy
    obtain ⟨ha, hs, hp, hζ⟩ := located_physical A (Q.live a e.2) D e.1 i y hy
    exact ⟨ha, hs, hp, fun ζ h => hζ ζ (mem_iUnion.mpr ⟨j, h⟩)⟩
  spentLaw a e t := by
    let D := S a e.2 t
    exact ⟨(D.packet e.1 ()).smooth, (D.packet e.1 ()).unit, D.radius e.1 (),
      located_physical A (Q.spent a e.2 t) D e.1 ()⟩
  liveMirror a e j l y := (L a e.2).mirror e.1 ⟨j, l⟩ y
  spentMirror a e t y := (S a e.2 t).mirror e.1 () y
  liveMateOrthogonal a e e' j l k i := by
    apply mate_of_product A _ _ ((L a e'.2).packet (!e'.1) ⟨k, i⟩)
    · intro y
      simpa only [Bool.not_not] using (L a e'.2).mirror (!e'.1) ⟨k, i⟩ y
    · exact live_product_zero A Q L a e (flipSpatial e') ⟨j, l⟩ ⟨k, i⟩
  spentMateOrthogonal a e e' t t' := by
    apply mate_of_product A _ _ ((S a e'.2 t').packet (!e'.1) ())
    · intro y
      simpa only [Bool.not_not] using (S a e'.2 t').mirror (!e'.1) () y
    · exact spent_product_zero A Q S a e (flipSpatial e') t t'


/-- The canonical signed live and spent shape packets on supplied
physical coordinate patches. Reflected packets are pullbacks, so the
mirror equations hold pointwise on the whole shape space. -/
def shapes {p : Packed s} (Q : PhysicalPatches A p) : PolygonView.Shapes A p :=
  shapesOfPackets A Q (livePackets A Q) (spentPackets A Q)

end Mirror

end QG.Scalar.Microscopic.PackedShapeDigits
