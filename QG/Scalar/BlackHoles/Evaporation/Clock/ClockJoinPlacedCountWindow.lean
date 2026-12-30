import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCountWindow
import QG.Canonical.BlackHoles.Precut
import QG.Canonical.BlackHoles.PostCut
import QG.Scalar.Scattering.Collision.Generators.Core
import QG.Scalar.Fields.Occupation.FockSector

/-! Native count bounds for the literal old precut and the high travelling
wave before packing. The joint cutoff retains their closed product span. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Witness QG.Recognition
open QG.Canonical
open QG.Scalar.Microscopic (openingWaveCombine visitSectors)
open QG.Scalar.Records (swapLegs jointCountProjection_apply wholeCountSector_star wholeCountSector_disjoint)
open QG.Scalar.Scattering (finiteCount_iff)
open scoped Classical

namespace QG.Scalar.Evaporation.ClockJoinPlacedCountWindow

open ClockJoinCountWindow

/-- The integer ceiling implemented by the literal old number cut. -/
def oldPrecutCap (s : IdleLaw.Setting) : ℕ := ⌊r s.1 ^ (17 / 8 : ℝ)⌋₊

/-- The integer ceiling in the high travelling test before packing. -/
def highTravelCap (s : IdleLaw.Setting) : ℕ := ⌊r s.1 ^ (4 : ℕ)⌋₊

variable {c : Constants} {x : Realized c}

/-- A native energy projection preserves a previously imposed count window. -/
theorem finiteCount_energyProjection {N : ℕ} {u : x.H.E} (hu : finiteCount x N u)
    {E : Set ℝ} (hE : MeasurableSet E) : finiteCount x N (x.F.energy.P E u) := by
  apply (finiteCount_iff N _).mpr
  intro n hn
  rw [x.F.totalEnergy E hE]
  filter_upwards [(finiteCount_iff N u).mp hu n hn,
    x.F.particles (Prod.fst ⁻¹' E) (measurable_fst hE) n u] with k hk hEwave
  rw [hEwave]
  split_ifs <;> simp only [hk, Pi.zero_apply]

private theorem oldPrecut_number_finiteCount (s : IdleLaw.Setting) (v : x.H.E) :
    finiteCount x (oldPrecutCap s) (Precut.numberCut x s v) := by
  apply (finiteCount_iff _ _).mpr
  intro n hn
  have hn' : (n : ℝ) ∉ Icc 0 (r s.1 ^ (17 / 8 : ℝ)) :=
    fun hm => (not_le_of_gt hn) (Nat.le_floor hm.2)
  filter_upwards [x.F.count (Icc 0 (r s.1 ^ (17 / 8 : ℝ))) measurableSet_Icc n v] with k hk
  change x.F.wave n (Precut.numberCut x s v) k = (0 : Spins n → ℂ)
  simpa only [Precut.numberCut, ite_eq_right hn'] using hk

/-- The actual old precut produces a vector in the old native count
window at almost every recoil point, for an arbitrary original input. -/
theorem oldPrecut_finiteCount_ae {H : QG.ScalarModel.Null.Harmonics} {s : IdleLaw.Setting}
    {radial : ℝ → ℝ} {price : ℝ} {L : Finset Multiplet}
    (D : Precut.Data x H s radial price L) (v : Precut.Space x.H) :
    ∀ᵐ q ∂volume, finiteCount x (oldPrecutCap s) (D.apply v q) := by
  filter_upwards [D.apply_ae v] with q hq
  rw [hq]
  change finiteCount x (oldPrecutCap s) (Precut.energyCut x s price (Precut.numberCut x s
    (D.oldBand (D.fourier.symm (Precut.retainFourier s (D.fourier (D.guarded v))) q))))
  apply finiteCount_energyProjection (oldPrecut_number_finiteCount s _)
  exact measurableSet_le ((continuous_id.div_const _).sub continuous_const).abs.measurable
    measurable_const

/-- The actual before-packing travelling wave lies in the high native
count window by the travelling test on the original Fock waves. -/
theorem highPostCut_before_finiteCount (s : IdleLaw.Setting) {C : ℝ} {m : ℕ}
    (hm : threshold s < mass s m) {v w : x.H.E} (hw : PostCut.Before x s C m v w) :
    finiteCount x (highTravelCap s) w := by
  apply (finiteCount_iff _ _).mpr
  intro n hn
  filter_upwards [hw n] with k hk
  have hTravel : ¬ PostCut.Travel c s C m k :=
    fun ht => (not_le_of_gt hn) (Nat.le_floor (ht.2 hm).1)
  exact hk.trans (ite_eq_right hTravel)

private theorem nativeCount_sum_of_finiteCount (x : Realized c) {N : ℕ} {v : x.H.E}
    (hv : finiteCount x N v) :
    (∑ i ∈ Finset.range (N + 1), nativeCount x i v) = v := by
  apply (visitSectors x).ext
  intro n
  have hSum := QG.Scalar.Fields.wave_sum (visitSectors x) (Finset.range (N + 1))
    (fun i => nativeCount x i v) n
  have hEach := eventuallyEq_sum (s := Finset.range (N + 1))
    (f := fun i => x.F.wave n (nativeCount x i v))
    (g := fun i => if i = n then x.F.wave n v else 0)
    (fun i _ => by
      filter_upwards [x.F.count {(i : ℝ)} (measurableSet_singleton _) n v] with k hk
      change x.F.wave n (x.F.number.P {(i : ℝ)} v) k =
        (if i = n then x.F.wave n v else 0) k
      rw [hk]
      by_cases hin : i = n
      · subst i
        simp only [mem_singleton_iff, ite_true]
      · have hni : n ≠ i := Ne.symm hin
        simp only [mem_singleton_iff, Nat.cast_inj, hin, hni, ite_false, Pi.zero_apply])
  change x.F.wave n (∑ i ∈ Finset.range (N + 1), nativeCount x i v) =ᵐ[volume] x.F.wave n v
  refine hSum.trans (hEach.trans ?_)
  rw [Finset.sum_ite_eq']
  by_cases hn : n ≤ N
  · simpa only [Finset.mem_range_succ_iff, hn, ite_eq_left] using
      (EventuallyEq.rfl : x.F.wave n v =ᵐ[volume] x.F.wave n v)
  · simpa only [Finset.mem_range_succ_iff, hn, ite_false] using
      ((finiteCount_iff N v).mp hv n (lt_of_not_ge hn)).symm

private theorem nativeCount_on_sector (x : Realized c) (i n : ℕ) (v : x.H.E) :
    nativeCount x i (nativeCount x n v) = if i = n then nativeCount x n v else 0 := by
  by_cases h : i = n
  · subst i
    rw [ite_eq_left rfl]
    exact DFunLike.congr_fun (wholeCountSector_star x.F.number n).isIdempotentElem.eq v
  · rw [ite_eq_right h]
    exact DFunLike.congr_fun (wholeCountSector_disjoint x.F.number h) v

variable (x) (h : QG.ScalarModel.Null.Harmonics) (s : IdleLaw.Setting)

local notation "J" => openingWaveCombine x h s

private theorem pair_eq_sum_of_finiteCount {a b : ℕ} {v w : x.H.E}
    (hv : finiteCount x a v) (hw : finiteCount x b w) :
    (J).joint.pair v w =
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
        (J).joint.pair (nativeCount x i v) (nativeCount x j w) := by
  let S := (J).joint
  calc
    _ = S.pair (∑ i ∈ Finset.range (a + 1), nativeCount x i v)
        (∑ j ∈ Finset.range (b + 1), nativeCount x j w) := by
      rw [nativeCount_sum_of_finiteCount x hv, nativeCount_sum_of_finiteCount x hw]
    _ = _ := by
      change pairWith S (∑ j ∈ Finset.range (b + 1), nativeCount x j w)
        (∑ i ∈ Finset.range (a + 1), nativeCount x i v) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      change pairWith (swapLegs S) (nativeCount x i v)
        (∑ j ∈ Finset.range (b + 1), nativeCount x j w) = _
      rw [map_sum]
      rfl

/-- The literal joint cutoff fixes every product of vectors in the two
native count windows whenever the cap covers the sum of those windows. -/
theorem nativeJointCutoff_pair_of_finiteCount {a b cap : ℕ} {v w : x.H.E}
    (hcap : a + b ≤ cap) (hv : finiteCount x a v) (hw : finiteCount x b w) :
    nativeJointCutoff x h s cap ((J).joint.pair v w) = (J).joint.pair v w := by
  rw [pair_eq_sum_of_finiteCount x h s hv hw, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hij : i + j ≤ cap := le_trans
    (Nat.add_le_add (Finset.mem_range_succ_iff.mp hi) (Finset.mem_range_succ_iff.mp hj)) hcap
  rw [nativeJointCutoff, jointCountProjection_apply (J).joint _ _ cap i j _ _
    (fun k => nativeCount_on_sector x k i v) (fun k => nativeCount_on_sector x k j w),
    ite_eq_left hij]

/-- Entangled input sections generated by products of the two native
count windows. The windows are on the original two waves. -/
def nativeWindowPairs (a b : ℕ) : Submodule ℂ (J).total.E :=
  (Submodule.span ℂ {u | ∃ v w : x.H.E,
    u = (J).joint.pair v w ∧ finiteCount x a v ∧ finiteCount x b w}).topologicalClosure

/-- The joint cutoff fixes the entire native closed product span. -/
theorem nativeJointCutoff_eq_self_of_mem {a b cap : ℕ} (hcap : a + b ≤ cap)
    {u : (J).total.E} (hu : u ∈ nativeWindowPairs x h s a b) :
    nativeJointCutoff x h s cap u = u := by
  let T : Op (J).total := nativeJointCutoff x h s cap - 1
  have hKer : nativeWindowPairs x h s a b ≤ T.ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) T.isClosed_ker
    rintro _ ⟨v, w, rfl, hv, hw⟩
    change nativeJointCutoff x h s cap ((J).joint.pair v w) - (J).joint.pair v w = 0
    exact sub_eq_zero.mpr (nativeJointCutoff_pair_of_finiteCount x h s hcap hv hw)
  exact sub_eq_zero.mp (hKer hu)

/-- The exact old and high travelling ceilings before any separate
terminal or live branch allowance. -/
def placedHighCap (s : IdleLaw.Setting) : ℕ := oldPrecutCap s + highTravelCap s

/-- The before-packing high travelling wave and the literal old
precut give generators of the placed high window at almost every
recoil point. -/
theorem oldPrecut_highBefore_pair_mem_ae {H : QG.ScalarModel.Null.Harmonics}
    {radial : ℝ → ℝ} {price : ℝ} {L : Finset Multiplet}
    (D : Precut.Data x H s radial price L) (v : Precut.Space x.H)
    {C : ℝ} {m : ℕ} (hm : threshold s < mass s m)
    {newInput newTravel : Four → x.H.E}
    (hBefore : ∀ᵐ q ∂volume, PostCut.Before x s C m (newInput q) (newTravel q)) :
    ∀ᵐ q ∂volume, (J).joint.pair (D.apply v q) (newTravel q) ∈
      nativeWindowPairs x h s (oldPrecutCap s) (highTravelCap s) := by
  filter_upwards [oldPrecut_finiteCount_ae D v, hBefore] with q hOld hNew
  exact Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨D.apply v q, newTravel q, rfl, hOld, highPostCut_before_finiteCount s hm hNew⟩)

/-- At the placed high cap the coherent joined section is fixed when
its membership in the actual window span holds almost everywhere. -/
theorem placedHighCutoff_eq_self_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : α → (J).total.E)
    (hu : ∀ᵐ q ∂μ, u q ∈ nativeWindowPairs x h s (oldPrecutCap s) (highTravelCap s)) :
    ∀ᵐ q ∂μ, nativeJointCutoff x h s (placedHighCap s) (u q) = u q :=
  hu.mono fun _ hq => nativeJointCutoff_eq_self_of_mem x h s le_rfl hq

/-- For an additional terminal or live branch, the newer placed row
supplies its own explicit count bound. -/
theorem oldPrecut_pair_cutoff_ae {H : QG.ScalarModel.Null.Harmonics}
    {radial : ℝ → ℝ} {price : ℝ} {L : Finset Multiplet}
    (D : Precut.Data x H s radial price L) (v : Precut.Space x.H)
    (N : ℕ) (newRow : Four → x.H.E) (hNew : ∀ᵐ q ∂volume, finiteCount x N (newRow q)) :
    ∀ᵐ q ∂volume, nativeJointCutoff x h s (oldPrecutCap s + N)
      ((J).joint.pair (D.apply v q) (newRow q)) = (J).joint.pair (D.apply v q) (newRow q) := by
  filter_upwards [oldPrecut_finiteCount_ae D v, hNew] with q ho hn
  exact nativeJointCutoff_pair_of_finiteCount x h s le_rfl ho hn

end QG.Scalar.Evaporation.ClockJoinPlacedCountWindow
