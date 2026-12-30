import QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadGeometry
import QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

/-! Ordinary energy graph control of the fixed head, its adjoint and the
canonical unitary completion. Refined bins are summed inside each strip. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Spectral
open QG.Canonical.BindingRanges QG.Scalar.Binding.BindingChainAssembly
open scoped Classical BigOperators

namespace QG.Scalar.Binding.BindingCompletionGraph

open private graph_sum from QG.Scalar.BlackHoles.Binding.Vacancies.Shift
open private power_on_band cut_norm_le from QG.Scalar.BlackHoles.Binding.Vacancies.BindingShiftGraphBounds
open private mass_pos ordinaryEnergy_nonnegative rowSpan_fixes_energy le_half_scale
  summable_inverseFourth_max from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private block_lower_ge from QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadSupport
open private fixedProjection from QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadBins
open private strip_project from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly
open private projection_apply_norm_le from QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedTableDomain

/-- `GraphControl` on the ordinary graph domains, also for nonunitary bounded maps. -/
def OperatorGraphControl {H : Hilbert} (S : Spectrum H) (T : Op H) : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∃ q C : ℝ, 0 ≤ q ∧ 0 < C ∧
    ∀ v : (S.power q).domain, S.graphBound r (T v) (C * ‖S.power q v‖)

namespace OperatorGraphControl

variable {H : Hilbert} {S : Spectrum H} {A B : Op H}

theorem mul (hA : OperatorGraphControl S A) (hB : OperatorGraphControl S B) :
    OperatorGraphControl S (A * B) := by
  intro r hr
  obtain ⟨s, C, hs, hC, hA⟩ := hA r hr
  obtain ⟨q, D, hq, hD, hB⟩ := hB s hs
  refine ⟨q, C * D, hq, mul_pos hC hD, fun v => ?_⟩
  obtain ⟨w, ⟨hw, hvalue⟩, hnorm⟩ := hB v
  obtain ⟨z, hz, hbound⟩ := hA ⟨B v, hw⟩
  rw [hvalue] at hbound
  exact ⟨z, hz, hbound.trans ((mul_le_mul_of_nonneg_left hnorm hC.le).trans_eq (mul_assoc _ _ _).symm)⟩

theorem add (hS : S.nonnegative) (hA : OperatorGraphControl S A) (hB : OperatorGraphControl S B) :
    OperatorGraphControl S (A + B) := by
  intro r hr
  obtain ⟨q, C, hq, hC, hA⟩ := hA r hr
  obtain ⟨s, D, _hs, hD, hB⟩ := hB r hr
  refine ⟨max q s, C + D, hq.trans (le_max_left _ _), add_pos hC hD, fun v => ?_⟩
  have hv : Graph (S.power (max q s)) v (S.power (max q s) v) := ⟨v.property, rfl⟩
  obtain ⟨wA, ⟨hwA, heA⟩, hnA⟩ := powerMono hS (le_max_left q s) hv
  obtain ⟨wB, ⟨hwB, heB⟩, hnB⟩ := powerMono hS (le_max_right q s) hv
  obtain ⟨zA, hzA, hboundA⟩ := hA ⟨v, hwA⟩
  obtain ⟨zB, hzB, hboundB⟩ := hB ⟨v, hwB⟩
  rw [heA] at hboundA
  rw [heB] at hboundB
  refine ⟨zA + zB, graphMem.mpr ((S.power r).graph.add_mem (graphMem.mp hzA) (graphMem.mp hzB)), ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (hboundA.trans (mul_le_mul_of_nonneg_left hnA hC.le))
    (hboundB.trans (mul_le_mul_of_nonneg_left hnB hD.le)))

end OperatorGraphControl

private theorem block_graph {H : Hilbert} {ι : Type} (S : Spectrum H) (T : Op H)
    (F : ι → Op H) (l u : ι → ℝ) (hl : ∀ a, 0 ≤ l a) (hlu : ∀ a, l a ≤ u a)
    (forward : ∀ a, S.P (Icc (l a) (u a)) * F a = F a)
    (backward : ∀ a, F a * S.P (Icc (l a) (u a)) = F a)
    (hSum : ∀ v, HasSum (fun a => F a v) (T v)) {B K : ℝ} (hB : 0 ≤ B) (hK : 0 < K)
    (hNorm : ∀ a v, ‖F a v‖ ≤ B * ‖v‖)
    (upper : ∀ a, 1 + u a ≤ K * (1 + l a) ^ (2 : ℝ))
    (inverse : Summable fun a => (1 + l a) ^ (-4 : ℝ)) : OperatorGraphControl S T := by
  intro r hr
  let q := 2 * r + 4
  let weight a := BindingShiftGraphBounds.bandWeight (l a) (u a) r q
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hw0 (a : ι) : 0 ≤ weight a := by
    unfold weight BindingShiftGraphBounds.bandWeight
    exact mul_nonneg (Real.rpow_nonneg (by linarith [hl a, hlu a]) _)
      (Real.rpow_nonneg (by linarith [hl a]) _)
  have hw (a : ι) : weight a ≤ K ^ r * (1 + l a) ^ (-4 : ℝ) := by
    have hL : 0 < 1 + l a := by linarith [hl a]
    unfold weight BindingShiftGraphBounds.bandWeight
    calc
      _ ≤ (K * (1 + l a) ^ (2 : ℝ)) ^ r * (1 + l a) ^ (-q) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by linarith [hl a, hlu a]) (upper a) hr)
          (Real.rpow_nonneg hL.le _)
      _ = _ := by
        rw [Real.mul_rpow hK.le (Real.rpow_nonneg hL.le _), ← Real.rpow_mul hL.le,
          mul_assoc, ← Real.rpow_add hL]
        rw [show (2 : ℝ) * r + -q = -4 by dsimp [q]; ring]
  have hweight := (inverse.mul_left (K ^ r)).of_nonneg_of_le hw0 hw
  let C := 1 + B * ∑' a, weight a
  have hC : 0 < C := by
    have hm : 0 ≤ B * ∑' a, weight a := mul_nonneg hB (tsum_nonneg hw0)
    dsimp only [C]
    linarith
  refine ⟨q, C, hq, hC, fun v => ?_⟩
  let w := S.power q v
  have hv : Graph (S.power q) v w := ⟨v.property, rfl⟩
  have hc (a : ι) : ‖F a v‖ ≤ B * ((1 + l a) ^ (-q) * ‖w‖) := by
    rw [← DFunLike.congr_fun (backward a) (v : H.E)]
    exact (hNorm a _).trans (mul_le_mul_of_nonneg_left (cut_norm_le S hq (hl a) hv) hB)
  have hf (a : ι) : S.P (Icc (l a) (u a)) (F a v) = F a v :=
    DFunLike.congr_fun (forward a) (v : H.E)
  choose z hz hzn using fun a => power_on_band S hr (hl a) (hlu a) (hf a)
  have hb (a : ι) : ‖z a‖ ≤ (B * weight a) * ‖w‖ := by
    calc
      _ ≤ (1 + u a)^r * ‖F a v‖ := hzn a
      _ ≤ (1 + u a)^r * (B * ((1 + l a)^(-q) * ‖w‖)) :=
        mul_le_mul_of_nonneg_left (hc a) (Real.rpow_nonneg (by linarith [hl a, hlu a]) _)
      _ = _ := by unfold weight BindingShiftGraphBounds.bandWeight; ring
  have hm := (hweight.mul_left B).mul_right ‖w‖
  have hn := hm.of_nonneg_of_le (fun a => norm_nonneg (z a)) hb
  have hclosed : IsClosed {y : H.E × H.E | Graph (S.power r) y.1 y.2} := by
    rw [show {y : H.E × H.E | Graph (S.power r) y.1 y.2} = (S.power r).graph by
      ext y
      exact graphMem]
    exact powerClosed S r
  refine ⟨∑' a, z a, graph_sum hclosed (hSum v) (hm.of_norm_bounded hb).hasSum hz, ?_⟩
  calc
    _ ≤ ∑' a, ‖z a‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' a, (B * weight a) * ‖w‖ := hn.tsum_le_tsum hb hm
    _ = (B * ∑' a, weight a) * ‖w‖ := by rw [tsum_mul_right, tsum_mul_left]
    _ ≤ C * ‖w‖ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)

variable {c : Constants} {x : Realized c} {f : Factors x}
  {b : Radius} {p : Body.Calibration b} {j : ℕ}

/-- The actual destination kinetic event of every refined bin, expressed in
physical energy units. The head is supplied by the physical insertions. -/
def ExactBinSupport (G : FixedCompression.Inputs p x j) (V : Op x.H) : Prop :=
  ∀ a : BindingHeadBins.Index, ∀ v : BindingHeadBins.component G a,
    x.F.energy.P ((fun e : ℝ => e / c.mass) ⁻¹' BindingHeadBins.window a.2) (V v.val) = V v.val

/-- The energy coordinate of the framed insertion is the physical energy divided by mass. -/
theorem insertion_energy_eq (c : Constants) (e : ℝ) : (c.length / c.hbar) * e = e / c.mass := by
  have h : c.mass * c.length = c.hbar := by
    unfold Constants.mass Constants.length
    rw [← Real.sqrt_mul (div_nonneg c.quantum.le c.gravity.le),
      show c.hbar / c.G * (c.G * c.hbar) = c.hbar ^ 2 by field_simp [c.gravity.ne'],
      Real.sqrt_sq c.quantum.le]
  apply (eq_div_iff (mass_pos (c := c)).ne').mpr
  field_simp [c.quantum.ne']
  nlinarith only [congrArg (fun t : ℝ => t * e) h]

private def stripBinEquiv : BindingHeadBins.Index ≃ Σ a : ℕ × ℕ, Fin (BindingMesh.count a.2) where
  toFun a := ⟨(a.1, a.2.1), a.2.2⟩
  invFun a := (a.1.1, ⟨a.1.2, a.2⟩)
  left_inv := by rintro ⟨m, i, k⟩; rfl
  right_inv := by rintro ⟨⟨m, i⟩, k⟩; rfl

/-- The unconditional sum of the whole strip projections reconstructs the
fixed projection. Each inner sum has only the bins of that strip. -/
theorem strip_sum (G : FixedCompression.Inputs p x j) (v : x.H.E) :
    HasSum (fun a : ℕ × ℕ => stripProjection G a.1 a.2 v) (G.fixed v) := by
  have h := stripBinEquiv.symm.hasSum_iff.mpr (BindingHeadBins.sum_components G v)
  apply h.sigma
  rintro ⟨m, i⟩
  rw [stripProjection, mul_apply_eq_comp, ← BindingHeadBins.sum_bins G m i v]
  exact hasSum_fintype _

private abbrev growth (m : ℕ) : ℝ := (scale m) ^ (5/3:ℝ)
private abbrev kappaPower (p : Body.Calibration b) : ℝ := p.κ ^ (-8/3:ℝ)
private abbrev lowerFactor (c : Constants) (p : Body.Calibration b) : ℝ :=
  c.mass * min 1 (kappaPower p / 16)
private abbrev upperFactor (c : Constants) (p : Body.Calibration b) : ℝ :=
  c.mass * max 1 (8 * kappaPower p)
private abbrev indexSize (z : ℕ × ℕ) : ℝ := (max z.1 z.2 : ℕ)
private abbrev lower (c : Constants) (p : Body.Calibration b) (z : ℕ × ℕ) : ℝ :=
  lowerFactor c p * indexSize z
private abbrev upper (c : Constants) (p : Body.Calibration b) (z : ℕ × ℕ) : ℝ :=
  upperFactor c p * (1 + indexSize z)^2

private theorem kappaPower_pos : 0 < kappaPower p := Real.rpow_pos_of_pos p.price.1 _
private theorem lowerFactor_pos : 0 < lowerFactor c p :=
  mul_pos mass_pos (lt_min one_pos (by have h := kappaPower_pos (p := p); positivity))
private theorem upperFactor_pos : 0 < upperFactor c p :=
  mul_pos mass_pos (one_pos.trans_le (le_max_left _ _))
private theorem indexSize_nonneg (z : ℕ × ℕ) : 0 ≤ indexSize z := Nat.cast_nonneg _
private theorem lower_nonneg (z : ℕ × ℕ) : 0 ≤ lower c p z :=
  mul_nonneg lowerFactor_pos.le (indexSize_nonneg z)

private theorem lower_le_upper (z : ℕ × ℕ) : lower c p z ≤ upper c p z := by
  have hle : lowerFactor c p ≤ upperFactor c p :=
    mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (le_max_left _ _)) mass_pos.le
  exact (mul_le_mul_of_nonneg_right hle (indexSize_nonneg z)).trans
    (mul_le_mul_of_nonneg_left (by nlinarith [indexSize_nonneg z]) upperFactor_pos.le)

private theorem upper_polynomial : ∃ K > (0 : ℝ),
    ∀ z : ℕ × ℕ, 1 + upper c p z ≤ K * (1 + lower c p z) ^ (2 : ℝ) := by
  let d := min 1 (lowerFactor c p)
  have hd : 0 < d := lt_min one_pos lowerFactor_pos
  refine ⟨(1 + upperFactor c p) / d^2, div_pos (by positivity [upperFactor_pos (c := c) (p := p)]) (sq_pos_of_pos hd), ?_⟩
  intro z
  have h0 := indexSize_nonneg z
  have h1 : d * (1 + indexSize z) ≤ 1 + lower c p z := by
    rw [mul_add, mul_one]
    exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_right (min_le_right _ _) h0)
  have h2 := pow_le_pow_left₀ (mul_nonneg hd.le (by positivity)) h1 2
  rw [mul_pow] at h2
  have hD : (1 + upperFactor c p) * (1 + indexSize z)^2 ≤
      (1 + upperFactor c p) / d^2 * (1 + lower c p z)^2 := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
    rw [mul_assoc, mul_comm ((1 + indexSize z)^2)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity [upperFactor_pos (c := c) (p := p)])
  rw [Real.rpow_two]
  exact (by unfold upper; nlinarith only [h0, sq_nonneg (indexSize z)] :
    1 + upper c p z ≤ (1 + upperFactor c p) * (1 + indexSize z)^2).trans hD

private theorem strip_zero_or_overlap (G : FixedCompression.Inputs p x j) (m i : ℕ) :
    stripProjection G m i = 0 ∨
      (GlobalTableSpectrum.floor j ≤ m ∧ (stripWindow i ∩ RowTableBlocks.window m).Nonempty) := by
  by_cases hm : GlobalTableSpectrum.floor j ≤ m
  · by_cases hn : (stripWindow i ∩ RowTableBlocks.window m).Nonempty
    · exact Or.inr ⟨hm, hn⟩
    · left
      let S := FixedCompression.spectrum G
      have he : S.P ∅ = 0 := ContinuousLinearMap.ext fun v =>
        (lawZero S MeasurableSet.empty v).mp measure_empty
      let W := RowTableBlocks.window m
      have hW : S.P W * G.fixedRow m = G.fixedRow m := FixedCompression.blockSpectrum G m
      change S.P (stripWindow i) * G.fixedRow m = 0
      calc
        _ = S.P (stripWindow i) * (S.P W * G.fixedRow m) := by rw [hW]
        _ = S.P (stripWindow i ∩ W) * G.fixedRow m := by
          rw [S.inter (stripWindow i) W measurableSet_Ico (RowTableBlocks.measurableSet_window m), mul_assoc]
        _ = _ := by rw [Set.not_nonempty_iff_eq_empty.mp hn, he, zero_mul]
  · left
    rw [stripProjection, show G.fixedRow m = 0 from
      FixedRowProjections.fixedBeforeStart p x _ G.moving m (lt_of_not_ge hm), mul_zero]

private theorem overlap_bounds {m i : ℕ} (hm : 1024 ≤ m)
    (hi : (stripWindow i ∩ RowTableBlocks.window m).Nonempty) :
    m ≤ i ∧ (i : ℝ) ≤ 4 * scale m ∧ scale m ≤ 2 * (1 + (i : ℝ)) := by
  obtain ⟨d, hd, hw⟩ := hi
  have hhalf := (block_lower_ge hm).trans hw.1
  refine ⟨?_, hd.1.trans hw.2, by linarith only [hhalf, hd.2]⟩
  by_contra hn
  have hi' : (i : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge hn)
  exact (not_lt_of_ge (hi'.trans ((le_half_scale hm).trans hhalf))) hd.2

private theorem calibrated_band_subset {m i : ℕ} (hm : 1024 ≤ m)
    (hi : (stripWindow i ∩ RowTableBlocks.window m).Nonempty) :
    ∀ d ∈ GlobalRowSpans.energyWindow (kappaPower p) m,
      c.mass * d ∈ Icc (lower c p (m, i)) (upper c p (m, i)) := by
  obtain ⟨hmi, hlow, hhigh⟩ := overlap_bounds hm hi
  have ha : 1 ≤ scale m := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
  have hg1 : scale m ≤ growth m := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ha (by norm_num : (1 : ℝ) ≤ 5/3)
  have hg2 : growth m ≤ scale m ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  have hp : 0 < kappaPower p := kappaPower_pos
  have hquad := pow_le_pow_left₀ (zero_le_one.trans ha) hhigh 2
  intro d hd
  change kappaPower p * growth m / 4 ≤ d ∧ d ≤ 2 * kappaPower p * growth m at hd
  change (c.mass * min 1 (kappaPower p / 16)) * (max m i : ℕ) ≤ c.mass * d ∧
    c.mass * d ≤ (c.mass * max 1 (8 * kappaPower p)) * (1 + (max m i : ℕ))^2
  rw [max_eq_right hmi, mul_assoc, mul_assoc]
  constructor <;> apply mul_le_mul_of_nonneg_left _ mass_pos.le
  · calc
      _ ≤ (kappaPower p / 16) * (i : ℝ) := mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg i)
      _ ≤ (kappaPower p / 16) * (4 * scale m) := mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = kappaPower p * scale m / 4 := by ring
      _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg1 hp.le) (by norm_num)).trans hd.1
  · calc
      _ ≤ 2 * kappaPower p * growth m := hd.2
      _ ≤ 2 * kappaPower p * (2 * (1 + (i : ℝ)))^2 := mul_le_mul_of_nonneg_left (hg2.trans hquad) (by positivity)
      _ = (8 * kappaPower p) * (1 + (i : ℝ))^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

private theorem destination_band_subset {m i : ℕ} (hmi : m ≤ i) {d : ℝ}
    (hd : d ∈ stripWindow i) : c.mass * d ∈ Icc (lower c p (m, i)) (upper c p (m, i)) := by
  change c.mass * min 1 (kappaPower p / 16) * (max m i : ℕ) ≤ c.mass * d ∧
    c.mass * d ≤ c.mass * max 1 (8 * kappaPower p) * (1 + (max m i : ℕ))^2
  rw [max_eq_right hmi, mul_assoc, mul_assoc]
  constructor <;> apply mul_le_mul_of_nonneg_left _ mass_pos.le
  · exact ((mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg i)).trans_eq (one_mul _)).trans hd.1
  · have h1 : 1 ≤ 1 + (i : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg i)
    have h2 : (i : ℝ) + 1 ≤ (1 + (i : ℝ))^2 :=
      (add_comm _ _).le.trans (le_self_pow₀ h1 (by decide : (2 : ℕ) ≠ 0))
    exact (hd.2.le.trans h2).trans
      ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))

private theorem fixedRow_band (G : FixedCompression.Inputs p x j) {m : ℕ}
    (hm : GlobalTableSpectrum.floor j ≤ m) {S : Set ℝ} (hS : MeasurableSet S)
    (hc : ∀ d ∈ GlobalRowSpans.energyWindow (kappaPower p) m, c.mass * d ∈ S)
    (v : x.H.E) : x.F.energy.P S (G.fixedRow m v) = G.fixedRow m v := by
  have hrow (copy : Bool) (w : x.H.E) :
      x.F.energy.P S (RowProjections.row x p (GlobalTableSpectrum.floor j) m copy w) =
        RowProjections.row x p (GlobalTableSpectrum.floor j) m copy w := by
    refine rowSpan_fixes_energy (p := p) (m := m) (copy := copy) hS ?_ ?_
    · intro n hard g k σ h
      exact hc _ (G.enclosure m ((le_max_right 1024 j).trans hm) copy hard n univ g k σ h)
    · rw [← RowProjections.rowRange x p _ m hm copy]
      exact ⟨w, rfl⟩
  simp only [FixedRowProjections.fixed, add_apply, sub_apply, mul_apply_eq_comp, map_add, map_sub, hrow]

private theorem strip_band (G : FixedCompression.Inputs p x j) {V : Op x.H}
    (support : ExactBinSupport G V) (m i : ℕ) :
    let S := Icc (lower c p (m, i)) (upper c p (m, i))
    x.F.energy.P S * stripProjection G m i = stripProjection G m i ∧
      x.F.energy.P S * (V * stripProjection G m i) = V * stripProjection G m i := by
  let S := Icc (lower c p (m, i)) (upper c p (m, i))
  let E := stripProjection G m i
  change x.F.energy.P S * E = E ∧ x.F.energy.P S * (V * E) = V * E
  rcases strip_zero_or_overlap G m i with hzero | ⟨hm, hi⟩
  · have hE : E = 0 := hzero
    simp only [hE, mul_zero, and_self]
  · have hm' := (le_max_left 1024 j).trans hm
    have hmi := (overlap_bounds hm' hi).1
    have hS : MeasurableSet S := measurableSet_Icc
    constructor
    · have hI : MeasurableSet (stripWindow i) := measurableSet_Ico
      have hcomm := (FixedCompression.blockSpectral G m hI).eq
      apply ContinuousLinearMap.ext
      intro v
      change x.F.energy.P S ((stripProjection G m i) v) = _
      simp only [E, stripProjection, ← hcomm, mul_apply_eq_comp]
      exact fixedRow_band G hm hS (calibrated_band_subset hm' hi) _
    · apply ContinuousLinearMap.ext
      intro v
      change x.F.energy.P S (V (E v)) = V (E v)
      have hE : E v = ∑ k : Fin (BindingMesh.count i), BindingHeadBins.projection G (m, ⟨i, k⟩) v :=
        (BindingHeadBins.sum_bins G m i v).symm
      rw [hE, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      let a : BindingHeadBins.Index := (m, ⟨i, k⟩)
      let J := (fun e : ℝ => e / c.mass) ⁻¹' BindingHeadBins.window a.2
      let w : BindingHeadBins.component G a := ⟨BindingHeadBins.projection G a v, ⟨v, rfl⟩⟩
      have hw : x.F.energy.P J (V w.val) = V w.val := support a w
      have hJ : MeasurableSet J := (measurable_id.div_const c.mass) measurableSet_Ico
      have hJS : J ⊆ S := by
        intro e he
        have hd : e / c.mass ∈ stripWindow i := BindingHeadGeometry.bin_subset i k he
        have heq : c.mass * (e / c.mass) = e := by field_simp [mass_pos (c := c) |>.ne']
        rw [← heq]
        exact destination_band_subset (p := p) hmi hd
      have hprod : x.F.energy.P S * x.F.energy.P J = x.F.energy.P J := by
        rw [← x.F.energy.inter S J hS hJ, inter_eq_right.mpr hJS]
      change x.F.energy.P S (V w.val) = V w.val
      calc
        _ = x.F.energy.P S (x.F.energy.P J (V w.val)) := by rw [hw]
        _ = _ := (DFunLike.congr_fun hprod (V w.val)).trans hw

/-- Graph bounds in both directions of a head with a countable
projection resolution. The common band may be wider than either
individual input or output band. -/
theorem paired_head_graph (V P : Op x.H) (hP : IsStarProjection P)
    (fixed : V * P = V) {ι : Type} (E : ι → Op x.H)
    (hE : ∀ i, IsStarProjection (E i)) (hSum : ∀ v, HasSum (fun i => E i v) (P v))
    (l u : ι → ℝ) (hl : ∀ i, 0 ≤ l i) (hlu : ∀ i, l i ≤ u i)
    (source : ∀ i, x.F.energy.P (Icc (l i) (u i)) * E i = E i)
    (target : ∀ i, x.F.energy.P (Icc (l i) (u i)) * (V * E i) = V * E i)
    {K : ℝ} (hK : 0 < K) (upper : ∀ i, 1 + u i ≤ K * (1 + l i) ^ (2 : ℝ))
    (inverse : Summable fun i => (1 + l i) ^ (-4 : ℝ)) :
    OperatorGraphControl x.F.energy V ∧ OperatorGraphControl x.F.energy V.adjoint := by
  let F i := V * E i
  let B i := x.F.energy.P (Icc (l i) (u i))
  have hB i : star (B i) = B i := (x.F.energy.symm _ measurableSet_Icc).star_eq
  have backward i : F i * B i = F i := by
    have h : E i * B i = E i := by
      simpa only [star_mul, hB i, (hE i).isSelfAdjoint.star_eq] using
        congrArg star (show B i * E i = E i from source i)
    exact (mul_assoc V (E i) (B i)).trans (congrArg (V * ·) h)
  have forward i : B i * F i = F i := target i
  have hNorm i v : ‖F i v‖ ≤ ‖V‖ * ‖v‖ :=
    (V.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (projection_apply_norm_le (hE i) v) (norm_nonneg _))
  have total v : HasSum (fun i => F i v) (V v) := by
    have h := (hSum v).mapL V
    change HasSum (fun i => F i v) ((V * P) v) at h
    rwa [fixed] at h
  have hAdj i : (F i).adjoint = E i * V.adjoint := by
    simp only [F, ← star_eq_adjoint, star_mul, (hE i).isSelfAdjoint.star_eq]
  have totalAdj v : HasSum (fun i => (F i).adjoint v) (V.adjoint v) := by
    have he : P * V.adjoint = V.adjoint := by
      simpa only [← star_eq_adjoint, star_mul, hP.isSelfAdjoint.star_eq] using congrArg star fixed
    have h := hSum (V.adjoint v)
    have hv : P (V.adjoint v) = V.adjoint v := DFunLike.congr_fun he v
    rw [hv] at h
    exact h.congr_fun (fun i => DFunLike.congr_fun (hAdj i) v)
  have hNormAdj i v : ‖(F i).adjoint v‖ ≤ ‖V‖ * ‖v‖ := by
    rw [hAdj, mul_apply_eq_comp]
    exact (projection_apply_norm_le (hE i) _).trans
      (by simpa only [ContinuousLinearMap.adjoint.norm_map] using V.adjoint.le_opNorm v)
  refine ⟨block_graph x.F.energy V F l u hl hlu forward backward total
    (norm_nonneg _) hK hNorm upper inverse, ?_⟩
  refine block_graph x.F.energy V.adjoint (fun i => (F i).adjoint) l u hl hlu
    ?_ ?_ totalAdj (norm_nonneg _) hK hNormAdj upper inverse
  · intro i
    simpa only [← star_eq_adjoint, star_mul, hB i] using congrArg star (backward i)
  · intro i
    simpa only [← star_eq_adjoint, star_mul, hB i] using congrArg star (forward i)

/-- The head bounds use two-sided strip support and a summable inverse power
over `(row, strip)`. The refined grid contributes no factor to the norm. -/
theorem head_graph (G : FixedCompression.Inputs p x j) (V : Op x.H)
    (fixed : V * G.fixed = V) (support : ExactBinSupport G V) :
    OperatorGraphControl x.F.energy V ∧ OperatorGraphControl x.F.energy V.adjoint := by
  obtain ⟨K, hK, hUp⟩ := upper_polynomial (c := c) (p := p)
  exact paired_head_graph V G.fixed (fixedProjection G) fixed
    (fun z : ℕ × ℕ => stripProjection G z.1 z.2)
    (fun z => strip_project z.1 z.2) (strip_sum G) (lower c p) (upper c p)
    lower_nonneg lower_le_upper (fun z => (strip_band G support z.1 z.2).1)
    (fun z => (strip_band G support z.1 z.2).2) hK hUp
    (summable_inverseFourth_max lowerFactor_pos)

/-- Assemble the head bounds directly from the individual refined-bin isometries
using the energy coordinate in the framed insertion theorem. -/
theorem head_graph_of_bin_embeddings (G : FixedCompression.Inputs p x j)
    {E : ∀ a : BindingHeadBins.Index, BindingHeadBins.component G a →ₗᵢ[ℂ] x.H.E}
    (orthogonal : OrthogonalFamily ℂ (fun a => BindingHeadBins.component G a) E)
    (support : ∀ a v, x.F.energy.P ((fun e : ℝ => (c.length / c.hbar) * e) ⁻¹'
      BindingHeadBins.window a.2) (E a v) = E a v) :
    let V := BindingHeadBins.assemble G orthogonal
    OperatorGraphControl x.F.energy V ∧ OperatorGraphControl x.F.energy V.adjoint := by
  let V := BindingHeadBins.assemble G orthogonal
  have hFixed : V * G.fixed = V :=
    (BindingCompletion.head_laws G.fixed V (fixedProjection G) (BindingHeadBins.norm_assemble G orthogonal)).1
  refine head_graph G V hFixed ?_
  intro a v
  rw [show V v.val = E a v from BindingHeadBins.assemble_component G orthogonal a v,
    ← show (fun e : ℝ => (c.length / c.hbar) * e) = (fun e : ℝ => e / c.mass) from
      funext (insertion_energy_eq c)]
  exact support a v

private theorem shift_operator_graph {S : Iso x.H x.H}
    (h : PhysicalBindingShiftGraph.TwoSidedOrdinaryGraph S) :
    OperatorGraphControl x.F.energy S.toContinuousLinearMap ∧
      OperatorGraphControl x.F.energy S.toContinuousLinearMap.adjoint := by
  constructor <;> intro r hr
  · obtain ⟨q, hq, C, hC, h⟩ := h r hr
    exact ⟨q, C, hq, hC, fun v => (h v).1⟩
  · obtain ⟨q, hq, C, hC, h⟩ := h r hr
    exact ⟨q, C, hq, hC, fun v => (h v).2⟩

/-- Graph control of both directions of a completed two-chain unitary. -/
theorem completion_graph (D : BindingCompletion.Data x.H)
    (hV : OperatorGraphControl x.F.energy D.head)
    (hVa : OperatorGraphControl x.F.energy D.head.adjoint)
    (h₁ : PhysicalBindingShiftGraph.TwoSidedOrdinaryGraph D.first)
    (h₂ : PhysicalBindingShiftGraph.TwoSidedOrdinaryGraph D.second) :
    GraphControl x.F.energy (BindingCompletion.unitary D) ∧
      GraphControl x.F.energy (BindingCompletion.unitary D).symm := by
  obtain ⟨h₁f, h₁r⟩ := shift_operator_graph h₁
  obtain ⟨h₂f, h₂r⟩ := shift_operator_graph h₂
  let I₁ := D.first.toContinuousLinearMap
  let I₂ := D.second.toContinuousLinearMap
  let U := BindingCompletion.unitary D
  have hForward := OperatorGraphControl.add (ordinaryEnergy_nonnegative x) hV (h₂f.mul h₁r)
  have hReverse := OperatorGraphControl.add (ordinaryEnergy_nonnegative x) hVa (h₁f.mul h₂r)
  change OperatorGraphControl x.F.energy (D.head + I₂ * I₁.adjoint) at hForward
  change OperatorGraphControl x.F.energy (D.head.adjoint + I₁ * I₂.adjoint) at hReverse
  have hU : unitaryOp U = D.head + I₂ * I₁.adjoint :=
    BindingCompletion.unitaryOp_eq D
  have hInv : unitaryOp U.symm = D.head.adjoint + I₁ * I₂.adjoint := by
    rw [show unitaryOp U.symm = (unitaryOp U).adjoint from U.adjoint_eq_symm.symm, hU]
    simp only [← star_eq_adjoint, star_add, star_mul, star_star]
  rw [← hU] at hForward
  rw [← hInv] at hReverse
  exact ⟨hForward, hReverse⟩

/-- The completed binding and its inverse supply the literal `FactorBounds`
graph-control pair on ordinary Fock energy. -/
theorem binding_graph {G : FixedCompression.Inputs p x j} (A : Inputs G)
    (hf : f.binding = BindingChainAssembly.unitary A)
    (hUnmoved : ∀ v, f.occupied (G.fixed v) = G.fixed v ∧ f.finalMap (G.fixed v) = f.stopped (G.fixed v))
    (rapid : RapidFixedPriceGraph x G.fixed (FixedCompression.spectrum G))
    (support : ExactBinSupport G A.head) :
    GraphControl x.F.energy f.binding ∧ GraphControl x.F.energy f.binding.symm := by
  have hFixed := (BindingCompletion.head_laws G.fixed A.head (fixedProjection G) A.headNorm).1
  obtain ⟨hV, hVa⟩ := head_graph G A.head hFixed support
  obtain ⟨h₁, h₂⟩ := PhysicalBindingShiftGraph.frozen_assignment_graph G
    (completion A hf hUnmoved rapid) (BindingChainAssembly.assemble A hf hUnmoved rapid)
  rw [hf]
  exact completion_graph (completionData A) hV hVa h₁ h₂

end QG.Scalar.Binding.BindingCompletionGraph
