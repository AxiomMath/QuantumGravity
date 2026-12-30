import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptCaughtBudgets
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHeadGraph
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets
import QG.Scalar.Integration.Placement.RelativeOrders
import QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection

/-! Individual inverse graph obstructions and local receipt graph estimates. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open QG.ScalarModel QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Recognition QG.Spectral
open QG.ScalarModel.BH hiding HighClock
open QG.Canonical.BH (HighClock)
open QG.Boson QG.Approximation QG.Oscillator QG.Witness QG.Scalar.Integration
open QG.Scalar.Fields QG.Scalar.Scattering

namespace QG.Scalar.Binding.ReceiptNonradialCarrier

open ReceiptPrecursorCommonRate (PowerTwoBound)
open private power_on_band cut_norm_le from QG.Scalar.BlackHoles.Binding.Vacancies.BindingShiftGraphBounds

/-- A nonzero input supported in a finite band tests any uniform graph bound
against the lower endpoint of the output band. All powers are shifted. -/
theorem inverse_band_test {K : Hilbert} (E : Spectrum K) (U : Unitary K K)
    {q C l u L V : ℝ} (hq : 0 ≤ q) (hl : 0 ≤ l) (hlu : l ≤ u) (hL : 0 ≤ L)
    {v : K.E} (hv : v ≠ 0)
    (hin : E.P (Icc l u) v = v) (hout : E.P (Icc L V) (U v) = U v)
    (h : ∀ {v z : K.E}, Graph (E.power q) v z → E.graphBound 2 (U v) (C * ‖z‖)) :
    (1 + L) ^ (2 : ℝ) ≤ max C 0 * (1 + u)^q := by
  obtain ⟨z, hz, hzb⟩ := power_on_band E hq hl hlu hin
  obtain ⟨w, hw, hwb⟩ := h hz
  have he := cut_norm_le E (by norm_num : (0 : ℝ) ≤ 2) hL (l := L) (u := V) hw
  rw [hout, U.norm_map, Real.rpow_neg (by linarith : 0 ≤ 1 + L), inv_mul_eq_div] at he
  have hpositive : 0 < (1 + L) ^ (2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv)
  calc
    (1 + L) ^ (2 : ℝ) * ‖v‖ ≤ ‖w‖ := by
      simpa only [mul_comm] using (le_div_iff₀ hpositive).mp he
    _ ≤ C * ‖z‖ := hwb
    _ ≤ max C 0 * ‖z‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ ≤ max C 0 * ((1 + u)^q * ‖v‖) := mul_le_mul_of_nonneg_left hzb (le_max_right _ _)
    _ = _ := by rw [mul_assoc]

/-- Expanding inverse bands force input order at least 10/3 for a
uniform second-order bound. The witness premise requires occupied bands
at arbitrarily large scales, and all bounds use the same spectrum. -/
theorem inverse_order_of_expanding_bands {K : Hilbert} (E : Spectrum K)
    (U : Unitary K K) {a b C q : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (witness : ∀ T : ℝ, ∃ t l u L V : ℝ, T < t ∧ 1 ≤ t ∧
      0 ≤ l ∧ l ≤ u ∧ u ≤ b * t ∧ a * t ^ (5/3 : ℝ) ≤ L ∧
      ∃ v : K.E, v ≠ 0 ∧ E.P (Icc l u) v = v ∧ E.P (Icc L V) (U v) = U v)
    (h : ∀ {v z : K.E}, Graph (E.power q) v z → E.graphBound 2 (U v) (C * ‖z‖)) :
    (10/3 : ℝ) ≤ q := by
  by_contra! hq'
  let δ : ℝ := 10/3 - q
  let M := max C 0 * (1 + b)^q
  have hδ : 0 < δ := sub_pos.mpr hq'
  have ha2 : 0 < a ^ (2 : ℝ) := Real.rpow_pos_of_pos ha _
  have hM : 0 ≤ M := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)
  obtain ⟨t, l, u, L, V, ht, ht₁, hl, hlu, hu, hL, v, hv, hin, hout⟩ :=
    witness ((M / a ^ (2 : ℝ)) ^ (1 / δ))
  have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
  have hL₀ : 0 ≤ L := (mul_nonneg ha.le (Real.rpow_nonneg ht₀.le _)).trans hL
  have hband := inverse_band_test E U hq hl hlu hL₀ hv hin hout h
  have hupper : 1 + u ≤ (1 + b) * t := by linarith only [hu, ht₁, add_mul 1 b t, one_mul t]
  have hupper' : max C 0 * (1 + u)^q ≤ M * t^q := by
    calc
      _ ≤ max C 0 * ((1 + b) * t)^q := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith only [hl.trans hlu]) hupper hq) (le_max_right _ _)
      _ = _ := by rw [Real.mul_rpow (by linarith) ht₀.le, ← mul_assoc]
  have hlower : a ^ (2 : ℝ) * t ^ δ * t ^ q ≤ (1 + L) ^ (2 : ℝ) := by
    calc
      _ = (a * t ^ (5/3 : ℝ)) ^ (2 : ℝ) := by
        rw [Real.mul_rpow ha.le (Real.rpow_nonneg ht₀.le _), ← Real.rpow_mul ht₀.le,
          mul_assoc, ← Real.rpow_add ht₀]
        congr 2
        dsimp only [δ]
        ring
      _ ≤ _ := Real.rpow_le_rpow (mul_nonneg ha.le (Real.rpow_nonneg ht₀.le _))
        (by linarith only [hL]) (by norm_num)
  have hsmall : a ^ (2 : ℝ) * t ^ δ ≤ M := le_of_mul_le_mul_right
    (hlower.trans (hband.trans hupper')) (Real.rpow_pos_of_pos ht₀ _)
  have hlarge := Real.rpow_lt_rpow (Real.rpow_nonneg (div_nonneg hM ha2.le) _) ht hδ
  rw [← Real.rpow_mul (div_nonneg hM ha2.le), one_div, inv_mul_cancel₀ hδ.ne',
    Real.rpow_one] at hlarge
  exact (not_lt_of_ge hsmall) (by simpa only [mul_comm] using (div_lt_iff₀ ha2).mp hlarge)

open MovingShiftGraph (HeadBand kineticBand oldWeight)
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private r_one_le index_le_r energy_fixes_superset from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

variable {c : Constants} {x : Realized c}

/-- The installed occupied inverse has the sharp necessary input order
on any cofinal family of nonzero late heads. -/
theorem occupied_inverse_order {f : Factors x} {Q : ℕ → Op x.H}
    (old : HeadBand x (fun j v => f.occupied.symm (Q j v)) oldWeight)
    (late : HeadBand x (fun j v => Q j v) r)
    (cofinal : ∀ n, ∃ j ≥ n, Q j ≠ 0)
    {q C : ℝ} (hq : 0 ≤ q)
    (h : ∀ {v z : x.H.E}, Graph (x.F.energy.power q) v z →
      x.F.energy.graphBound 2 (f.occupied.symm v) (C * ‖z‖)) :
    (10/3 : ℝ) ≤ q := by
  apply inverse_order_of_expanding_bands x.F.energy f.occupied.symm
    (a := c.mass * old.lower) (b := c.mass * late.upper)
    (mul_pos mass_pos old.lower_pos)
    (mul_nonneg mass_pos.le (late.lower_pos.le.trans late.lower_le_upper)) hq _ h
  intro T
  obtain ⟨n, hn⟩ := exists_nat_gt T
  obtain ⟨j, hj, hjQ⟩ := cofinal n
  have hv : ∃ v, Q j v ≠ 0 := by
    by_contra! he
    exact hjQ (ContinuousLinearMap.ext (fun v => he v))
  obtain ⟨v, hv⟩ := hv
  have hr := r_one_le j
  refine ⟨r j, (c.mass * late.lower) * r j, (c.mass * late.upper) * r j,
    (c.mass * old.lower) * oldWeight j, (c.mass * old.upper) * oldWeight j,
    hn.trans_le ((by exact_mod_cast hj : (n : ℝ) ≤ j).trans (index_le_r j)), hr,
    mul_nonneg (mul_nonneg mass_pos.le late.lower_pos.le) (zero_le_one.trans hr), ?_,
    le_rfl, le_rfl, Q j v, hv, late.fixes j v, old.fixes j v⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left late.lower_le_upper mass_pos.le)
    (zero_le_one.trans hr)

/-- The actual occupied factor cannot have a uniform order-two inverse
bound when the installed late heads are cofinally nonzero. -/
theorem occupied_inverse_not_powerTwo {b : Radius} {p : Calibration b} {f : Factors x}
    {M : Assignment f p} {Q : ℕ → Op x.H} {D : MovingCompletion.Data x.H}
    (installed : MovingInstallation.Inputs (M := M) (Q := Q) D)
    (old : HeadBand x (fun j v => f.occupied.symm (Q j v)) oldWeight)
    (late : HeadBand x (fun j v => Q j v) r)
    (cofinal : ∀ n, ∃ j ≥ n, D.late.level 0 j ≠ 0) (C : ℝ) :
    ¬ PowerTwoBound x.F.energy f.occupied.symm C := by
  intro h
  rw [installed.lateHead] at cofinal
  have hq := occupied_inverse_order old late cofinal (by norm_num : (0 : ℝ) ≤ 2) h
  norm_num at hq


section HighClock

open scoped ComplexConjugate InnerProductSpace ENNReal
open private lateIso lateLeg lineLate lineLate_measurable from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection

/-- The full canonical late block is nonzero above the clock floor.
Completeness of the line realizes a nonzero square-integrable wave
strictly past its late threshold. -/
theorem late_projection_ne_zero {f : Factors x} {J : ℝ} (D : HighClock x f J)
    (j : ℕ) (hj : D.s.floor ≤ j) : QG.Scalar.Microscopic.lateProjection D j ≠ 0 := by
  let t := max 0 (3 * Δ D.s j)
  let A := Icc (t + 1) (t + 2)
  let g := A.indicator (fun _ : ℝ => (1 : ℂ))
  have hA : MeasurableSet A := measurableSet_Icc
  have μA : volume A = 1 := by
    change volume (Icc (t + 1) (t + 2)) = 1
    rw [Real.volume_Icc, show t + 2 - (t + 1) = 1 by ring, ENNReal.ofReal_one]
  have hsub : A ⊆ lineLate D j := by
    intro z hz
    change 3 * Δ D.s j < |z|
    have ht : 3 * Δ D.s j ≤ t := le_max_right _ _
    have hz' : t + 1 ≤ z := hz.1
    linarith only [ht, hz', le_abs_self z]
  have hg : MemLp g 2 volume := memLp_indicator_const _ hA.nullMeasurableSet _
    (.inr (by rw [μA]; exact ENNReal.one_ne_top))
  obtain ⟨a, ha⟩ := D.line.complete g hg
  let P := D.line.X.P (lineLate D j)
  have hPa : D.line.Y (P a) =ᵐ[volume] g := by
    filter_upwards [D.line.position _ (lineLate_measurable D j) a, ha] with z hpos hz
    by_cases hmem : z ∈ A
    · simpa only [indicator_of_mem (hsub hmem), hz] using hpos
    · by_cases hlate : z ∈ lineLate D j
      · simpa only [indicator_of_mem hlate, hz] using hpos
      · simpa only [indicator_of_notMem hlate, show g z = 0 from indicator_of_notMem hmem _]
          using hpos
  have hPa_ne : P a ≠ 0 := by
    have hnorm : ⟪P a, P a⟫_ℂ = 1 := calc
      _ = ∫ z, conj (D.line.Y (P a) z) * D.line.Y (P a) z := (D.line.inner _ _).2
      _ = ∫ z, g z := by
        apply integral_congr_ae
        filter_upwards [hPa] with z hz
        rw [hz]
        by_cases hmem : z ∈ A <;> simp [g, hmem]
      _ = 1 := by
        rw [integral_indicator_const (1 : ℂ) hA]
        simp [Measure.real, μA]
    intro he
    simp only [he, inner_zero_left, zero_ne_one] at hnorm
  let a₀ := (D.join j).pair x.o a
  let V := lateIso D j
  have hproj : QG.Scalar.Microscopic.lateProjection D j (V a₀) = V ((D.join j).pair x.o (P a)) := by
    rw [QG.Scalar.Microscopic.lateProjection, ite_eq_left hj]
    change V (lateLeg D j (V.toContinuousLinearMap.adjoint (V a₀))) = _
    rw [adjointIso]
    change V ((D.join j).right.pull P ((D.join j).pair x.o a)) = _
    rw [(D.join j).second]
  intro hzero
  have hpair : (D.join j).pair x.o (P a) = 0 := V.injective
    ((hproj.symm.trans (by rw [hzero]; rfl)).trans V.map_zero.symm)
  have he := pairNorm (D.join j) x.o (P a)
  rw [hpair, norm_zero, QG.Cutoffs.vacuumNorm x.D, one_mul] at he
  exact hPa_ne (norm_eq_zero.mp he.symm)

/-- The clock equality used by the registered placement supplies all of
the nonzero witnesses required for the occupied inverse obstruction. -/
theorem occupied_clock_inverse_not_powerTwo {f : Factors x} {J : ℝ} {Q : ℕ → Op x.H}
    (D : HighClock x f J) (installed : Q = QG.Scalar.Microscopic.lateProjection D)
    (old : HeadBand x (fun j v => f.occupied.symm (Q j v)) oldWeight)
    (late : HeadBand x (fun j v => Q j v) r) (C : ℝ) :
    ¬ PowerTwoBound x.F.energy f.occupied.symm C := by
  intro h
  have cofinal : ∀ n, ∃ j ≥ n, Q j ≠ 0 := by
    intro n
    refine ⟨max n D.s.floor, le_max_left _ _, ?_⟩
    rw [installed]
    exact late_projection_ne_zero D _ (le_max_right _ _)
  have hq := occupied_inverse_order old late cofinal (by norm_num : (0 : ℝ) ≤ 2) h
  norm_num at hq

end HighClock

open QG.Canonical.BindingRanges (stripWindow)
open BindingChainAssembly (stripProjection)
open BindingCompletionGraph (ExactBinSupport)
open private strip_zero_or_overlap overlap_bounds fixedRow_band
  from QG.Scalar.BlackHoles.Binding.Vacancies.BindingCompletionGraph
open private strip_project strip_below_fixed unitaryOp_mul_fixed
  from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly
open private fixedProjection from QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadBins

variable {b₀ : Radius} {p₀ : Calibration b₀} {j₀ : ℕ}

/-- The unremoved copy of each sufficiently large fixed row supplies a
nonzero compressed strip. The row and strip are those of the binding map. -/
theorem binding_strips_cofinal (G : FixedCompression.Inputs p₀ x j₀) :
    ∀ n, ∃ m ≥ n, ∃ i v, stripProjection G m i v ≠ 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (CalibratedRowPackets.eventually_rowSpan_nonzero p₀ c x)
  intro n
  let m := max n (max N (GlobalTableSpectrum.floor j₀))
  have hm : GlobalTableSpectrum.floor j₀ ≤ m :=
    (le_max_right N _).trans (le_max_right n _)
  obtain ⟨v, hv, hrow⟩ := hN m ((le_max_left N _).trans (le_max_right n _))
    false false (by simp) Set.univ isOpen_univ (Set.mem_univ _)
  rw [← RowProjections.rowRange x p₀ _ m hm false] at hrow
  obtain ⟨w, rfl⟩ := hrow
  let F := RowProjections.row x p₀ (GlobalTableSpectrum.floor j₀) m false
  let T := RowProjections.row x p₀ (GlobalTableSpectrum.floor j₀) m true
  have hTF : T * F = 0 := RowProjections.rowApart x p₀ _
    (GlobalTableSpectrum.pairwiseRows p₀ x G.enclosure) (i := (m, true)) (j := (m, false)) (by simp)
  have hT : T (F w) = 0 := DFunLike.congr_fun hTF w
  have hF : F (F w) = F w :=
    DFunLike.congr_fun (RowProjections.rowProjection x p₀ _ m false).2 w
  have hcomm : T (G.moving (F w)) = G.moving (T (F w)) :=
    DFunLike.congr_fun (G.scaleCommutes m).eq (F w)
  have hfix : G.fixedRow m (F w) = F w := by
    change F (F w) + (T (F w) - T (G.moving (F w))) = F w
    simp only [hF, hcomm, hT, map_zero, sub_zero, add_zero]
  refine ⟨m, le_max_left _ _, ?_⟩
  by_contra! hn
  have hs : HasSum (fun i => stripProjection G m i (F w)) (G.fixedRow m (F w)) :=
    BindingHeadBins.sum_strips G m (F w)
  have he : (fun i => stripProjection G m i (F w)) = fun _ => 0 := funext fun i => hn i _
  rw [he, hfix] at hs
  exact hv (hs.unique (hasSum_zero : HasSum (fun _ : ℕ => (0 : x.H.E)) 0))

private theorem binding_strip_head_support {G : FixedCompression.Inputs p₀ x j₀}
    {V : Op x.H} (support : ExactBinSupport G V) (m i : ℕ) (v : x.H.E) :
    x.F.energy.P (Icc 0 (c.mass * ((i : ℝ) + 1))) (V (stripProjection G m i v)) =
      V (stripProjection G m i v) := by
  rw [show stripProjection G m i v =
    ∑ k : Fin (BindingMesh.count i), BindingHeadBins.projection G (m, ⟨i, k⟩) v from
      (BindingHeadBins.sum_bins G m i v).symm, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  let a : BindingHeadBins.Index := (m, ⟨i, k⟩)
  let J := (fun e : ℝ => e / c.mass) ⁻¹' BindingHeadBins.window a.2
  let w : BindingHeadBins.component G a := ⟨BindingHeadBins.projection G a v, ⟨v, rfl⟩⟩
  have hJ : MeasurableSet J := (measurable_id.div_const c.mass) measurableSet_Ico
  have hsub : J ⊆ Icc 0 (c.mass * ((i : ℝ) + 1)) := by
    intro e he
    have hd : e / c.mass ∈ stripWindow i := BindingHeadGeometry.bin_subset i k he
    have h₀ : 0 ≤ e / c.mass := (Nat.cast_nonneg i).trans hd.1
    have h₁ : e / c.mass ≤ (i : ℝ) + 1 := hd.2.le
    exact ⟨(by simpa only [zero_mul] using (le_div_iff₀ (mass_pos (c := c))).mp h₀),
      (div_le_iff₀ mass_pos).mp h₁ |>.trans_eq (mul_comm _ _)⟩
  exact energy_fixes_superset x hJ measurableSet_Icc hsub (support a w)

/-- The actual installed binding inverse must pay the order increase on
the fixed rows. Cofinal strips follow from the nonzero unremoved rows. -/
theorem binding_inverse_order {f : Factors x} {G : FixedCompression.Inputs p₀ x j₀}
    (A : BindingChainAssembly.Inputs G) (installed : f.binding = BindingChainAssembly.unitary A)
    (support : ExactBinSupport G A.head) {q C : ℝ} (hq : 0 ≤ q)
    (h : ∀ {v z : x.H.E}, Graph (x.F.energy.power q) v z →
      x.F.energy.graphBound 2 (f.binding.symm v) (C * ‖z‖)) :
    (10/3 : ℝ) ≤ q := by
  let k := p₀.κ ^ (-8/3 : ℝ)
  let a := c.mass * k / 4
  have hm₀ : 0 < c.mass := mass_pos
  have hk : 0 < k := Real.rpow_pos_of_pos p₀.price.1 _
  have ha : 0 < a := by dsimp only [a]; positivity
  apply inverse_order_of_expanding_bands x.F.energy f.binding.symm
    (a := a) (b := 5 * c.mass) ha (by positivity) hq _ h
  intro T
  obtain ⟨n, hn⟩ := exists_nat_gt T
  obtain ⟨m, hm, i, w, hw⟩ := binding_strips_cofinal G n
  let E := stripProjection G m i
  obtain hzero | ⟨hfloor, hinter⟩ := strip_zero_or_overlap G m i
  · exact (hw (by rw [hzero]; rfl)).elim
  have h1024 : 1024 ≤ m := (le_max_left 1024 j₀).trans hfloor
  have hscale : 1 ≤ QG.Canonical.BindingRanges.scale m := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
  have hmscale : (m : ℝ) ≤ QG.Canonical.BindingRanges.scale m :=
    le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ m)) (by decide : (4 : ℕ) ≠ 0)
  have hi := (overlap_bounds h1024 hinter).2.1
  let U := c.mass * ((i : ℝ) + 1)
  let L := a * (QG.Canonical.BindingRanges.scale m) ^ (5/3 : ℝ)
  let V := c.mass * (2 * k * (QG.Canonical.BindingRanges.scale m) ^ (5/3 : ℝ))
  let v := f.binding (E w)
  have hv : v ≠ 0 := fun he => hw (f.binding.injective (he.trans f.binding.map_zero.symm))
  have hfixed : G.fixed * E = E := by
    simpa only [star_mul, (fixedProjection G).isSelfAdjoint.star_eq,
      (strip_project (G := G) m i).isSelfAdjoint.star_eq] using
      congrArg star (strip_below_fixed (G := G) m i)
  have hvHead : v = A.head (E w) := by
    change (unitaryOp f.binding * E) w = _
    rw [← hfixed, ← mul_assoc, installed, unitaryOp_mul_fixed, hfixed]
    rfl
  have hout : x.F.energy.P (Icc L V) (E w) = E w := by
    have hcomm := (FixedCompression.blockSpectral G m (show MeasurableSet (stripWindow i) from
      measurableSet_Ico)).eq
    simp only [E, stripProjection, ← hcomm, mul_apply_eq_comp]
    apply fixedRow_band G hfloor measurableSet_Icc
    intro d hd
    change k * (QG.Canonical.BindingRanges.scale m) ^ (5/3 : ℝ) / 4 ≤ d ∧ d ≤ 2 * k * (QG.Canonical.BindingRanges.scale m) ^ (5/3 : ℝ) at hd
    refine ⟨?_, mul_le_mul_of_nonneg_left hd.2 hm₀.le⟩
    have h := mul_le_mul_of_nonneg_left hd.1 hm₀.le
    calc
      L = c.mass * (k * QG.Canonical.BindingRanges.scale m ^ (5/3 : ℝ) / 4) := by
        dsimp only [L, a]
        ring
      _ ≤ _ := h
  refine ⟨QG.Canonical.BindingRanges.scale m, 0, U, L, V, hn.trans_le ((by exact_mod_cast hm : (n : ℝ) ≤ m).trans hmscale),
    hscale, le_rfl, by dsimp only [U]; positivity, ?_, le_rfl, v, hv, ?_, ?_⟩
  · dsimp only [U]
    rw [mul_comm 5, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hi, hscale]) hm₀.le
  · rw [hvHead]
    exact binding_strip_head_support support m i w
  · simpa only [v, LinearIsometryEquiv.symm_apply_apply] using hout

/-- No uniform second-order inverse bound holds for the installed binding
under its literal bin support. -/
theorem binding_inverse_not_powerTwo {f : Factors x} {G : FixedCompression.Inputs p₀ x j₀}
    (A : BindingChainAssembly.Inputs G) (installed : f.binding = BindingChainAssembly.unitary A)
    (support : ExactBinSupport G A.head) (C : ℝ) : ¬ PowerTwoBound x.F.energy f.binding.symm C := by
  intro h
  have hq := binding_inverse_order A installed support (by norm_num : (0 : ℝ) ≤ 2) h
  norm_num at hq

section Receipt

variable {F : Barrier} {s : Span F} {R T a₁ a₂ : ℝ} {l : Catch s R T a₁ a₂}
  {H : Harmonics}

open ReceiptPrecursorChargeRate (occupationCoordinates)
open ReceiptFreeCharge (coordinates)
open private occupation_atoms from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptCaughtBudgets
open private fock_transport lp_norm_bound total_graph_fibres left_coordinates midpoint
  unshifted_le_shifted from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorChargeRate
open private ordinary_sectors_eq from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorWeylRate
open private swapBasis from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFreeCharge

/-- The Weyl comparison uses ordinary first-order outputs only on the
occupation fibres of the caught vector. A 5/3-to-one transfer suffices. -/
theorem ordinary_fibre_power_one_of_transfer (W : Swap x H l) (A : Shear c) (S : Sectors x.H)
    (b : WhiteBasis) (hx : x.θ.boundary = A.boundary S b)
    {v z : W.kit.H.E} {M : ℝ} (hM : 0 ≤ M)
    (transfer : ∀ i w, Graph (x.D.energy.power (lateInverseOrder 1))
      (occupationCoordinates W v i) w →
      x.F.energy.graphBound 1 (x.J.symm (occupationCoordinates W v i)) (M * ‖w‖))
    (hz : Graph ((ReceiptFreeCharge.ofSwap W).total.power 2) v z) :
    ∃ y : lp (fun _ : Fin l.count → ℕ => x.H.E) 2,
      (∀ i, Graph ((S.fock c.hbar).energy.power 1)
        (x.J.symm (occupationCoordinates W v i)) (y i)) ∧ ‖y‖ ≤ M * ‖z‖ := by
  have h (i : Fin l.count → ℕ) :
      ∃ y, Graph ((S.fock c.hbar).energy.power 1) (x.J.symm (occupationCoordinates W v i)) y ∧
        ‖y‖ ≤ M * ‖occupationCoordinates W z i‖ := by
    obtain ⟨w, hw, hwb⟩ := occupation_atoms W hz i
    obtain ⟨u, hu, hub⟩ := powerMono x.D.positive
      (by norm_num [lateInverseOrder] : lateInverseOrder 1 ≤ 2) hw
    obtain ⟨y, hy, hyb⟩ := transfer i u hu
    have hy' := (transportPower (fock_transport x.F) 1 _ _).mp hy
    rw [ordinary_sectors_eq hx] at hy'
    exact ⟨y, hy', hyb.trans (mul_le_mul_of_nonneg_left (hub.trans hwb) hM)⟩
  choose y hy hyb using h
  let Y : lp (fun _ : Fin l.count → ℕ => x.H.E) 2 :=
    ⟨y, ((lp.memℓp (occupationCoordinates W z)).norm.const_smul M).mono hyb⟩
  refine ⟨Y, hy, ?_⟩
  rw [← (occupationCoordinates W).norm_map z]
  exact lp_norm_bound hM hyb

/-- On a registered final cut the late inverse routing supplies the
caught first-order column with one 5/3 order increase. The principal
inverse bound at that source order is explicit. -/
theorem finalCut_ordinary_fibre_power_one {P : WeightedAxes} {m : ℕ → ℕ}
    (F₀ : FactorFamily (elementaryBoundary c)) (p : CutPlan F₀.finalLaws P m)
    (o : OperatingData completedHilbert)
    (D : LateInverseRouting (elementaryBoundary c).boundary.fock.energy F₀.binding.map.symm
      F₀.clockRotation.map F₀.occupied.map.symm F₀.emission.map.symm)
    (principal : PowerOrderOn (elementaryBoundary c).boundary.fock.energy (principalInverse F₀)
      Set.univ (lateInverseOrder 1) (lateInverseOrder 1)) :
    let x₀ := finalCut F₀ p o
    ∃ M ≥ (0 : ℝ), ∀ (W : Swap x₀ H l) (A : Shear c) (S : Sectors x₀.H)
      (b : WhiteBasis), x₀.θ.boundary = A.boundary S b →
      ∀ {v z : W.kit.H.E}, Graph ((ReceiptFreeCharge.ofSwap W).total.power 2) v z →
      ∃ y : lp (fun _ : Fin l.count → ℕ => x₀.H.E) 2,
        (∀ i, Graph ((S.fock c.hbar).energy.power 1)
          (x₀.J.symm (occupationCoordinates W v i)) (y i)) ∧ ‖y‖ ≤ M * ‖z‖ := by
  obtain ⟨M, hM, h⟩ := finalCut_inverse_power_of_routes F₀ p o
    (by norm_num : (0 : ℝ) ≤ 1) D principal
  refine ⟨M, hM, ?_⟩
  intro W A S b hx v z hz
  exact ordinary_fibre_power_one_of_transfer W A S b hx hM (fun i w => h _ w) hz

/-- The second-order graph bound on a particular receipt vector is exactly
the square-summable column of its shifted physical fibre graphs. This
also applies directly to the difference of the two actual branch vectors. -/
theorem receipt_power_two_iff_occupation_fibres (W : Swap x H l) (v : W.kit.H.E) (B : ℝ) :
    (ReceiptFreeCharge.ofSwap W).total.graphBound 2 v B ↔
      ∃ y : lp (fun _ : Fin l.count → ℕ => x.H.E) 2,
        (∀ i, Graph (x.D.energy.mult (fun e => powerSymbol 2 (e + c.mass * l.charge i)))
          (occupationCoordinates W v i) (y i)) ∧ ‖y‖ ≤ B := by
  let A := occupationCoordinates W
  have hf (y : W.kit.H.E) : Graph ((ReceiptFreeCharge.ofSwap W).total.power 2) v y ↔
      ∀ i, Graph (x.D.energy.mult (fun e => powerSymbol 2 (e + c.mass * l.charge i)))
        (A v i) (A y i) :=
    total_graph_fibres W.kit.split (swapBasis W) x.D.energy (fun i => c.mass * l.charge i) v y
  constructor
  · rintro ⟨y, hy, hyb⟩
    exact ⟨A y, (hf y).mp hy, by simpa only [A.norm_map] using hyb⟩
  · rintro ⟨y, hy, hyb⟩
    refine ⟨A.symm y, (hf _).mpr ?_, by simpa only [A.symm.norm_map] using hyb⟩
    simpa only [A.apply_symm_apply] using hy

/-- The difference bound is equivalent to the shifted second-order
graphs of the literal compact-minus-dated field fibres with their common
equipment occupation and square-summable output. -/
theorem receipt_difference_power_two_iff_fibres (W : Swap x H l) (U V : Unitary x.H x.H)
    (v : W.kit.H.E) (B : ℝ) :
    (ReceiptFreeCharge.ofSwap W).total.graphBound 2
      (W.kit.split.left.pull (unitaryOp U) v - W.kit.split.left.pull (unitaryOp V) v) B ↔
      ∃ y : lp (fun _ : Fin l.count → ℕ => x.H.E) 2,
        (∀ i, Graph (x.D.energy.mult (fun e => powerSymbol 2 (e + c.mass * l.charge i)))
          (U (occupationCoordinates W v i) - V (occupationCoordinates W v i)) (y i)) ∧
        ‖y‖ ≤ B := by
  rw [receipt_power_two_iff_occupation_fibres]
  have h (i : Fin l.count → ℕ) :
      occupationCoordinates W
        (W.kit.split.left.pull (unitaryOp U) v - W.kit.split.left.pull (unitaryOp V) v) i =
        U (occupationCoordinates W v i) - V (occupationCoordinates W v i) := by
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply]
    change coordinates W.kit.split (swapBasis W) (W.kit.split.left.pull (unitaryOp U) v) i -
      coordinates W.kit.split (swapBasis W) (W.kit.split.left.pull (unitaryOp V) v) i = _
    rw [left_coordinates, left_coordinates]
    rfl
  simp only [h]

/-- The actual reduced fourth moments can supply a local second-order
bound for either branch, with the same constant as for the caught input. -/
theorem receipt_power_two_of_reached_fourth (W : Swap x H l) {v : W.kit.H.E}
    {field equipment : Measure ℝ} {D P : ℝ}
    (laws : ReceiptCaughtBudgets.ReachedReceiptLaws W v field equipment)
    (hD : Integrable (fun e => (1 + e) ^ (4 : ℕ)) field)
    (hP : Integrable (fun e => (1 + e) ^ (4 : ℕ)) equipment)
    (hDb : (∫ e, (1 + e) ^ (4 : ℕ) ∂field) ≤ D)
    (hPb : (∫ e, (1 + e) ^ (4 : ℕ) ∂equipment) ≤ P) :
    (ReceiptFreeCharge.ofSwap W).total.graphBound 2 v (Real.sqrt (8 * (D + P))) := by
  obtain ⟨ρ, σ, hρ, hσ, hf, he⟩ := laws
  obtain ⟨z, hz, hzb⟩ := ReceiptCaughtBudgets.input_power_two_of_reduced_fourth W (D := D) (P := P) hρ hσ
    (by rwa [hf]) (by rwa [he]) (by rwa [hf]) (by rwa [he])
  exact ⟨z, hz, (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hzb)).mpr hzb⟩

open private liftPhase from QG.Canonical.BlackHoles.ExchangeAdmission
open private splitPull_commute from QG.Scalar.Integration.Operations.Admission

/-- A field-only swap leaves the actual equipment reduction invariant. -/
theorem receipt_equipment_after_field (W : Swap x H l) (U : Unitary x.H x.H)
    {v : W.kit.H.E} {σ : State W.kit.equipment}
    (hσ : VectorInput W.kit.split.right.pull v σ) :
    VectorInput W.kit.split.right.pull (W.kit.split.left.pull (unitaryOp U) v) σ := by
  let V := liftPhase W.kit.split U
  change VectorInput W.kit.split.right.pull (V v) σ
  refine ⟨(V.norm_map v).trans hσ.1, ?_⟩
  intro A
  let B := W.kit.split.right.pull A
  have h := (DFunLike.congr_fun (splitPull_commute W.kit.split (unitaryOp U) A) v).symm
  rw [hσ.2 A]
  change inner ℂ v (B v) = inner ℂ (V v) (B (V v))
  change B (V v) = V (B v) at h
  rw [h, V.inner_map_map]

/-- A branch needs its own reduced field fourth moment. Its equipment
fourth moment can be taken from the unchanged caught reduction. -/
theorem receipt_endpoint_power_two_of_field_fourth (W : Swap x H l) (U : Unitary x.H x.H)
    {v : W.kit.H.E} {ρ : State x.H} {σ : State W.kit.equipment} {D P : ℝ}
    (hρ : VectorInput W.kit.split.left.pull (W.kit.split.left.pull (unitaryOp U) v) ρ)
    (hσ : VectorInput W.kit.split.right.pull v σ)
    (hD : Integrable (fun e => (1 + e) ^ (4 : ℕ)) (stateLaw ρ x.D.energy))
    (hP : Integrable (fun e => (1 + e) ^ (4 : ℕ)) (stateLaw σ W.kit.A))
    (hDb : (∫ e, (1 + e) ^ (4 : ℕ) ∂stateLaw ρ x.D.energy) ≤ D)
    (hPb : (∫ e, (1 + e) ^ (4 : ℕ) ∂stateLaw σ W.kit.A) ≤ P) :
    (ReceiptFreeCharge.ofSwap W).total.graphBound 2
      (W.kit.split.left.pull (unitaryOp U) v) (Real.sqrt (8 * (D + P))) :=
  receipt_power_two_of_reached_fourth W
    ⟨ρ, σ, hρ, receipt_equipment_after_field W U hσ, rfl, rfl⟩ hD hP hDb hPb

/-- A second-order bound on the branch difference and a first-order
domain witness on either branch suffice for charge interpolation. The
second-order norm in the conclusion can retain cancellations. -/
theorem receipt_interpolate_difference (W : Swap x H l) {v₁ v₂ y₁ : W.kit.H.E} {B : ℝ}
    (first : Graph (ReceiptFreeCharge.ofSwap W).total.operator v₁ y₁)
    (difference : (ReceiptFreeCharge.ofSwap W).total.graphBound 2 (v₁ - v₂) B) :
    ∃ y₂, Graph (ReceiptFreeCharge.ofSwap W).total.operator v₂ y₂ ∧
      ‖y₁ - y₂‖ ^ 2 ≤ ‖v₁ - v₂‖ * B := by
  let Q := ReceiptFreeCharge.ofSwap W
  obtain ⟨z, hz, hzb⟩ := difference
  obtain ⟨u, hu, hub⟩ := midpoint Q.nonnegative hz
  let d := u - (v₁ - v₂)
  have hd : Graph Q.total.operator (v₁ - v₂) d :=
    (powerOne Q.total _ _).mp (by rwa [sub_add_cancel])
  refine ⟨y₁ - d, ?_, ?_⟩
  · simpa only [sub_sub_cancel] using graphSub first hd
  · rw [sub_sub_cancel]
    exact ((pow_le_pow_left₀ (norm_nonneg _) (unshifted_le_shifted Q.nonnegative hu) 2).trans hub).trans
      (mul_le_mul_of_nonneg_left hzb (norm_nonneg _))

private theorem receipt_hilbert_difference (W : Swap x H l) (U V : Unitary x.H x.H)
    {v : W.kit.H.E} (budget : lp (fun _ : Fin l.count → ℕ => ℝ) 2)
    (h : ∀ i, ‖U (occupationCoordinates W v i) - V (occupationCoordinates W v i)‖ ≤ ‖budget i‖) :
    ‖W.kit.split.left.pull (unitaryOp U) v - W.kit.split.left.pull (unitaryOp V) v‖ ≤ ‖budget‖ := by
  let A := occupationCoordinates W
  rw [← A.norm_map]
  apply lp.norm_mono (by norm_num)
  intro i
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply]
  change ‖coordinates W.kit.split (swapBasis W) (W.kit.split.left.pull (unitaryOp U) v) i -
    coordinates W.kit.split (swapBasis W) (W.kit.split.left.pull (unitaryOp V) v) i‖ ≤ _
  rw [left_coordinates, left_coordinates]
  exact h i


/-- Separate bounds on the two physical endpoints supply the input to the
difference interpolation when only separate fourth moments are available. -/
theorem receipt_difference_of_endpoint_graphs (W : Swap x H l) {v₁ v₂ : W.kit.H.E}
    {B₁ B₂ : ℝ}
    (h₁ : (ReceiptFreeCharge.ofSwap W).total.graphBound 2 v₁ B₁)
    (h₂ : (ReceiptFreeCharge.ofSwap W).total.graphBound 2 v₂ B₂) :
    (∃ y₁, Graph (ReceiptFreeCharge.ofSwap W).total.operator v₁ y₁) ∧
      (ReceiptFreeCharge.ofSwap W).total.graphBound 2 (v₁ - v₂) (B₁ + B₂) := by
  let Q := ReceiptFreeCharge.ofSwap W
  obtain ⟨z₁, hz₁, hzb₁⟩ := h₁
  obtain ⟨z₂, hz₂, hzb₂⟩ := h₂
  obtain ⟨u₁, hu₁, _⟩ := midpoint Q.nonnegative hz₁
  exact ⟨⟨u₁ - v₁, (powerOne Q.total _ _).mp (by rwa [sub_add_cancel])⟩,
    ⟨z₁ - z₂, graphSub hz₁ hz₂, (norm_sub_le _ _).trans (add_le_add hzb₁ hzb₂)⟩⟩

open ReceiptPrecursorAxis (datedAxis axis_valid axis_unit lowerEdge_pos)
open ReceiptPrecursorCarrierChart (dated_exchange_difference)
open ReceiptPrecursorCompactPair (canonical_shift exchange rawPairing)
open ReceiptPrecursorSwapComparison (exchangeSign local_signed_exchange)
open ReceiptPrecursorWeylRate (compactPositionAmp weyl_rate)
open ReceiptCaughtBudgets (WickSquareReadings aggregate_weyl_budget gaussianFactor)

/-- One supported signed exchange is selected for both comparisons. The
caught column and Wick readings give the Hilbert estimate. The only
output-domain premises refer to the actual compact branch and the actual
compact-minus-dated difference. -/
theorem common_receipt_exchange_on_fibres (w : Field x) (A : Shear c)
    (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = A.boundary S b) (H₀ : Harmonics)
    {θ : ℝ} (hθ : 0 < θ) (j : ℕ) {O : Hilbert} (D : Resolution 1 0)
    (J : O.E ≃ₗᵢ[ℂ] Osc (1 + 0)) (ht : Total (ket one_pos D J)) :
    ∃ C ≥ (0 : ℝ),
      ∀ {F : Barrier} {s : Span F} {R T a₁ a₂ : ℝ} {l : Catch s R T a₁ a₂}
        (W : Swap x H₀ l) (hR : 0 < R), 1 ≤ R → (4 / θ) ^ 5 ≤ R →
      (1 / 2 : ℝ) ≤ rawPairing c H₀ hθ hR → ∀ hp : rawPairing c H₀ hθ hR ≠ 0,
      let A₀ := physicalPlane A S b hx w (canonical_shift c H₀ hθ hR hp)
      ∃ U : Unitary x.H x.H,
        unitaryOp U ∈ supportedLabels x (Metric.closedBall (0 : Space3) (θ * R * c.length / 2)) ∧
        Function.Involutive U ∧
        (∀ i v, U ((A₀.columns D J ht).V i v) =
          exchangeSign (-1) i • (A₀.columns D J ht).V (exchange i) v) ∧
        ∀ {v : W.kit.H.E} {B q₀ r₀ : ℝ}
          (y : lp (fun _ : Fin l.count → ℕ => x.H.E) 2),
        (∀ i, Graph ((S.fock c.hbar).energy.power 1)
          (x.J.symm (occupationCoordinates W v i)) (y i)) →
        WickSquareReadings W A S b (compactPositionAmp c H₀ hθ hR) v q₀ r₀ →
        let a := datedAxis c H₀ hR
        let ha := axis_valid H₀ (lowerEdge_pos c hR)
        let hn := axis_unit H₀ (lowerEdge_pos c hR)
        let v₁ := W.kit.split.left.pull (unitaryOp U) v
        let v₂ := W.kit.split.left.pull (unitaryOp (ReceiptPrecursor.fieldPrecursor x a ha hn)) v
        (∃ y₁, Graph (ReceiptFreeCharge.ofSwap W).total.operator v₁ y₁) →
        (ReceiptFreeCharge.ofSwap W).total.graphBound 2 (v₁ - v₂) B →
        let τ := (-1 : ℝ) / c.hbar
        let r := (A.form (shift (compactPositionAmp c H₀ hθ hR))).r
        ∃ y₁ y₂, Graph (ReceiptFreeCharge.ofSwap W).total.operator v₁ y₁ ∧
          Graph (ReceiptFreeCharge.ofSwap W).total.operator v₂ y₂ ∧
          ‖y₁ - y₂‖ ^ 2 ≤ gaussianFactor * (C / R ^ j * (‖y‖ + ‖v‖) +
            3 * (|τ| * (Real.sqrt q₀ + Real.sqrt r₀) + |τ * r| * ‖v‖)) * B := by
  obtain ⟨C, hC, hWeyl⟩ := weyl_rate w A S b hx H₀ hθ j
  refine ⟨C, hC, ?_⟩
  intro F s R T a₁ a₂ l W hR hlarge hmesh hpair hp A₀
  obtain ⟨U, hs, hi, hU⟩ := local_signed_exchange D J ht w A S b hx H₀ hθ hR hp
  refine ⟨U, hs, hi, hU, ?_⟩
  intro v B q₀ r₀ y hy hWick a ha hn v₁ v₂ hfirst hdiff τ r
  obtain ⟨cols, hq, hr⟩ := hWick
  obtain ⟨budget, hcolumns, hbudget⟩ := aggregate_weyl_budget W A S b _ (by positivity : 0 ≤ C / R^j)
    y hy cols
  let V := ReceiptPrecursor.fieldPrecursor x a ha hn
  have hsmall : ‖v₁ - v₂‖ ≤ ‖budget‖ := by
    apply receipt_hilbert_difference W U V budget
    intro i
    obtain ⟨z₁, κ, hgraph, hwick, bound⟩ := hcolumns i
    let u := x.J.symm (occupationCoordinates W v i)
    have hκ : 0 ≤ κ := (mul_nonneg (abs_nonneg _) (norm_nonneg _)).trans hwick.scalar
    have h := dated_exchange_difference D J ht x H₀ hR
      (physicalPlane A S b hx w (canonical_shift c H₀ hθ hR hp)) U hU (x.J u) 3
      (C / R ^ j * (‖z₁‖ + ‖u‖) + 3 * κ) (by positivity)
      (hWeyl R hR hlarge hmesh hpair hp u z₁ κ hgraph hwick)
    dsimp only [u] at h
    rw [x.J.apply_symm_apply] at h
    exact h.trans bound
  obtain ⟨y₁, hy₁⟩ := hfirst
  obtain ⟨y₂, hy₂, hout⟩ := receipt_interpolate_difference W hy₁ hdiff
  have hB : 0 ≤ B := (norm_nonneg _).trans hdiff.choose_spec.2
  have hq' : ‖cols.quadratic‖ = Real.sqrt q₀ := by rw [← hq, Real.sqrt_sq (norm_nonneg _)]
  have hr' : ‖cols.linear‖ = Real.sqrt r₀ := by rw [← hr, Real.sqrt_sq (norm_nonneg _)]
  rw [hq', hr'] at hbudget
  exact ⟨y₁, y₂, hy₁, hy₂, hout.trans (mul_le_mul_of_nonneg_right (hsmall.trans hbudget) hB)⟩

end Receipt

end QG.Scalar.Binding.ReceiptNonradialCarrier
