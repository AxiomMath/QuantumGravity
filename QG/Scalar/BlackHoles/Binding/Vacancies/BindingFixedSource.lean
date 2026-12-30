import QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadBins
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceCoefficients
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMomentum

/-! The physical source of the binding has no sectors below the marker
triple. Its full tagged Cartesian coefficient map is isometric. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open scoped Classical InnerProductSpace Topology
open QG.Canonical.BindingRanges (rowSpan)

namespace QG.Scalar.Binding.BindingFixedSource

variable {c : Constants} {r : Radius} (p : Body.Calibration r) (x : Realized c)

private theorem zero_wave (n : ℕ) : x.F.wave n 0 =ᵐ[volume] 0 := by
  have h := (RowTableSpectrum.sectors x).wave_smul n 0 0
  change x.F.wave n ((0 : ℂ) • (0 : x.H.E)) =ᵐ[volume]
    (0 : ℂ) • x.F.wave n 0 at h
  simpa only [zero_smul] using h

/-- The closed physical subspace with no occupation below three. -/
def source : Submodule ℂ x.H.E :=
  (x.F.number.P (Iio (3 : ℝ))).toLinearMap.ker

theorem wave_zero (v : source x) {n : ℕ} (hn : n < 3) :
    x.F.wave n (v : x.H.E) =ᵐ[volume] 0 := by
  have hv : x.F.number.P (Iio (3 : ℝ)) v.val = 0 := v.property
  have hn' : (n : ℝ) < 3 := by exact_mod_cast hn
  filter_upwards [x.F.count (Iio (3 : ℝ)) measurableSet_Iio n v.val,
    zero_wave x n] with k hk hz
  simpa only [hv, hn', mem_Iio, ite_true, hz] using hk.symm

/-- The source condition is equivalent to vanishing of the low
occupation waves. -/
theorem mem_source_iff (v : x.H.E) : v ∈ source x ↔
    ∀ n < 3, x.F.wave n v =ᵐ[volume] 0 := by
  constructor
  · intro hv n hn
    exact wave_zero x ⟨v, hv⟩ hn
  · intro hv
    change x.F.number.P (Iio (3 : ℝ)) v = 0
    apply (RowTableSpectrum.sectors x).ext
    intro n
    change x.F.wave n (x.F.number.P (Iio (3 : ℝ)) v) =ᵐ[volume] x.F.wave n 0
    have hc := x.F.count (Iio (3 : ℝ)) measurableSet_Iio n v
    by_cases hn : n < 3
    · have hn' : (n : ℝ) < 3 := by exact_mod_cast hn
      filter_upwards [hc, hv n hn, zero_wave x n] with k h₁ h₂ h₃
      simpa only [mem_Iio, hn', ite_true, h₂, h₃] using h₁
    · have hn' : ¬ (n : ℝ) < 3 := by exact_mod_cast hn
      filter_upwards [hc, zero_wave x n] with k h₁ h₂
      simpa only [mem_Iio, hn', ite_false, h₂, Pi.zero_apply] using h₁

/-- Momentum cuts retain every degree restriction of the source. -/
theorem momentum_mem {S : Set Space3} (hS : MeasurableSet S) (v : source x) :
    RowMomentum.cut x S v.val ∈ source x := by
  apply (mem_source_iff x _).mpr
  intro n hn
  filter_upwards [RowMomentum.cut_wave x hS n v.val, wave_zero x v hn] with k h₁ h₂
  simpa only [h₂, Pi.zero_apply, ite_self] using h₁

/-- The three marker legs force every filtered canonical row into the
same positive-particle source. -/
theorem rowSpan_subset (m : ℕ) (copy : Bool) (U : Set ℝ) :
    rowSpan x p m copy U ⊆ source x := by
  let E := RowTableSpectrum.sectors x
  rw [← RowTableSpectrum.rowSubmodule_coe p x m copy U]
  change RowTableSpectrum.rowSubmodule p x m copy U ≤ source x
  apply Submodule.topologicalClosure_minimal _ _ (x.F.number.P (Iio (3 : ℝ))).isClosed_ker
  apply Submodule.span_le.mpr
  rintro v ⟨n, _, _, hzero, _⟩
  change x.F.number.P (Iio (3 : ℝ)) v = 0
  apply E.ext
  intro q
  change x.F.wave q (x.F.number.P (Iio (3 : ℝ)) v) =ᵐ[volume] x.F.wave q 0
  by_cases hq : q = n + 3
  · subst q
    have hn : ¬ ((n + 3 : ℕ) : ℝ) < 3 := by exact_mod_cast (show ¬ n + 3 < 3 by omega)
    filter_upwards [x.F.count (Iio (3 : ℝ)) measurableSet_Iio (n + 3) v, zero_wave x (n + 3)] with k hk hz
    simpa only [mem_Iio, hn, ite_false, hz, Pi.zero_apply] using hk
  · filter_upwards [x.F.count (Iio (3 : ℝ)) measurableSet_Iio q v, hzero q hq, zero_wave x q] with k hk h0 hz
    simpa only [h0, Pi.zero_apply, ite_self, hz] using hk

variable {p x} {j : ℕ} (G : FixedCompression.Inputs p x j)

/-- Both copies of each fixed row have no sectors below three, regardless of
the action of the moving projection within the second copy. -/
theorem fixedRow_mem (m : ℕ) (v : x.H.E) : G.fixedRow m v ∈ source x := by
  let first := GlobalTableSpectrum.floor j
  have hrow (copy : Bool) (w : x.H.E) :
      RowProjections.row x p first m copy w ∈ source x := by
    by_cases hm : first ≤ m
    · apply rowSpan_subset p x m copy univ
      rw [← RowProjections.rowRange x p first m hm copy]
      exact ⟨w, rfl⟩
    · rw [RowProjections.rowBeforeStart x p first m (lt_of_not_ge hm) copy, zero_apply]
      exact (source x).zero_mem
  exact (source x).add_mem (hrow false v)
    ((source x).sub_mem (hrow true v) (hrow true (G.moving v)))

/-- The full fixed source is the closed strong sum of these rows. -/
theorem fixed_mem (v : x.H.E) : G.fixed v ∈ source x := by
  have h := FixedRowProjections.fixedSum p x (GlobalTableSpectrum.floor j) G.moving
    (GlobalTableSpectrum.pairwiseRows p x G.enclosure) G.below v
  exact (x.F.number.P (Iio (3 : ℝ))).isClosed_ker.mem_of_tendsto h
    (Filter.Eventually.of_forall fun s => (source x).sum_mem fun i _ => fixedRow_mem G i v)

/-- Each refined price component belongs to the physical source. -/
theorem component_mem (a : BindingHeadBins.Index) (v : BindingHeadBins.component G a) :
    v.val ∈ source x := by
  obtain ⟨w, hw⟩ := v.property
  change BindingHeadBins.projection G a w = v.val at hw
  rw [← hw]
  have hc := (FixedCompression.blockSpectral G a.1
    (show MeasurableSet (BindingHeadBins.window a.2) from measurableSet_Ico)).eq
  rw [BindingHeadBins.projection, ← hc]
  exact fixedRow_mem G a.1 ((FixedCompression.spectrum G).P (BindingHeadBins.window a.2) w)

/-- The refined-bin projections reduce all physical total-momentum events
when the moving reserve does. -/
theorem component_commutes (hG : QG.Canonical.BindingRanges.MomentumMap G.moving)
    (a : BindingHeadBins.Index) {S : Set Space3} (hS : MeasurableSet S) :
    Commute (BindingHeadBins.projection G a) (RowMomentum.cut x S) :=
  (RowMomentum.compressed_cut_commutes p x G hG hS
    (show MeasurableSet (BindingHeadBins.window a.2) from measurableSet_Ico)).mul_left
      (RowMomentum.fixedRow_commutes p x G hG a.1 hS)

private theorem hasSum_coefficients (v : source x) :
    HasSum (fun n => ‖BindingSourceCoefficients.coefficients x.F n v.val‖ ^ 2) (‖v‖ ^ 2) := by
  change HasSum (fun n => ‖BindingSourceCoefficients.coefficients x.F n v.val‖ ^ 2) (‖v.val‖ ^ 2)
  have h := Complex.hasSum_re (BindingSourceCoefficients.coefficients_tagged_inner x.F v.val v.val
    (wave_zero x v (by decide : 0 < 3)))
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re] using h

/-- All occupations and spin labels of the physical source are retained in
one isometric Cartesian coefficient map. -/
def coefficients : source x →ₗᵢ[ℂ] lp (fun n => BindingSourceCoefficients.Coefficients n) 2 where
  toFun v := ⟨fun n => BindingSourceCoefficients.coefficients x.F n v.val,
    memℓp_gen (by simpa using (hasSum_coefficients v).summable)⟩
  map_add' v w := lp.ext (funext fun n =>
    (BindingSourceCoefficients.coefficients x.F n).map_add v.val w.val)
  map_smul' a v := lp.ext (funext fun n =>
    (BindingSourceCoefficients.coefficients x.F n).map_smul a v.val)
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    let w : lp (fun n => BindingSourceCoefficients.Coefficients n) 2 :=
      ⟨fun n => BindingSourceCoefficients.coefficients x.F n v.val,
        memℓp_gen (by simpa using (hasSum_coefficients v).summable)⟩
    change ‖w‖ ^ 2 = ‖v‖ ^ 2
    have h := lp.norm_rpow_eq_tsum (by norm_num) w
    norm_num at h
    exact h.trans (hasSum_coefficients v).tsum_eq

/-- In all Cartesian tags the actual momentum projection acts only on
the physical base coordinate, with the spin and internal variables retained. -/
theorem coefficients_momentumCut {S : Set Space3} (hS : MeasurableSet S)
    (v : source x) (n : ℕ) :
    coefficients (x := x) ⟨RowMomentum.cut x S v.val, momentum_mem x hS v⟩ n =
      BindingSourceCoefficients.coefficientCut hS (coefficients v n) :=
  BindingSourceCoefficients.coefficients_momentumCut x.F n v.val hS

end QG.Scalar.Binding.BindingFixedSource
