import QG.Scalar.BlackHoles.Binding.Occupation.NativeHighNumber
import QG.Scalar.BlackHoles.Binding.Occupation.NativeHats
import QG.Spectral.Atoms

/-! Physical high-number directions perpendicular to a fixed native analysis range. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.BH QG.Recognition QG.Spectral
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Binding.NativeSpare

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F)

private theorem bounded_at_atom {H : Hilbert} (S : Spectrum H) {a : ℝ} {v : H.E}
    {g : ℝ → ℂ} (hg : IsBoundedBorel g) (hv : S.P {a} v = v) :
    S.bounded g v = g a • v := by
  apply graphUnique (graphBounded S hg v)
  apply (graphCongr S hg.1 measurable_const _).mpr (graphConst S v (g a))
  exact ((eigenLaw S a v).mp ((eigenProjection S a v).mpr hv)).mono fun e he => by simp [he]

private theorem inner_bounded_at_atom {H : Hilbert} (S : Spectrum H) {a : ℝ} {v : H.E}
    {g : ℝ → ℂ} (hg : IsBoundedBorel g) (hv : S.P {a} v = v) (u : H.E) :
    ⟪v, S.bounded g u⟫_ℂ = g a * ⟪v, u⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, boundedAdj S hg,
    bounded_at_atom S (bbStar hg) hv, inner_smul_left]
  simp

private theorem count_symbol_borel (p : Plateau) (i : ℕ) (s : ℝ) :
    IsBoundedBorel (fun u => (1 - p.taper i (u / s) : ℝ) : ℝ → ℂ) := by
  have h := (p.smooth i).2
  have hm : Measurable (p.taper i) := (h.2.1 0).continuous.measurable
  refine ⟨(measurable_const.sub (hm.comp (measurable_id.div_const s))).complex_ofReal, 1, fun u => ?_⟩
  let t := u / s
  have hLo : 0 ≤ p.taper i t := by
    rw [← h.2.2.2.1 (min t (p.edge i)) (min_le_right _ _)]
    exact h.2.2.1 (min_le_left _ _)
  have hHi : p.taper i t ≤ 1 := by
    rw [← h.2.2.2.2 (max t (2 * p.edge i)) (le_max_right _ _)]
    exact h.2.2.1 (le_max_left _ _)
  change ‖((1 - p.taper i t : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hHi)]
  exact sub_le_self _ hLo

private theorem fraction_zero_of_high_number (i : ℕ) (hi : B.clock.s.floor ≤ i)
    {a : ℝ} {v : x.H.E} (hv : x.F.number.P {a} v = v)
    (ha : 2 * B.clock.data.windows.counts.edge i * (r i)^2 ≤ a) :
    B.clock.data.Z i v = 0 := by
  let p := B.clock.data.windows.counts
  let s := (r i)^2
  obtain ⟨M, _, hM⟩ := (B.clock.data.windows.fraction i).2 hi
  have hs : 0 < s := by dsimp [s]; unfold r; positivity
  have hTaper : p.taper i (a/s) = 1 :=
    (p.smooth i).2.2.2.2.2 _ ((le_div_iff₀ hs).2 ha)
  have hWindow : p.window x.F.number i s v = 0 := by
    rw [Plateau.window, bounded_at_atom x.F.number (count_symbol_borel p i s) hv,
      hTaper, sub_self, Complex.ofReal_zero, zero_smul]
  change (B.clock.data.windows.Z i) v = 0
  rw [hM]
  change p.window x.F.number i s (M (p.window x.F.number i s v)) = 0
  rw [hWindow, map_zero, map_zero]

private theorem exists_number_threshold (b : ℝ) :
    ∃ N : ℕ, ∀ i, B.clock.s.χ i b ≠ 0 →
      2 * B.clock.data.windows.counts.edge i * (r i)^2 ≤ (N : ℝ) := by
  have hR : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hR.eventually_ge_atTop (2 * b + 1))
  let L (i : ℕ) := 2 * B.clock.data.windows.counts.edge i * (r i)^2
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ i ∈ Finset.range K, L i)
  refine ⟨N, fun i hi => ?_⟩
  have hBand := (B.clock.s.support i).2.1 (subset_tsupport _ hi)
  have hiK : i ∈ Finset.range K := by
    apply Finset.mem_range.mpr
    by_contra! hNot
    linarith [hK i hNot, hBand.1]
  have hiL : L i ≤ ∑ j ∈ Finset.range K, L j := by
    apply Finset.single_le_sum (f := L) ?_ hiK
    intro l _
    have hp := (B.clock.data.windows.counts.smooth l).1
    dsimp [L]
    positivity
  exact hiL.trans hN.le

private theorem fraction_atom (b : ℝ) {a : ℝ} {v : x.H.E} (hv : x.F.number.P {a} v = v)
    (ha : ∀ i, B.clock.s.χ i b ≠ 0 →
      2 * B.clock.data.windows.counts.edge i * (r i)^2 ≤ a) :
    (B.Y.Z b).P {0} v = v := by
  apply (eigenProjection (B.Y.Z b) 0 v).mp
  rw [zero_smul, QG.Canonical.BH.partition.graph B.clock (B.Y.law b)]
  refine (hasSum_zero : HasSum (fun _ : ℕ => (0 : x.H.E)) 0).congr_fun fun i => ?_
  by_cases hi : B.clock.s.χ i b = 0
  · simp [hi]
  · have hFloor : B.clock.s.floor ≤ i := by
      by_contra! h
      exact hi (congrFun (B.clock.s.inactive.1 i h) b)
    rw [fraction_zero_of_high_number B i hFloor hv (ha i hi), smul_zero]

private theorem clock_atom {v : x.H.E} (hv : B.clock.data.P v = 0) :
    B.clock.data.C.P {0} v = v := by
  have h := DFunLike.congr_fun B.clock.data.form.2.1 v
  have hv' : (1 - B.clock.data.P) v = v := by simp [hv]
  change B.clock.data.C.P {0} ((1 - B.clock.data.P) v) = (1 - B.clock.data.P) v at h
  simpa only [hv'] using h

private theorem inner_analyse_zero (j : ℕ) (b z : ℝ) {v : x.H.E}
    (hC : B.clock.data.C.P {0} v = v) (hZ : (B.Y.Z b).P {0} v = v) (u : x.H.E) :
    ⟪v, QG.Canonical.BH.analyse B.clock B.Y.Z j b z u⟫_ℂ = 0 := by
  let C := B.clock.data.C
  let T := uStar B.clock.s b
  let U := C.bounded (forward 1 T)
  let g (t : ℝ) : ℂ := folded (B.clock.s.ζ j) t z
  let h (t : ℝ) : ℂ := tent ((t-b)/weight B.clock.s j)
  let S := Icc (r j/2) (2*r j)
  have hg : IsBoundedBorel g := NativeHats.folded_boundedBorel _ _
  have hh : IsBoundedBorel h := NativeHats.tent_affine_boundedBorel _ _
  have hU : U v = v := by
    rw [show U = C.bounded (forward 1 T) from rfl, bounded_at_atom C (forwardBB 1 T) hC]
    simp [forward]
  have hS : (0 : ℝ) ∉ S := by
    intro hMem
    exact (not_le_of_gt (show 0 < r j/2 by unfold r; positivity)) hMem.1
  have hBand : ⟪v, QG.Canonical.BH.bandProject B.clock.data j u⟫_ℂ = 0 := by
    change ⟪v, C.P S (B.clock.data.P u)⟫_ℂ = 0
    rw [← boundedInd C measurableSet_Icc, inner_bounded_at_atom C
      (indBB measurableSet_Icc) hC]
    change ind S 0 * _ = _
    rw [ind, Set.indicator_of_notMem hS, zero_mul]
  change ⟪v, U.adjoint ((B.Y.Z b).bounded g (U (C.bounded h
    (QG.Canonical.BH.bandProject B.clock.data j u))))⟫_ℂ = 0
  rw [U.adjoint_inner_right, hU, inner_bounded_at_atom (B.Y.Z b) hg hZ,
    show U = C.bounded (forward 1 T) from rfl,
    inner_bounded_at_atom C (forwardBB 1 T) hC, inner_bounded_at_atom C hh hC, hBand]
  simp

/-- Every fixed native analysis range has an infinite orthonormal family in its
orthogonal complement. The family works for arbitrary band and fraction centres
at the chosen mass centre. -/
theorem nativeSpare (D : Body.Reserve B.H) (b : ℝ) :
    ∃ e : ℕ → x.H.E, Orthonormal ℂ e ∧
      ∀ n j z u, ⟪e n, QG.Canonical.BH.analyse B.clock B.Y.Z j b z u⟫_ℂ = 0 := by
  obtain ⟨N, hN⟩ := exists_number_threshold B b
  obtain ⟨e, he, hMode⟩ := NativeHighNumber.nativeHighNumber B D N
  refine ⟨e, he, fun n j z u => inner_analyse_zero B j b z (clock_atom B (hMode n).1) ?_ u⟩
  refine fraction_atom B b (hMode n).2 fun i hi => (hN i hi).trans ?_
  exact_mod_cast (show N ≤ N + n + 1 by omega)

end QG.Scalar.Binding.NativeSpare
