import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkResidue
import QG.Scalar.Scattering.SoftLimits.Marks.FastBalancedEntry
import QG.Scalar.Scattering.Radial.RadialSpectator
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The Cartesian anisotropic pairing is controlled by the squared response
on the hard slices over the fixed soft band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology

namespace QG.Scalar.Scattering

open ScalarModel

open private softDilation softDilation_apply map_softDilation_symm cartesian_softPacket
  legDilation softLeg softLeg_pos map_legDilation from QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation
open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator
open private compact_permutedShellSet from QG.Scalar.Scattering.Collision.Angular.PairHardCoarea
open private spinIntegral_le_sector from QG.Scalar.Scattering.SoftLimits.Marks.FastBalancedEntry

/-- The squared Cartesian response on a fixed soft slice over the permutation closure of the hard set. -/
def softMarkSliceEnergy (c : Constants) (Q : Set (Shell 2)) (a : ℝ)
    (f : Shell 3 → ℂ) (k : Shell 1) : ℝ :=
  ∫ q : Shell 2, ‖({q : Shell 2 | c.hbar • q ∈ permutedShellSet Q}.indicator
    (fun x => (a : ℂ)^9 * f (Fin.append (a • x) (a^6 • k)))) q‖^2

private def softMarkSliceDual_cut (c : Constants) (Q : Set (Shell 2)) (r R a : ℝ)
    (f : Shell 3 → ℂ) : Shell 1 × Shell 2 → ℂ :=
  ({k : Shell 1 | ‖c.hbar • k 0‖ ∈ Icc r R} ×ˢ
    {q : Shell 2 | c.hbar • q ∈ permutedShellSet Q}).indicator
      (fun z => (a : ℂ)^9 * f (Fin.append (a • z.2) (a^6 • z.1)))

private theorem softMarkSliceDual_band_compact (c : Constants) (r R : ℝ) :
    IsCompact {k : Shell 1 | ‖c.hbar • k 0‖ ∈ Icc r R} := by
  have hClosed : IsClosed {k : Shell 1 | ‖c.hbar • k 0‖ ∈ Icc r R} :=
    isClosed_Icc.preimage (by fun_prop)
  refine (isCompact_closedBall (0 : Shell 1) (R / c.hbar)).of_isClosed_subset hClosed ?_
  intro k hk
  have hNorm : ‖k‖ = ‖k 0‖ := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_) (norm_le_pi_norm _ _)
    fin_cases j
    exact le_rfl
  have hR : ‖c.hbar • k 0‖ ≤ R := hk.2
  rw [Metric.mem_closedBall, dist_zero_right, hNorm, le_div_iff₀ c.quantum]
  simpa only [norm_smul, Real.norm_of_nonneg c.quantum.le, mul_comm c.hbar] using hR

private theorem softMarkSliceDual_append_dilate {a : ℝ} (ha : 0 < a) (q : Shell 2) (k : Shell 1) :
    softDilation ha (Fin.append q k) = Fin.append (a • q) (a^6 • k) := by
  rw [softDilation_apply]
  funext j
  fin_cases j <;> rfl

private theorem softMarkSliceDual_cut_memLp (c : Constants) {Q : Set (Shell 2)} (hQ : IsCompact Q)
    (r R : ℝ) {a : ℝ} (ha : 0 < a) {f : Shell 3 → ℂ} (hf : MemLp f 2 volume) :
    MemLp (softMarkSliceDual_cut c Q r R a f) 2 ((volume : Measure (Shell 1)).prod volume) := by
  have hHard : MeasurableSet {q : Shell 2 | c.hbar • q ∈ permutedShellSet Q} :=
    (compact_permutedShellSet hQ).measurableSet.preimage (measurable_const_smul _)
  have hBand := (softMarkSliceDual_band_compact c r R).measurableSet
  have hPull : MemLp (fun x => f (softDilation ha x)) 2 volume := by
    apply MemLp.comp_of_map (g := f) _ (softDilation ha).measurable.aemeasurable
    change MemLp f 2 (volume.map (legDilation (softLeg a) (fun j => (softLeg_pos ha j).ne')))
    rw [map_legDilation _ (softLeg_pos ha)]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  have hAppend := (hPull.const_mul ((a : ℂ)^9)).comp_measurePreserving
    (append_swap_volume_preserving 2 1)
  have hCut := hAppend.indicator (hBand.prod hHard).nullMeasurableSet
  simpa only [Function.comp_def, softMarkSliceDual_append_dilate ha, softMarkSliceDual_cut] using hCut

private theorem softMarkSliceDual_cut_square (c : Constants) (Q : Set (Shell 2)) (r R a : ℝ)
    (f : Shell 3 → ℂ) (k : Shell 1) :
    (∫ q : Shell 2, ‖softMarkSliceDual_cut c Q r R a f (k, q)‖^2) =
      {k : Shell 1 | ‖c.hbar • k 0‖ ∈ Icc r R}.indicator (softMarkSliceEnergy c Q a f) k := by
  classical
  by_cases hk : k ∈ {k : Shell 1 | ‖c.hbar • k 0‖ ∈ Icc r R}
  · rw [indicator_of_mem hk, softMarkSliceEnergy]
    change ‖c.hbar • k 0‖ ∈ Icc r R at hk
    apply integral_congr_ae
    exact .of_forall fun q => by simp [softMarkSliceDual_cut, indicator_apply, hk.1, hk.2]
  · rw [indicator_of_notMem hk]
    change ‖c.hbar • k 0‖ ∉ Icc r R at hk
    calc
      _ = ∫ _ : Shell 2, (0 : ℝ) := by
        apply integral_congr_ae
        exact .of_forall fun q => by
          have hout : (k, q) ∉ ({k : Shell 1 | ‖c.hbar • k 0‖ ∈ Icc r R} ×ˢ
              {q : Shell 2 | c.hbar • q ∈ permutedShellSet Q}) := fun h => hk h.1
          change ‖softMarkSliceDual_cut c Q r R a f (k, q)‖^2 = 0
          unfold softMarkSliceDual_cut
          rw [indicator_of_notMem hout, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      _ = _ := integral_zero _ _

private theorem softMarkSliceDual_pairing (c : Constants) {a : ℝ} (ha : 0 < a)
    (v : Sector 3) (f : Shell 3 → ℂ) (i : Spins 3) :
    (∫ k, conj (cartesian c (softPacket a v) k i) * f k) / (a : ℂ)^3 =
      (Real.sqrt 3 : ℂ) * ∫ x, conj (cartesian c v x i) * ((a : ℂ)^9 * f (softDilation ha x)) := by
  let D := softDilation ha
  let F (x : Shell 3) : ℂ := conj (cartesian c (softPacket a v) x i) * f x
  have hScale : (∫ x, F x) = (a^24 : ℝ) • ∫ x, F (D x) := by
    calc
      _ = ∫ x, F (D (D.symm x)) := by simp only [MeasurableEquiv.apply_symm_apply]
      _ = ∫ x, F (D x) ∂volume.map D.symm :=
        (D.symm.measurableEmbedding.integral_map (fun x => F (D x))).symm
      _ = _ := by rw [map_softDilation_symm ha, integral_smul_measure,
        ENNReal.toReal_ofReal (pow_nonneg ha.le _)]
  change (∫ x, F x) / _ = _
  rw [hScale, Complex.real_smul, ← integral_const_mul, div_eq_mul_inv, ← integral_mul_const,
    ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  simp only [F, D, cartesian_softPacket c ha, MeasurableEquiv.symm_apply_apply, map_mul,
    Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, map_inv₀, map_pow]
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne']

set_option maxHeartbeats 700000 in
private theorem softMarkSliceDual_bound {c : Constants} {Q : Set (Shell 2)} (hQ : IsCompact Q)
    {r R a : ℝ} (ha : 0 < a) {v : Sector 3}
    (hv : supported {k : Shell 3 | firstTwo k ∈ Q ∧ ‖k 2‖ ∈ Icc r R} v)
    (ho : Ordered (cartesian c v)) (hn : normSector (cartesian c v) ≤ 1) (i : Spins 3)
    {f : Shell 3 → ℂ} (hf : MemLp f 2 volume) :
    ‖(∫ k, conj (cartesian c (softPacket a v) k i) * f k) / (a : ℂ)^3‖ ≤
      Real.sqrt 3 * Real.sqrt (∫ k : Shell 1,
        {k : Shell 1 | ‖c.hbar • k 0‖ ∈ Icc r R}.indicator (softMarkSliceEnergy c Q a f) k) := by
  let μ := (volume : Measure (Shell 1)).prod (volume : Measure (Shell 2))
  let A (z : Shell 1 × Shell 2) := Fin.append z.2 z.1
  let X (z : Shell 1 × Shell 2) := cartesian c v (A z) i
  let Y := softMarkSliceDual_cut c Q r R a f
  let B := {k : Shell 1 | ‖c.hbar • k 0‖ ∈ Icc r R}
  let P := {q : Shell 2 | c.hbar • q ∈ permutedShellSet Q}
  have hA : MeasurePreserving A μ volume := append_swap_volume_preserving 2 1
  have hEmb : MeasurableEmbedding A := hA.measurable.measurableEmbedding (by
    intro z w h
    apply Prod.ext
    · funext j
      fin_cases j
      exact congrFun h 2
    · funext j
      fin_cases j
      · exact congrFun h 0
      · exact congrFun h 1)
  have hX : MemLp X 2 μ := (ho.1 i).comp_measurePreserving hA
  have hY : MemLp Y 2 μ := softMarkSliceDual_cut_memLp c hQ r R ha hf
  have hXzero : ∀ᵐ z ∂μ, z ∉ B ×ˢ P → X z = 0 := by
    filter_upwards [hA.quasiMeasurePreserving.ae (softMark_supported hv ho).2] with z hz hb
    apply congrFun (hz ?_) i
    intro hz'
    have hPair : firstTwo (c.hbar • A z) = c.hbar • z.2 := by
      funext j
      fin_cases j <;> rfl
    have hLast : (c.hbar • A z) 2 = c.hbar • z.1 0 := rfl
    apply hb
    have hHard : firstTwo (c.hbar • A z) ∈ Q := hz'.1
    have hSoft : ‖(c.hbar • A z) 2‖ ∈ Icc r R := hz'.2
    rw [hPair] at hHard
    rw [hLast] at hSoft
    exact ⟨hSoft, ⟨Equiv.refl _, hHard⟩⟩
  have hPairing : (∫ x, conj (cartesian c v x i) * ((a : ℂ)^9 * f (softDilation ha x))) =
      ∫ z, conj (X z) * Y z ∂μ := by
    rw [← hA.integral_comp hEmb]
    apply integral_congr_ae
    filter_upwards [hXzero] with z hz
    change conj (X z) * ((a : ℂ)^9 * f (softDilation ha (A z))) = conj (X z) * Y z
    rw [show softDilation ha (A z) = Fin.append (a • z.2) (a^6 • z.1) from
      softMarkSliceDual_append_dilate ha _ _]
    by_cases hb : z ∈ B ×ˢ P
    · change _ = conj (X z) * ((B ×ˢ P).indicator _ z)
      rw [indicator_of_mem hb]
    · simp only [hz hb, map_zero, zero_mul]
  have hXsq : (∫ z, ‖X z‖^2 ∂μ) ≤ 1 := by
    have hb : normSector (cartesian c v)^2 ≤ (1 : ℝ)^2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2
    rw [normSector, Real.sq_sqrt (sectorInner_diag_nonneg _), one_pow] at hb
    change (∫ z, ‖cartesian c v (A z) i‖^2 ∂μ) ≤ 1
    rw [hA.integral_comp hEmb (fun k => ‖cartesian c v k i‖^2)]
    exact (spinIntegral_le_sector ho.1 i).trans hb
  have hYsq : (∫ z, ‖Y z‖^2 ∂μ) = ∫ k : Shell 1, B.indicator (softMarkSliceEnergy c Q a f) k := by
    rw [integral_prod _ (hY.integrable_norm_pow (by decide))]
    exact integral_congr_ae (.of_forall (softMarkSliceDual_cut_square c Q r R a f))
  rw [softMarkSliceDual_pairing c ha, hPairing, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  calc
    _ ≤ ∫ z, ‖conj (X z) * Y z‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ z, ‖X z‖ * ‖Y z‖ ∂μ := by simp only [norm_mul, Complex.norm_conj]
    _ ≤ Real.sqrt (∫ z, ‖X z‖^2 ∂μ) * Real.sqrt (∫ z, ‖Y z‖^2 ∂μ) :=
      integral_mul_le_sqrt_integral_sq_mul hX.norm hY.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    _ ≤ _ := by
      rw [← hYsq]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hXsq).trans_eq Real.sqrt_one)
          (Real.sqrt_nonneg (∫ z, ‖Y z‖^2 ∂μ))

/-- Decay in the full Cartesian square integral on the soft band suffices
for the normalized pairing against a varying packet in the unit ball. -/
theorem softMark_slice_dual_integral {c : Constants} {Q : Set (Shell 2)} {a : ℕ → ℝ} {r R : ℝ}
    (hQ : IsCompact Q) (ha : ∀ j, 0 < a j) {v : ℕ → Sector 3}
    (hv : ∀ j, supported {k : Shell 3 | firstTwo k ∈ Q ∧ ‖k 2‖ ∈ Icc r R} (v j))
    (ho : ∀ j, Ordered (cartesian c (v j))) (hn : ∀ j, normSector (cartesian c (v j)) ≤ 1)
    (i : Spins 3) {f : ℕ → Shell 3 → ℂ} (hf : ∀ j, MemLp (f j) 2 volume)
    (hE : Tendsto (fun j => ∫ k : Shell 1,
      {k : Shell 1 | ‖c.hbar • k 0‖ ∈ Icc r R}.indicator (softMarkSliceEnergy c Q (a j) (f j)) k)
        atTop (𝓝 0)) :
    Tendsto (fun j => (∫ k, conj (cartesian c (softPacket (a j) (v j)) k i) * f j k) /
      (a j : ℂ)^3) atTop (𝓝 0) := by
  have hRoot := hE.sqrt.const_mul (Real.sqrt 3)
  simp only [Real.sqrt_zero, mul_zero] at hRoot
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun j => softMarkSliceDual_bound hQ (ha j) (hv j) (ho j) (hn j) i (hf j)) hRoot

/-- A common eventual bound and almost-everywhere decay of the squared
hard response give decay on the full ordered soft unit ball. -/
theorem softMark_slice_dual {c : Constants} {Q : Set (Shell 2)} {a : ℕ → ℝ} {r R : ℝ}
    (hQ : IsCompact Q) (ha : ∀ j, 0 < a j) {v : ℕ → Sector 3}
    (hv : ∀ j, supported {k : Shell 3 | firstTwo k ∈ Q ∧ ‖k 2‖ ∈ Icc r R} (v j))
    (ho : ∀ j, Ordered (cartesian c (v j))) (hn : ∀ j, normSector (cartesian c (v j)) ≤ 1)
    (i : Spins 3) {f : ℕ → Shell 3 → ℂ} (hf : ∀ j, MemLp (f j) 2 volume) :
    let E j (k : Shell 1) := ∫ q : Shell 2, ‖({q : Shell 2 | c.hbar • q ∈ permutedShellSet Q}.indicator
      (fun x => (a j : ℂ)^9 * f j (Fin.append (a j • x) ((a j)^6 • k)))) q‖^2
    (∃ C : ℝ, ∀ᶠ j in atTop, ∀ᵐ k : Shell 1 ∂volume, ‖c.hbar • k 0‖ ∈ Icc r R → E j k ≤ C) →
    (∀ᵐ k : Shell 1 ∂volume, ‖c.hbar • k 0‖ ∈ Icc r R → Tendsto (fun j => E j k) atTop (𝓝 0)) →
    Tendsto (fun j => (∫ k, conj (cartesian c (softPacket (a j) (v j)) k i) * f j k) /
      (a j : ℂ)^3) atTop (𝓝 0) := by
  intro E hBound hLimit
  let B := {k : Shell 1 | ‖c.hbar • k 0‖ ∈ Icc r R}
  obtain ⟨C, hC⟩ := hBound
  have hB : IsCompact B := softMarkSliceDual_band_compact c r R
  have hEnergy (j : ℕ) : Integrable (B.indicator (E j)) volume := by
    have hCut := (softMarkSliceDual_cut_memLp c hQ r R (ha j) (hf j)).integrable_norm_pow (by decide)
    apply hCut.integral_prod_left.congr
    exact .of_forall (softMarkSliceDual_cut_square c Q r R (a j) (f j))
  apply softMark_slice_dual_integral hQ ha hv ho hn i hf
  change Tendsto (fun j => ∫ k, B.indicator (E j) k) atTop (𝓝 0)
  rw [← integral_zero (Shell 1) ℝ]
  refine tendsto_integral_filter_of_dominated_convergence (B.indicator fun _ => C)
    (.of_forall fun j => (hEnergy j).aestronglyMeasurable) ?_
    ((integrableOn_const hB.measure_lt_top.ne).integrable_indicator hB.measurableSet) ?_
  · filter_upwards [hC] with j hj
    filter_upwards [hj] with k hk
    by_cases h : k ∈ B
    · rw [indicator_of_mem h, indicator_of_mem h, Real.norm_of_nonneg]
      · exact hk h
      · exact integral_nonneg fun _ => sq_nonneg _
    · simp only [indicator_of_notMem h, norm_zero, le_refl]
  · filter_upwards [hLimit] with k hk
    by_cases h : k ∈ B
    · simpa only [indicator_of_mem h, Pi.zero_apply] using hk h
    · simpa only [indicator_of_notMem h, Pi.zero_apply] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

end QG.Scalar.Scattering
