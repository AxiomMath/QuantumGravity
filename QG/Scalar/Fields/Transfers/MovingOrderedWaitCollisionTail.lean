import QG.Scalar.Fields.Transfers.MovingAdditiveGraphPrice
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionPaired

/-! The lower hard-leg exclusion gives a high-momentum tail on the full
physical carrier, including sectors of arbitrarily large occupation. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Scattering Canonical.CellRegion Canonical.RadialDelay
open private movingJointAdditive from QG.Scalar.Fields.Transfers.MovingAdditiveGraphPrice
open private realizedSectors from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
open private collisionTaper_borel from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionSandwich

variable {c : Constants} {M : UpperMesh} (x : Realized c) (d : Design c M)
  (F : Profiles) (a start : ℝ) (i : ℕ)

/-- The additive count of the same closed high-momentum band used by the
exterior collision projection, on each original Cartesian list. -/
def movingOrderedWait_hardCount : ShellObservable ℝ :=
  sharpAdditiveObservable (movingOrderedWait_hardWeight (c.hbar/c.mass) (scale i))
    (movingOrderedWait_hardWeight_measurable _ _)

theorem movingOrderedWait_hardCount_ge_one {n : ℕ} {k : Shell n}
    (hk : k ∈ movingOrderedWait_collisionRegion d F a start i n) :
    1 ≤ (movingOrderedWait_hardCount (c := c) i).value n k :=
  hk.2.2.1

private theorem collision_norm_le_of_wave (S : Sectors x.H) (u v : x.H.E)
    (h : ∀ n, ∀ᵐ k ∂volume, ∀ s, ‖S.wave n u k s‖ ≤ ‖S.wave n v k s‖) :
    ‖u‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (S.coordinate_sum u).tsum_eq, ← (S.coordinate_sum v).tsum_eq]
  refine (S.coordinate_sum u).summable.tsum_le_tsum (fun j => ?_) (S.coordinate_sum v).summable
  have hAE : ∀ᵐ k ∂waveMeasure j, ‖S.coordinate j u k‖ ≤ ‖S.coordinate j v k‖ := by
    filter_upwards [S.coordinate_ae j u, S.coordinate_ae j v, h j.1] with k hu hv hk
    rw [hu, hv]
    exact hk j.2
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [Lp.norm_def, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae
    (Lp.aestronglyMeasurable _) hAE)

/-- The collision restriction is bounded by the full hard-count graph.
This uses only one hard leg even when the incoming state has no total
occupation cap. -/
theorem movingOrderedWait_collisionProjection_hardCount {v w : x.H.E}
    (hw : Graph (Spectrum.operator ((movingOrderedWait_hardCount (c := c) i).spectral
      (realizedSectors x))) v w) :
    ‖movingOrderedWait_collisionProjection x d F a start i v‖ ≤ ‖w‖ := by
  let S := realizedSectors x
  let N := movingOrderedWait_hardCount (c := c) i
  apply collision_norm_le_of_wave x S
  change Graph ((N.spectral S).mult freq) v w at hw
  intro n
  filter_upwards [movingOrderedWait_collisionProjection_wave x d F a start i n v,
    (N.spectral_graph S freqMeas v w).mp hw n] with k hv hk
  intro s
  change ‖x.F.wave n (movingOrderedWait_collisionProjection x d F a start i v) k s‖ ≤
    ‖x.F.wave n w k s‖
  rw [hv]
  change x.F.wave n w k = _ at hk
  rw [hk]
  by_cases h : k ∈ movingOrderedWait_collisionRegion d F a start i n
  · have hN : 1 ≤ N.value n k := movingOrderedWait_hardCount_ge_one d F a start i h
    simp only [ite_eq_left h, Pi.smul_apply, norm_smul, freq, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans hN)]
    exact le_mul_of_one_le_left (norm_nonneg _) hN
  · simp only [ite_eq_right h, Pi.zero_apply, norm_zero, norm_nonneg]

/-- A stagewise bound on the middle and a graph estimate on its incident
hard occupation give the price for the actual sandwiched collision. -/
theorem movingOrderedWait_collisionSandwich_hardCount {χ : ℝ → ℝ}
    (hχ : Measurable χ) {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ e, |χ e| ≤ C)
    (V : Op x.H) {v w : x.H.E}
    (hw : Graph (Spectrum.operator ((movingOrderedWait_hardCount (c := c) i).spectral
      (realizedSectors x))) v w) :
    ‖movingOrderedWait_collisionSandwich x d F a start i χ V v‖ ≤
      C^2 * ‖V‖ * ‖w‖ := by
  let P := movingOrderedWait_collisionProjection x d F a start i
  let W := x.F.energy.bounded (fun e => (χ (e / scale i) : ℂ))
  have hW : ‖W‖ ≤ C := boundedNorm _ (collisionTaper_borel i hχ hC) hC₀
    (fun e => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hC (e / scale i))
  have hP : ‖P‖ ≤ 1 := movingOrderedWait_collisionProjection_norm x d F a start i
  have hPW : ‖P * W‖ ≤ C := (norm_mul_le _ _).trans
    (by simpa only [one_mul] using mul_le_mul hP hW (norm_nonneg W) zero_le_one)
  have hv :=
    movingOrderedWait_collisionProjection_hardCount x d F a start i hw
  change ‖(P * W) (V (W (P v)))‖ ≤ _
  calc
    _ ≤ ‖P * W‖ * (‖V‖ * (‖W‖ * ‖P v‖)) := by
      exact ((P * W).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((V.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (W.le_opNorm _) (norm_nonneg _))) (norm_nonneg _))
    _ ≤ C * (‖V‖ * (C * ‖w‖)) := by gcongr
    _ = _ := by ring

private theorem hardCount_weighted_le (c : Constants) (i : ℕ)
    {L : ℝ} (hL : 0 < L) (m : ℕ) (hm : m ≠ 0) {n : ℕ} (k : Shell n) :
    let q := L * c.mass * (scale i) ^ (-(1/3) : ℝ)
    (movingOrderedWait_hardCount (c := c) i).value n k ≤
      (q⁻¹)^m * ((freeTotal (L*c.hbar) k).1)^m := by
  let r := scale i
  let τ := r ^ (-(1/3) : ℝ)
  let q := L*c.mass*τ
  have hr : 0 < r := by unfold r scale; positivity
  have hm₀ := Nat.pos_of_ne_zero hm
  have hmass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hq : 0 < q := mul_pos (mul_pos hL hmass) (Real.rpow_pos_of_pos hr _)
  let E (j : Fin n) := L*c.hbar*‖k j‖
  have hE (j : Fin n) : 0 ≤ E j := mul_nonneg (mul_nonneg hL.le c.quantum.le) (norm_nonneg _)
  have hterm (j : Fin n) : movingOrderedWait_hardWeight (c.hbar/c.mass) r (k j) ≤
      (q⁻¹)^m * E j ^ m := by
    by_cases h : τ ≤ (c.hbar/c.mass)*‖k j‖
    · have hqj : q ≤ E j := by
        dsimp only [q,E]
        have h' : τ*c.mass ≤ c.hbar*‖k j‖ := by
          apply (le_div_iff₀ hmass).mp
          simpa only [div_mul_eq_mul_div] using h
        nlinarith only [mul_le_mul_of_nonneg_left h' hL.le]
      rw [movingOrderedWait_hardWeight, indicator_of_mem (show k j ∈
        {u | r ^ (-(1/3) : ℝ) ≤ c.hbar/c.mass*‖u‖} from h)]
      rw [← mul_pow]
      exact one_le_pow₀ (by
        rw [inv_mul_eq_div, le_div_iff₀ hq, one_mul]
        exact hqj)
    · rw [movingOrderedWait_hardWeight, indicator_of_notMem (show k j ∉
        {u | r ^ (-(1/3) : ℝ) ≤ c.hbar/c.mass*‖u‖} from h)]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hq.le) _) (pow_nonneg (hE j) _)
  have hpow : ∑ j : Fin n, E j ^ m ≤ (∑ j, E j)^m := by
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [pow_succ, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [pow_succ]
    apply mul_le_mul_of_nonneg_right _ (hE j)
    exact pow_le_pow_left₀ (hE j) (Finset.single_le_sum (fun l _ => hE l) hj) _
  change (∑ j, movingOrderedWait_hardWeight (c.hbar/c.mass) r (k j)) ≤
    (q⁻¹)^m * ((freeTotal (L*c.hbar) k).1)^m
  rw [freeTotal_time]
  exact (Finset.sum_le_sum (fun j _ => hterm j)).trans
    (by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hpow (pow_nonneg (inv_nonneg.mpr hq.le) _))

/-- All powers of the scaled free energy bound the unshifted hard count
of an arbitrary fluctuation vector. The gain is the inverse power of
the physical hard threshold in the scaled coordinates. -/
theorem movingOrderedWait_hardCount_graph (S : Sectors x.H) {L : ℝ} (hL : 0 < L)
    (m : ℕ) (hm : m ≠ 0) {v z : x.H.E}
    (hz : Graph ((S.fock (L*c.hbar)).energy.power m) v z) :
    ∃ w, Graph (Spectrum.operator ((movingOrderedWait_hardCount (c := c) i).spectral S)) v w ∧
      ‖w‖ ≤ ((L*c.mass*(scale i)^(-(1/3) : ℝ))⁻¹)^m * ‖z‖ := by
  let h := L*c.hbar
  let q := L*c.mass*(scale i)^(-(1/3) : ℝ)
  let C := (q⁻¹)^m
  have hq : 0 < q := mul_pos (mul_pos hL (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity))) (Real.rpow_pos_of_pos (by unfold scale; positivity) _)
  have hC : 0 ≤ C := pow_nonneg (inv_nonneg.mpr hq.le) _
  let W := movingJointAdditive h (movingOrderedWait_hardWeight (c.hbar/c.mass) (scale i))
    (movingOrderedWait_hardWeight_measurable _ _)
  let b (p : ℝ × ℝ) : ℝ := max 0 (min C (p.2 / (1+p.1)^m))
  let B (p : ℝ × ℝ) : ℂ := b p
  have hb (p : ℝ × ℝ) : 0 ≤ b p ∧ b p ≤ C :=
    ⟨le_max_left _ _, max_le hC (min_le_left _ _)⟩
  have hB : IsBoundedBorel B := by
    refine ⟨(show Measurable b by unfold b; fun_prop).complex_ofReal, C, fun p => ?_⟩
    rw [show B p = (b p : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonneg (hb p).1]
    exact (hb p).2
  let T := (W.spectral S).bounded B
  refine ⟨T z, ?_, (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (boundedNorm _ hB hC fun p => by
      simpa only [B, Complex.norm_real, Real.norm_of_nonneg (hb p).1] using (hb p).2)
    (norm_nonneg _))⟩
  let N := movingOrderedWait_hardCount (c := c) i
  change Graph ((N.spectral S).mult freq) v (T z)
  apply (N.spectral_graph S freqMeas v (T z)).mpr
  intro n
  filter_upwards [W.spectral_bounded S hB n z, (S.energy_graph (powerMeas m) v z).mp hz n]
    with k hT hz'
  rw [show S.wave n (T z) k = _ from hT, hz', smul_smul]
  congr 1
  let e := (freeTotal h k).1
  let u := N.value n k
  have he : 0 ≤ e := by
    dsimp only [e,h]
    rw [freeTotal_time]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg hL.le c.quantum.le) (norm_nonneg (k j))
  have hu : 0 ≤ u := by
    change 0 ≤ ∑ j, movingOrderedWait_hardWeight (c.hbar/c.mass) (scale i) (k j)
    exact Finset.sum_nonneg fun j _ => by
      unfold movingOrderedWait_hardWeight
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hu' : u ≤ C*(1+e)^m := (hardCount_weighted_le c i hL m hm k).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he (by linarith) _) hC)
  have hd : 0 < (1+e)^m := pow_pos (by positivity) _
  change ((max 0 (min C (u/(1+e)^m)) : ℝ) : ℂ) * powerSymbol (m : ℝ) e = (u : ℂ)
  rw [min_eq_right ((div_le_iff₀ hd).mpr hu'), max_eq_right (div_nonneg hu hd.le),
    powerSymbol, Real.rpow_natCast]
  exact_mod_cast div_mul_cancel₀ u hd.ne'

end QG.Scalar.Fields
