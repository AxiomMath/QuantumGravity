import QG.Scalar.Scattering.LowerClock.FieldFamilyCut
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle

/-! Strong decay of a fixed frame cell from the scalar fibre pairings. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical Canonical.CellFrame Canonical.RadialDelay

open private fieldEnergy_family_norm_le from QG.Scalar.Scattering.LowerClock.FieldFamilyCut
open private trialSpatialChart_quasi from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle
open private fibrePhase_norm from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreDispersion

/-- Truncation relative to the fixed test gives an integrable majorant
even on an infinite measure space. -/
private theorem fieldFrame_weighted_norm_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℂ} {g : X → ℂ} (hf : ∀ r, MemLp (f r) 2 μ) (hg : MemLp g 2 μ)
    (hpoint : ∀ᵐ p ∂μ, Tendsto (fun r => f r p) atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ r, (∫ p, ‖f r p‖ ^ 2 ∂μ) ≤ C) :
    Tendsto (fun r => ∫ p, ‖g p‖ * ‖f r p‖ ∂μ) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun r =>
      ha.trans_le (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · intro a ha
    let N := (C + 1) / (a / 2)
    have hN : 0 < N := div_pos (by linarith) (half_pos ha)
    have hsmall : C / N < a / 2 := by
      apply (div_lt_iff₀ hN).mpr
      dsimp [N]
      field_simp
      linarith
    let F (r : ℕ) (p : X) := ‖g p‖ * min ‖f r p‖ (N * ‖g p‖)
    have hF₀ (r : ℕ) (p : X) : 0 ≤ F r p :=
      mul_nonneg (norm_nonneg _) (le_min (norm_nonneg _) (mul_nonneg hN.le (norm_nonneg _)))
    have hFle (r : ℕ) (p : X) : F r p ≤ N * ‖g p‖ ^ 2 := by
      calc
        _ ≤ ‖g p‖ * (N * ‖g p‖) := mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _)
        _ = _ := by ring
    have hFm (r : ℕ) : AEStronglyMeasurable (F r) μ := hg.aestronglyMeasurable.norm.mul
      ((continuous_fst.min continuous_snd).comp_aestronglyMeasurable₂
        (hf r).aestronglyMeasurable.norm (hg.aestronglyMeasurable.norm.const_mul N))
    have hmajor : Integrable (fun p => N * ‖g p‖ ^ 2) μ :=
      (hg.integrable_norm_pow (by decide)).const_mul N
    have hFi (r : ℕ) : Integrable (F r) μ :=
      hmajor.mono' (hFm r) (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (hF₀ r p)]
        exact hFle r p)
    have hlim : Tendsto (fun r => ∫ p, F r p ∂μ) atTop (𝓝 0) := by
      rw [← integral_zero X ℝ (μ := μ)]
      apply tendsto_integral_of_dominated_convergence _ hFm hmajor
      · exact fun r => ae_of_all _ fun p => by
          rw [Real.norm_of_nonneg (hF₀ r p)]
          exact hFle r p
      · filter_upwards [hpoint] with p hp
        have hconst : Tendsto (fun _ : ℕ => N * ‖g p‖) atTop (𝓝 (N * ‖g p‖)) :=
          tendsto_const_nhds
        have hh := (hp.norm.min hconst).const_mul ‖g p‖
        simpa only [F, norm_zero, min_eq_left (mul_nonneg hN.le (norm_nonneg (g p)) : 0 ≤ N * ‖g p‖),
          mul_zero] using hh
    have hcut (r : ℕ) : (∫ p, ‖g p‖ * ‖f r p‖ ∂μ) ≤ (∫ p, F r p ∂μ) + C / N := by
      have hi := (hf r).integrable_norm_pow (by decide)
      calc
        _ ≤ ∫ p, F r p + ‖f r p‖ ^ 2 / N ∂μ := by
          apply integral_mono (hg.norm.integrable_mul (hf r).norm) ((hFi r).add (hi.div_const N))
          intro p
          change ‖g p‖ * ‖f r p‖ ≤ F r p + ‖f r p‖ ^ 2 / N
          by_cases hp : ‖f r p‖ ≤ N * ‖g p‖
          · rw [show F r p = ‖g p‖ * ‖f r p‖ from congrArg (‖g p‖ * ·) (min_eq_left hp)]
            exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hN.le)
          · have hgp : ‖g p‖ ≤ ‖f r p‖ / N := by
              apply (le_div_iff₀ hN).mpr
              rw [mul_comm]
              exact (lt_of_not_ge hp).le
            calc
              _ ≤ (‖f r p‖ / N) * ‖f r p‖ :=
                mul_le_mul_of_nonneg_right hgp (norm_nonneg _)
              _ = ‖f r p‖ ^ 2 / N := by ring
              _ ≤ _ := le_add_of_nonneg_left (hF₀ r p)
        _ = (∫ p, F r p ∂μ) + (∫ p, ‖f r p‖ ^ 2 ∂μ) / N := by
          rw [integral_add (hFi r) (hi.div_const N), integral_div]
        _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right (hbound r) hN.le)
    filter_upwards [(tendsto_order.mp hlim).2 (a / 2) (half_pos ha)] with r hr
    exact (hcut r).trans_lt (by linarith)

variable {c : Constants}

/-- Transfer almost-everywhere fibrewise convergence of a countable wave
sequence to the Cartesian shell, using measurable spin representatives. -/
private theorem fieldFrame_wave_tendsto (x : Realized c) (u : ℕ → x.H.E) (n : ℕ)
    (s : Spins (n+1))
    (h : ∀ᵐ P : Space3 ∂volume, ∀ᵐ q : Shell n ∂volume,
      Tendsto (fun r => fibreWave x (u r) P n q s) atTop (𝓝 0)) :
    ∀ᵐ k : Shell (n+1) ∂volume, Tendsto (fun r => x.F.wave (n+1) (u r) k s) atTop (𝓝 0) := by
  let J := trialSpatialChart c n
  let f (r : ℕ) : Lp ℂ 2 (volume : Measure (Shell (n+1))) :=
    ((x.F.valid (n+1) (u r)).1 s).toLp _
  have hf : ∀ᵐ k : Shell (n+1) ∂volume, ∀ r, f r k = x.F.wave (n+1) (u r) k s :=
    ae_all_iff.mpr fun r => ((x.F.valid (n+1) (u r)).1 s).coeFn_toLp
  have hrep := ae_ae_of_ae_prod ((trialSpatialChart_quasi c n).ae hf)
  have hB : MeasurableSet {z : Space3 × Shell n |
      Tendsto (fun r => f r (J z)) atTop (𝓝 0)} :=
    measurableSet_tendsto_fun
      (fun r => (Lp.stronglyMeasurable (f r)).measurable.comp J.measurable) measurable_const
  have hprod : ∀ᵐ z ∂(volume : Measure Space3).prod (volume : Measure (Shell n)),
      Tendsto (fun r => f r (J z)) atTop (𝓝 0) := by
    apply (ae_prod_iff_ae_ae hB).mpr
    filter_upwards [h, hrep] with P hP hr
    filter_upwards [hP, hr] with q hq hqr
    exact hq.congr fun r => (hqr r).symm
  have hscaled : ∀ᵐ z ∂(trialSpatialMeasure c).prod (volume : Measure (Shell n)),
      Tendsto (fun r => f r (J z)) atTop (𝓝 0) := by
    rw [trialSpatialMeasure, Measure.prod_smul_left]
    exact ae_smul_measure hprod _
  have hs := ((trialSpatialChart_measurePreserving c n).symm J).quasiMeasurePreserving.ae hscaled
  filter_upwards [hs, hf] with k hk hkr
  exact hk.congr fun r => by rw [J.apply_symm_apply, hkr]

private theorem fieldFrame_wave_sq_le (x : Realized c) (n : ℕ) (u : x.H.E) (s : Spins n) :
    (∫ q, ‖x.F.wave n u q s‖ ^ 2) ≤ ‖u‖ ^ 2 := by
  let h (s : Spins n) := ((x.F.valid n u).1 s).integrable_norm_pow (by decide)
  have hsum := fock_sector_diagonal_hasSum x.F u
  calc
    _ ≤ ∫ q, ∑ a, ‖x.F.wave n u q a‖ ^ 2 :=
      integral_mono (h s) (integrable_finsetSum _ fun a _ => h a) (fun q =>
        Finset.single_le_sum (fun a _ => sq_nonneg ‖x.F.wave n u q a‖) (Finset.mem_univ s))
    _ = (sectorInner (x.F.wave n u) (x.F.wave n u)).re := (sectorInner_diag_re _).symm
    _ ≤ _ := hsum.tsum_eq ▸ hsum.summable.le_tsum n
      (fun l _ => sectorInner_diag_nonneg (x.F.wave l u))

set_option maxHeartbeats 1100000 in
theorem fieldFrameCell (x : Realized c) {M : UpperMesh} (A : CellFrame.FibreFrame c M)
    (Q : Op x.H) (hQ : CellFrame.IsProjection Q) (hp : A.projects x Q)
    (j : ℕ) (hc : Commute Q (cellProjection x M j)) {k : ℕ} (e : FieldEnergy c k)
    (v : x.H.E) {t : ℕ → ℝ} (_ht : Tendsto t atTop (cocompact ℝ))
    (ha : ∀ᵐ P : Space3 ∂volume, ∀ z : CellFrame.Fibre,
      (∀ n s, MemLp (fun q => z n q s) 2 volume) →
        Tendsto (fun r => CellFrame.fibreInner z (CellFrame.fibreWave x (e.family x v (t r)) P))
          atTop (𝓝 0)) :
    Tendsto (fun r => cellProjection x M j (Q (e.family x v (t r)))) atTop (𝓝 0) := by
  let w (r : ℕ) := e.family x v (t r)
  let R := cellProjection x M j
  let T := R * Q
  let u (r : ℕ) := T (w r)
  have hR : IsStarProjection R := by
    let D := (fun E : ℝ => E / c.mass) ⁻¹' M.cell j
    have hm : MeasurableSet D := (measurable_id.div_const _ : Measurable (fun E : ℝ => E / c.mass))
      measurableSet_Ico
    change IsStarProjection (x.F.energy.P D)
    refine ⟨?_, x.F.energy.symm D hm⟩
    change x.F.energy.P D * x.F.energy.P D = x.F.energy.P D
    rw [← x.F.energy.inter D D hm hm, inter_self]
  have hT : IsStarProjection T := hR.mul ⟨hQ.2, hQ.1⟩ hc.symm
  have hu (r : ℕ) : ‖u r‖ ≤ ‖v‖ :=
    ((T.le_opNorm (w r)).trans (by
      rw [← one_mul ‖v‖]
      exact mul_le_mul (hT.norm_le) (fieldEnergy_family_norm_le x e v (t r))
        (norm_nonneg _) zero_le_one))
  have hfibre (n : ℕ) (s : Spins (n+1)) : ∀ᵐ P : Space3 ∂volume, ∀ᵐ q : Shell n ∂volume,
      Tendsto (fun r => fibreWave x (u r) P n q s) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr (fun r => hp j (w r)), A.squareIntegrable j, ha]
      with P hP hInt hDecay
    filter_upwards [ae_all_iff.mpr (fun r => hP r n)] with q hq
    have hsum := tendsto_finsetSum Finset.univ (fun a : Fin (A.rank j P) =>
      fun _ => (hDecay (A.column j P a) (hInt a).1).mul_const (A.column j P a n q s))
    have hsum' : Tendsto (fun r => ∑ a : Fin (A.rank j P),
        fibreInner (A.column j P a) (fibreWave x (w r) P) * A.column j P a n q s)
        atTop (𝓝 0) := by
      simpa only [zero_mul, Finset.sum_const_zero] using hsum
    exact hsum'.congr fun r => (hq r s).symm
  have hpoint (s : Spins k) : ∀ᵐ q : Shell k ∂volume,
      Tendsto (fun r => x.F.wave k (u r) q s) atTop (𝓝 0) := by
    cases k with
    | zero => exact (by have h₁ := e.two; have h₂ := e.split; omega : False).elim
    | succ n => exact fieldFrame_wave_tendsto x u n s (hfibre n s)
  have hlim (s : Spins k) : Tendsto (fun r => ∫ q : Shell k,
      ‖x.F.wave k v q s‖ * ‖x.F.wave k (u r) q s‖) atTop (𝓝 0) :=
    fieldFrame_weighted_norm_tendsto (fun r => (x.F.valid k (u r)).1 s)
      ((x.F.valid k v).1 s) (hpoint s) (sq_nonneg ‖v‖) (fun r =>
        (fieldFrame_wave_sq_le x k (u r) s).trans
          (pow_le_pow_left₀ (norm_nonneg _) (hu r) 2))
  have hpair (r : ℕ) :
      ⟪u r,w r⟫_ℂ = sectorInner (x.F.wave k (u r)) (x.F.wave k (w r)) := by
    rw [← (x.F.inner (u r) (w r)).tsum_eq, tsum_eq_single k]
    intro l hl
    rw [Boson.sectorInner_congr EventuallyEq.rfl (e.other x v (t r) hl)]
    simp [sectorInner]
  have hdiag (r : ℕ) : ⟪u r,u r⟫_ℂ = ⟪u r,w r⟫_ℂ := by
    have hid : T (T (w r)) = T (w r) := congrArg (fun S : Op x.H => S (w r)) hT.isIdempotentElem.eq
    have hself : T.adjoint = T := hT.isSelfAdjoint
    change ⟪T (w r), T (w r)⟫_ℂ = ⟪T (w r), w r⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left, hself, hid]
  have hsq (r : ℕ) : ‖u r‖ ^ 2 ≤ ∑ s : Spins k, ∫ q : Shell k,
      ‖x.F.wave k v q s‖ * ‖x.F.wave k (u r) q s‖ := by
    have hnorm : ‖⟪u r,u r⟫_ℂ‖ = ‖u r‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [← hnorm, hdiag, hpair, sectorInner, integral_finsetSum]
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
      filter_upwards [(fieldSectorPhase_wave x e.measurable e.symm (t r) v).1] with q hq
      change x.F.wave k (w r) q = _ at hq
      rw [norm_mul, RCLike.norm_conj, hq, Pi.smul_apply, norm_smul, fibrePhase_norm, one_mul,
        mul_comm]
    · exact fun s _ => ((x.F.valid k (u r)).1 s).star.integrable_mul ((x.F.valid k (w r)).1 s)
  have hsum : Tendsto (fun r => ∑ s : Spins k, ∫ q : Shell k,
      ‖x.F.wave k v q s‖ * ‖x.F.wave k (u r) q s‖) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun s _ => hlim s)
  have hnorm : Tendsto (fun r => ‖u r‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => sq_nonneg _) hsq
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  change Tendsto (fun r => ‖u r‖) atTop (𝓝 0)
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hnorm.sqrt

end QG.Scalar.Scattering
