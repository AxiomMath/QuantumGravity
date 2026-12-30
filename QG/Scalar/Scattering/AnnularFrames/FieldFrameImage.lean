import QG.Scalar.Scattering.UpperClock.TrialRows.FieldFramePhase
import QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceDecay
import QG.Scalar.Scattering.Reserves.PhysicalFibrePositiveActions

/-! Finite-rank frame decay after a spatially decomposable operator. -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace QG.Scalar.Binding
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical CellFrame RadialDelay
open BindingSourceBundle (InternalFibre MomentumBundle)
open private trialBundleLift_local trialPositiveRestrict_commutes
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreResolution
open private charge_count_commutes from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialBundleCuts
open private toPhysicalMomentum toPhysicalMomentum_positive
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceFinite
open private toPhysicalMomentum_wave momentumBundle_norm_sq
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceDecay
open private internalInner_trialNormalization
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalActiveFrame
open private hilbertColumn hilbertColumn_ae internalInner_eq hilbertColumn_sum_ae
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalColumnSource
open private mem_trialPositive_iff_wave_zero
  from QG.Scalar.Scattering.Reserves.PhysicalFibrePositiveActions
open private upperCell_wave from QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceProjection
open private trialNormalization trialSpatialChart_quasi
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle
open private fibrePhase_norm from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreDispersion

set_option backward.isDefEq.respectTransparency false

variable {c : Constants}

private theorem fieldFrameImage_cell_positive (x : Realized c) (M : UpperMesh) (j : ℕ)
    (u : x.H.E) : cellProjection x M j u ∈ trialPositive x := by
  apply (mem_trialPositive_iff_wave_zero x _).mpr
  have hEdge : 0 < M.edge j := by
    have h := M.ordered.monotone (Nat.zero_le j)
    rw [M.first] at h
    exact M.low.trans_le h
  filter_upwards [upperCell_wave (M := M) j 0 u] with q hq
  have hE : energy c q = 0 := by
    rw [energy, Boson.freeTotal_time, Finset.univ_eq_empty, Finset.sum_empty, zero_div]
  have hn : energy c q ∉ M.cell j := by
    rw [hE]
    exact fun h => hEdge.not_ge h.1
  rwa [ite_eq_right hn] at hq

private theorem fieldFrameImage_family_positive (x : Realized c) {k : ℕ} (e : FieldEnergy c k)
    (v : x.H.E) (t : ℝ) : e.family x v t ∈ trialPositive x :=
  (mem_trialPositive_iff_wave_zero x _).mpr (e.other x v t
    (Nat.ne_of_lt ((Nat.zero_le e.g).trans_lt e.split)))

private theorem fieldFrameImage_input_norm (x : Realized c) {k : ℕ} (e : FieldEnergy c k)
    (v : x.H.E) (t : ℝ) :
    ∀ᵐ P : Space3 ∂volume,
      ‖toPhysicalMomentum x (e.family x v t) P‖ ≤ ‖toPhysicalMomentum x v P‖ := by
  let u := e.family x v t
  have hraw (n : ℕ) : ∀ᵐ P : Space3 ∂volume, ∀ᵐ q : Shell n ∂volume, ∀ s,
      ‖fibreWave x u P n q s‖ ≤ ‖fibreWave x v P n q s‖ := by
    by_cases hn : n+1 = k
    · subst k
      have h := Measure.ae_ae_of_ae_prod ((trialSpatialChart_quasi c n).ae
        (fieldSectorPhase_wave x e.measurable e.symm t v).1)
      filter_upwards [h] with P hP
      filter_upwards [hP] with q hq
      intro s
      change fibreWave x u P n q =
        cis (-(t / c.hbar) * e.value (atSpatial c P q)) • fibreWave x v P n q at hq
      rw [hq, Pi.smul_apply, norm_smul, fibrePhase_norm, one_mul]
    · have h := Measure.ae_ae_of_ae_prod ((trialSpatialChart_quasi c n).ae (e.other x v t hn))
      filter_upwards [h] with P hP
      filter_upwards [hP] with q hq
      intro s
      change fibreWave x u P n q = 0 at hq
      rw [hq, Pi.zero_apply, norm_zero]
      exact norm_nonneg _
  filter_upwards [ae_all_iff.mpr hraw,
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (toPhysicalMomentum_wave u n)),
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (toPhysicalMomentum_wave v n))]
    with P hP hu hv
  apply lp.norm_mono (by norm_num)
  intro n
  apply lp.norm_mono (by norm_num)
  intro s
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hP n, hu n s, hv n s] with q hq h₁ h₂
  rw [h₁, h₂, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hq s) (norm_nonneg _)

private theorem fieldFrameImage_norm_sum_le {ι : Type*} [Fintype ι] {b : ι → InternalFibre}
    (hb : Orthonormal ℂ b) (u : InternalFibre) :
    ‖∑ a, ⟪b a, u⟫_ℂ • b a‖ ≤ ‖u‖ := by
  apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
  simp only [← pow_two]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hb.inner_sum]
  simpa only [map_sum, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re] using
    (hb.sum_inner_products_le (s := Finset.univ) u)

set_option maxHeartbeats 1800000 in
/-- Each fixed cell of the frame sends a spatially decomposable image of a
positive split phase to zero strongly at both time ends. -/
theorem fieldFrameImage {x : Realized c} {M : UpperMesh} (A : CellFrame.FibreFrame c M)
    (Q : Op x.H) (_hQ : CellFrame.IsProjection Q) (hp : A.projects x Q)
    (j : ℕ) (_hc : Commute Q (cellProjection x M j)) (T : Op x.H)
    (hT : Commute T (x.F.number.P {(0:ℝ)}))
    (hsp : ∀ B : Set Space3, MeasurableSet B → Commute T (x.F.charge.P (Prod.snd ⁻¹' B)))
    {k : ℕ} (e : FieldEnergy c k) (v : x.H.E) :
    Tendsto (fun t => cellProjection x M j (Q (T (e.family x v t)))) (cocompact ℝ) (𝓝 0) := by
  let : SeparableSpace InternalFibre := BindingSourceBasis.internalSeparable
  let : MeasurableSpace InternalFibre := borel InternalFibre
  let : BorelSpace InternalFibre := ⟨rfl⟩
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  let R := trialPositiveRestrict x T hT
  let L := trialBundleLift x R
  have hL (B : Set Space3) (hB : MeasurableSet B) :
      Commute R (trialMomentumCut x B hB) := by
    apply trialPositiveRestrict_commutes
    exact hsp B hB
  obtain ⟨D, hDnorm, _, hD⟩ :=
    exists_momentum_disintegration L (trialBundleLift_local x R hL)
  apply tendsto_iff_seq_tendsto.mpr
  intro t ht
  let w (r : ℕ) := e.family x v (t r)
  let u (r : ℕ) := T (w r)
  let y (r : ℕ) := cellProjection x M j (Q (u r))
  let W (r : ℕ) := toPhysicalMomentum x (w r)
  let U (r : ℕ) := toPhysicalMomentum x (u r)
  let Y (r : ℕ) := toPhysicalMomentum x (y r)
  let V := toPhysicalMomentum x v
  have hU (r : ℕ) : ∀ᵐ P : Space3 ∂volume, U r P = D P (W r P) := by
    let z : trialPositive x := ⟨w r, fieldFrameImage_family_positive x e v (t r)⟩
    have hW : W r = trialPositiveBundle x z := toPhysicalMomentum_positive z
    have he : L (W r) = U r := by
      rw [hW, trialBundleLift_apply]
      exact (toPhysicalMomentum_positive (R z)).symm
    filter_upwards [hD (W r)] with P hP
    change L (W r) P = D P (W r P) at hP
    rwa [he] at hP
  have hcoeff (r : ℕ) (n : ℕ) (s : Spins (n+1)) : ∀ᵐ P : Space3 ∂volume,
      (W r P n s =ᵐ[volume] fun q =>
        (trialNormalization c : ℂ) * fibreWave x (w r) P n q s) ∧
      (U r P n s =ᵐ[volume] fun q =>
        (trialNormalization c : ℂ) * fibreWave x (u r) P n q s) ∧
      (Y r P n s =ᵐ[volume] fun q =>
        (trialNormalization c : ℂ) * fibreWave x (y r) P n q s) :=
    (toPhysicalMomentum_wave (w r) n s).and
      ((toPhysicalMomentum_wave (u r) n s).and (toPhysicalMomentum_wave (y r) n s))
  have hpoint : ∀ᵐ P : Space3 ∂volume,
      Tendsto (fun r => Y r P) atTop (𝓝 0) ∧ ∀ r, ‖Y r P‖ ≤ ‖L‖ * ‖V P‖ := by
    filter_upwards [ae_all_iff.mpr hU, ae_all_iff.mpr (fun r => hp j (u r)),
      A.squareIntegrable j, A.orthonormal j, fieldFramePhase x e v ht,
      ae_all_iff.mpr (fun r => ae_all_iff.mpr (fun n => ae_all_iff.mpr (hcoeff r n))),
      ae_all_iff.mpr (fun r => fieldFrameImage_input_norm x e v (t r))]
      with P hDP hproj hInt hOrth hWeak hRep hmajor
    let b (a : Fin (A.rank j P)) := hilbertColumn (A.column j P a) (hInt a)
    have hb (a : Fin (A.rank j P)) (n : ℕ) (s : Spins (n+1)) :
        b a n s =ᵐ[volume] fun q => A.column j P a n q s :=
      hilbertColumn_ae _ _ n s
    have hbOrth : Orthonormal ℂ b := by
      apply orthonormal_iff_ite.mpr
      intro a a'
      rw [internalInner_eq (b a) (b a') _ _ (hb a) (hb a')]
      exact hOrth a a'
    have hsum (r : ℕ) : Y r P = ∑ a, ⟪b a, U r P⟫_ℂ • b a := by
      apply lp.ext
      funext n
      apply lp.ext
      funext s
      apply Lp.ext
      have ha (a : Fin (A.rank j P)) : ⟪b a, U r P⟫_ℂ =
          (trialNormalization c : ℂ) * fibreInner (A.column j P a) (fibreWave x (u r) P) :=
        internalInner_trialNormalization _ _ _ _ (hb a) (fun m s' => (hRep r m s').2.1)
      filter_upwards [(hRep r n s).2.2, hproj r n, ae_all_iff.mpr (fun a => hb a n s),
        hilbertColumn_sum_ae b (fun a => ⟪b a, U r P⟫_ℂ) n s] with q hy hq hCol hSum
      change Y r P n s q = _
      rw [hy, hSum]
      change (trialNormalization c : ℂ) * fibreWave x (cellProjection x M j (Q (u r))) P n q s = _
      rw [hq s, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [ha a, hCol a, mul_assoc]
    constructor
    · have hdec (a : Fin (A.rank j P)) :
          Tendsto (fun r => ⟪b a, U r P⟫_ℂ) atTop (𝓝 0) := by
        let b' := (D P).adjoint (b a)
        let z : CellFrame.Fibre := fun n q s => b' n s q
        have hd := (hWeak z (fun n s => Lp.memLp (b' n s))).const_mul (trialNormalization c : ℂ)
        rw [mul_zero] at hd
        refine hd.congr fun r => ?_
        rw [hDP r, ← ContinuousLinearMap.adjoint_inner_left]
        exact (internalInner_trialNormalization b' (W r P) z (fibreWave x (w r) P)
          (fun _ _ => EventuallyEq.rfl) (fun n s => (hRep r n s).1)).symm
      simpa only [hsum, zero_smul, Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ (fun a _ => (hdec a).smul
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => b a) atTop (𝓝 (b a))))
    · intro r
      rw [hsum]
      exact (fieldFrameImage_norm_sum_le hbOrth _).trans (by
        rw [hDP r]
        exact ((D P).le_opNorm _).trans (mul_le_mul (hDnorm P) (hmajor r)
          (norm_nonneg _) (norm_nonneg _)))
  have hInt : Integrable (fun P => (‖L‖ * ‖V P‖) ^ 2) volume := by
    simp only [mul_pow]
    exact ((Lp.memLp V).integrable_norm_pow (by norm_num)).const_mul _
  have hbound (r : ℕ) : ∀ᵐ P : Space3 ∂volume, ‖‖Y r P‖ ^ 2‖ ≤ (‖L‖ * ‖V P‖) ^ 2 := by
    filter_upwards [hpoint] with P hP
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hP.2 r) 2
  have hzero : ∀ᵐ P : Space3 ∂volume, Tendsto (fun r => ‖Y r P‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [hpoint] with P hP
    simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hP.1.norm.pow 2
  have hlim := tendsto_integral_of_dominated_convergence _
    (fun r => (Lp.aestronglyMeasurable (Y r)).norm.pow 2) hInt hbound hzero
  have hY : Tendsto (fun r => ‖Y r‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simp_rw [momentumBundle_norm_sq]
    simpa only [Pi.pow_apply, integral_zero] using hlim
  have hnorm (r : ℕ) : ‖Y r‖ = ‖y r‖ := by
    let z : trialPositive x := ⟨y r, fieldFrameImage_cell_positive x M j (Q (u r))⟩
    change ‖toPhysicalMomentum x z.val‖ = ‖z.val‖
    rw [toPhysicalMomentum_positive z, (trialPositiveBundle x).norm_map]
    rfl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  change Tendsto (fun r => ‖y r‖) atTop (𝓝 0)
  simpa only [Real.sqrt_sq (norm_nonneg _), hnorm, Real.sqrt_zero] using hY.sqrt

end QG.Scalar.Scattering
