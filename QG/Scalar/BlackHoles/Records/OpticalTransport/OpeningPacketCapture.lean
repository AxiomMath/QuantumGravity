import QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningWindowLeakage
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningColumnComparison

/-! Quantitative aperture capture in the exact basis of the installed
opening, followed by normalization of the original active packet. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven QG.Canonical.RelayBank

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {H : Harmonics} {u : t.Port} {q y δ : ℝ}
local notation "WaveL2" => (ℝ →₂[volume] ℂ)

open private window_congr_ae from QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningWindowBasis
open private thresholdProjection_error from QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureProjectionError
open private positiveBandSubmodule from QG.Scalar.BlackHoles.Records.OpticalTransport.Optics

private theorem radialLp_sum {ι : Type*} (s : Finset ι) (v : ι → Wave) (hv : ∀ i, positiveBand (v i))
    (h : positiveBand (∑ i ∈ s, v i)) : radialLp h = ∑ i ∈ s, radialLp (hv i) := by
  apply Lp.ext
  exact (radialLp_ae h).trans (((Lp.coeFn_finsetSum _ _).trans
    (eventuallyEq_sum fun i _ => radialLp_ae (hv i))).symm)

private theorem radialLp_smul (z : ℂ) {f : Wave} (hf : positiveBand f)
    (h : positiveBand (z • f)) : radialLp h = z • radialLp hf :=
  Lp.ext ((radialLp_ae h).trans (((Lp.coeFn_smul z _).trans ((radialLp_ae hf).const_smul z)).symm))

private def openingBasisLp (A : Opening x H L u q y δ) (j : Fin A.n) : WaveL2 :=
  radialLp (A.unit j j).1

private theorem openingBasis_orthonormal (A : Opening x H L u q y δ) :
    Orthonormal ℂ (openingBasisLp A) := by
  constructor
  · intro j
    have h := (radialLp_inner (A.unit j j).1 (A.unit j j).1).trans (A.unit j j).2
    have hone : (if j = j then (1 : ℂ) else 0) = 1 := ite_eq_left rfl
    have hh := congrArg Complex.re (h.trans hone)
    change Complex.re ⟪openingBasisLp A j, openingBasisLp A j⟫_ℂ = (1 : ℂ).re at hh
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.one_re] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hh.trans (one_pow 2).symm)
  · intro i j h
    change ⟪radialLp (A.unit i i).1, radialLp (A.unit j j).1⟫_ℂ = 0
    have hg := (radialLp_inner (A.unit i i).1 (A.unit j j).1).trans (A.unit i j).2
    rwa [ite_eq_right h] at hg

private def openingProjection (A : Opening x H L u q y δ) : WaveL2 →L[ℂ] WaveL2 :=
  let V := Submodule.span ℂ (range (openingBasisLp A))
  letI : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (finite_range _)
  V.starProjection

private theorem openingProjection_apply (A : Opening x H L u q y δ) (v : WaveL2) :
    openingProjection A v = ∑ j, ⟪openingBasisLp A j,v⟫_ℂ • openingBasisLp A j := by
  let e := openingBasisLp A
  let V := Submodule.span ℂ (range e)
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (finite_range e)
  have he := openingBasis_orthonormal A
  change V.starProjection v = _
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact V.sum_mem fun j _ => V.smul_mem _ (Submodule.subset_span (mem_range_self j))
  · rw [Submodule.mem_orthogonal]
    intro w hw
    refine Submodule.span_induction
      (p := fun b _ => ⟪b, v - ∑ j, ⟪e j,v⟫_ℂ • e j⟫_ℂ = 0) ?_ (by simp) ?_ ?_ hw
    · rintro _ ⟨j, rfl⟩
      rw [inner_sub_right, sub_eq_zero, inner_sum]
      symm
      rw [Finset.sum_eq_single j]
      · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he.1 j]
        simp
      · intro j' _ hj'
        rw [inner_smul_right, he.2 hj'.symm, mul_zero]
      · simp
    · intro a b _ _ ha hb
      rw [inner_add_left, ha, hb, add_zero]
    · intro a b _ hb
      rw [inner_smul_left, hb, mul_zero]

/-- The finite radial basis stored in an opening captures the loaded
packet with defect controlled by the same sharp return operator. -/
theorem openingProjection_error (A : Opening x H L u q y δ) (hR : 0 < R)
    (hy : y ∈ Icc (1 : ℝ) 4) (v : WaveL2) :
    ‖v - openingProjection A v‖ ≤ 2 * ‖v - openingWindowOperator L y v‖ := by
  let e := openingBasisLp A
  let V := Submodule.span ℂ (range e)
  have hEigen (j : Fin A.n) : ∃ r : ℝ, openingWindowOperator L y (e j) = (r : ℂ) • e j := by
    obtain ⟨r, _, hr⟩ := A.eigen j
    refine ⟨r, Lp.ext ?_⟩
    have hA := openingWindowOperator_apply_ae L hR hy (e j)
    have hb : (e j : Wave) =ᵐ[volume] A.basis j := radialLp_ae (A.unit j j).1
    rw [window_congr_ae L y hb] at hA
    rw [← algebraMap_smul ℂ r] at hr
    exact hA.trans (hr.trans (((Lp.coeFn_smul (r : ℂ) (e j)).trans (hb.const_smul _)).symm))
  have hFull (w : WaveL2) (r : ℝ) (hr : (1 : ℝ) / 2 ≤ r)
      (hw : openingWindowOperator L y w = (r : ℂ) • w) : w ∈ V := by
    by_cases hr₁ : r ≤ 1
    · have hA := (openingWindowOperator_apply_ae L hR hy w).symm
      rw [hw] at hA
      have hW := hA.trans (Lp.coeFn_smul (r : ℂ) w)
      change QG.Canonical.RelayBank.window L y w =ᵐ[volume] (algebraMap ℝ ℂ r) • (w : Wave) at hW
      rw [algebraMap_smul ℂ r] at hW
      obtain ⟨g, hg, hg'⟩ := A.full w (Lp.memLp w) r ⟨hr, hr₁⟩ hW
      let hgb : positiveBand g := by
        have hb : Submodule.span ℂ (range A.basis) ≤ positiveBandSubmodule :=
          Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact (A.unit j j).1)
        exact hb hg
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hg
      have hEq : radialLp hgb = w := Lp.ext ((radialLp_ae hgb).trans hg'.symm)
      have hm : radialLp hgb = ∑ j, c j • e j := by
        have hBand (i : Fin A.n) : positiveBand (c i • A.basis i) :=
          positiveBandSubmodule.smul_mem _ (A.unit i i).1
        have hb : positiveBand (∑ j, c j • A.basis j) := positiveBandSubmodule.sum_mem fun i _ => hBand i
        have he : g =ᵐ[volume] (∑ j, c j • A.basis j) :=
          ae_of_all _ fun k => congrFun hc.symm k
        have hr : radialLp hgb = radialLp hb :=
          Lp.ext ((radialLp_ae hgb).trans (he.trans (radialLp_ae hb).symm))
        rw [hr, radialLp_sum Finset.univ _ hBand hb]
        exact Finset.sum_congr rfl fun i _ => radialLp_smul _ (A.unit i i).1 (hBand i)
      rw [← hEq, hm]
      exact V.sum_mem fun i _ => V.smul_mem _ (Submodule.subset_span (mem_range_self i))
    · have hrPos : 0 < r := (by norm_num : (0 : ℝ) < 1 / 2) |>.trans_le hr
      by_cases hzero : w = 0
      · simpa only [hzero] using V.zero_mem
      · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hzero
        let w' := ((‖w‖⁻¹ : ℝ) : ℂ) • w
        have hunit : ‖w'‖ = 1 := by
          dsimp only [w']
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn]
        have hEigen' : openingWindowOperator L y w' = (r : ℂ) • w' := by
          change openingWindowOperator L y (((‖w‖⁻¹ : ℝ) : ℂ) • w) =
            (r : ℂ) • (((‖w‖⁻¹ : ℝ) : ℂ) • w)
          rw [ContinuousLinearMap.map_smul, hw, smul_comm]
        exact False.elim (hr₁ (openingWindow_eigenvalue_le_one L hR hy hrPos hunit hEigen'))
  have h := thresholdProjection_error (openingWindowOperator_compact L y)
    (openingWindowOperator_positive L y) e hEigen (by norm_num : (0 : ℝ) < 1 / 2) hFull v
  change ‖v - apertureSpanProjection e v‖ ≤ _
  linarith

/-- The normalized compact axis is controlled by the input mismatch and
the sharp-window defect of the unit comparison wave. -/
theorem openingRadialWave_sub_le (A : Opening x H L u q y δ) (hR : 0 < R)
    (hy : y ∈ Icc (1 : ℝ) 4) {f : Wave} (hf : unitWave f) (a : ℝ) (ha : 0 < a)
    (hunit : unitWave (openingRadialWave A a)) :
    let hp : positiveBand (projected L u q) := (L.light.unit _ 0).2
    ‖radialLp hunit.1 - radialLp hf.1‖ ≤
      2 * ‖radialLp hp - radialLp hf.1‖ +
      4 * ‖radialLp hf.1 - openingWindowOperator L y (radialLp hf.1)‖ := by
  dsimp only
  let hp : positiveBand (projected L u q) := (L.light.unit _ 0).2
  let v := radialLp hp
  let w := radialLp hf.1
  let p := openingProjection A v
  let z := radialLp hunit.1
  have hz : z = (a : ℂ) • p := by
    rw [show p = _ from openingProjection_apply A v]
    have hb (i : Fin A.n) : positiveBand (waveGram (A.basis i) (projected L u q) • A.basis i) :=
      positiveBandSubmodule.smul_mem _ (A.unit i i).1
    have hsum : positiveBand (∑ i, waveGram (A.basis i) (projected L u q) • A.basis i) :=
      positiveBandSubmodule.sum_mem fun i _ => hb i
    have hs : openingRadialWave A a =
        (a : ℂ) • ∑ i, waveGram (A.basis i) (projected L u q) • A.basis i :=
      (algebraMap_smul ℂ a _).symm
    have hband : positiveBand ((a : ℂ) • ∑ i, waveGram (A.basis i) (projected L u q) • A.basis i) :=
      hs ▸ hunit.1
    have hae : openingRadialWave A a =ᵐ[volume]
        (a : ℂ) • ∑ i, waveGram (A.basis i) (projected L u q) • A.basis i :=
      ae_of_all _ fun k => congrFun hs k
    have hrepr : z = radialLp hband :=
      Lp.ext ((radialLp_ae hunit.1).trans (hae.trans (radialLp_ae hband).symm))
    have h' : z = (a : ℂ) • radialLp hsum := hrepr.trans (radialLp_smul _ hsum hband)
    rw [h', radialLp_sum Finset.univ _ hb hsum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [radialLp_smul _ (A.unit i i).1 (hb i)]
    congr 1
    exact (radialLp_inner _ hp).symm
  have hnorm {g : Wave} (hg : unitWave g) : ‖radialLp hg.1‖ = 1 := by
    have hi := congrArg Complex.re ((radialLp_inner hg.1 hg.1).trans hg.2)
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.one_re] at hi
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hi.trans (one_pow 2).symm)
  have hnz : ‖z‖ = 1 := hnorm hunit
  have hnw : ‖w‖ = 1 := hnorm hf
  have han : a * ‖p‖ = 1 := by
    rw [hz, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le] at hnz
    exact hnz
  have hzp : ‖z - p‖ = |‖p‖ - 1| := by
    have hsub : (a : ℂ) • p - p = ((a : ℂ) - 1) • p := by rw [sub_smul, one_smul]
    rw [hz, hsub, norm_smul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    calc
      |a - 1| * ‖p‖ = |(a - 1) * ‖p‖| := by rw [abs_mul, abs_of_nonneg (norm_nonneg p)]
      _ = |‖p‖ - 1| := by rw [sub_mul, one_mul, han, abs_sub_comm]
  have hnear : |‖p‖ - 1| ≤ ‖p - w‖ := by
    rw [← hnw, abs_le]
    constructor
    · have h := norm_sub_norm_le w p
      rw [norm_sub_rev] at h
      linarith
    · exact norm_sub_norm_le p w
  have hpart : ‖p - openingProjection A w‖ ≤ ‖v - w‖ := by
    change ‖openingProjection A v - openingProjection A w‖ ≤ _
    rw [← map_sub]
    let V := Submodule.span ℂ (range (openingBasisLp A))
    let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (finite_range _)
    exact V.norm_starProjection_apply_le _
  have hdist : ‖p - w‖ ≤ ‖v - w‖ + 2 * ‖w - openingWindowOperator L y w‖ := by
    have hb := openingProjection_error A hR hy w
    rw [norm_sub_rev] at hb
    exact (norm_sub_le_norm_sub_add_norm_sub p (openingProjection A w) w).trans (add_le_add hpart hb)
  calc
    ‖z - w‖ ≤ ‖z - p‖ + ‖p - w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * ‖p - w‖ := by
      rw [hzp]
      linarith
    _ ≤ _ := by linarith

/-- Compare all occupations through the same installed opening and the
same vacuum spectator. The radial errors pay only once per occupied leg. -/
theorem compactOpening_column_error_of_tails (A : Opening x H L u q y δ) (hR : 0 < R)
    (hy : y ∈ Icc (1 : ℝ) 4) {f : Wave} (hf : unitWave f) {e σ : ℝ}
    (hin : ‖radialLp (show positiveBand (projected L u q) from (L.light.unit _ 0).2) -
      radialLp hf.1‖ ≤ e) (hσ : 0 ≤ σ)
    (htail : let g := fun k => (L.slit.η k : ℂ) * f k
      (∫ k, (‖f k‖ ^ 2 - ‖g k‖ ^ 2)) +
        ∫ z in (openingDistanceWindow d R y)ᶜ, ‖Bplus g z‖ ^ 2 ≤ σ ^ 2) :
    ∃ v₀ : A.frame.rem.E, A.frame.V 0 v₀ = A.control.put x.F.o ∧ ‖v₀‖ = ‖x.F.o‖ ∧
      ∀ n, ∃ v, nWave x H (t.lineAt u) f n v ∧
        ‖A.frame.V (axisOccupation A.active n) v₀ - v‖ ≤
          δ * (Real.sqrt ((1 + (n : ℝ)) ^ 3) * ‖v₀‖) + (n : ℝ) * (2 * e + 4 * σ) := by
  have hs := (openingWindow_defect_sq_le L hR hy hf.1).trans htail
  have hdef : ‖radialLp hf.1 - openingWindowOperator L y (radialLp hf.1)‖ ≤ σ :=
    (sq_le_sq₀ (norm_nonneg _) hσ).mp hs
  obtain ⟨a, ha, haunit, v₀, hv₀, hn, hcol⟩ := compactOpening_activeCompare A
  have h := openingRadialWave_sub_le A hR hy hf a ha haunit
  dsimp only at h
  have hrad : ‖radialLp haunit.1 - radialLp hf.1‖ ≤ 2 * e + 4 * σ := by linarith
  refine ⟨v₀, hv₀, hn, fun n => ?_⟩
  obtain ⟨v, hv, hb⟩ := hcol hf n
  exact ⟨v, hv, hb.trans (add_le_add_right (mul_le_mul_of_nonneg_left hrad (Nat.cast_nonneg n)) _)⟩

end QG.Scalar.Records
