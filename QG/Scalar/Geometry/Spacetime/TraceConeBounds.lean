import QG.Scalar.Geometry.Spacetime.CausalPiecePushup
import QG.Scalar.Geometry.Spacetime.ClosedCausalPushup

/-! Metric variation on compact vertical tubes and closed causal composition
for waits with a uniform vertical cone margin. -/

noncomputable section
open Filter Set Metric Matrix
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment Gauge

private theorem metricPair_time_shift_bound {g : Metric4} {q p : Four} {K s C : ℝ}
    (hK : 0 ≤ K) (hEntry : ∀ i j, |g q i j - g p i j| ≤ K * |s|)
    {u : Space3} (hu : ‖u‖ ≤ C) :
    metricPair (g q) (1,u) (1,u) ≤ metricPair (g p) (1,u) (1,u) + (16*K*(max 1 C)^2) * |s| := by
  let B := max 1 C
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hCoord (i : Index) : |at4 (1,u) i| ≤ B := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change |(1 : ℝ)| ≤ B
      rw [abs_one]
      exact le_max_left _ _
    · change |u j| ≤ B
      exact (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u j : |u j| ≤ ‖u‖).trans
        (hu.trans (le_max_right _ _))
  have hterm (i j : Index) : (g q i j - g p i j) * at4 (1,u) i * at4 (1,u) j ≤ K * |s| * B * B := by
    calc
      _ ≤ |(g q i j - g p i j) * at4 (1,u) i * at4 (1,u) j| := le_abs_self _
      _ ≤ _ := by
        simp only [abs_mul]
        exact mul_le_mul (mul_le_mul (hEntry i j) (hCoord i) (abs_nonneg _) (mul_nonneg hK (abs_nonneg _)))
          (hCoord j) (abs_nonneg _) (mul_nonneg (mul_nonneg hK (abs_nonneg _)) hB)
  have hsum : metricPair (g q) (1,u) (1,u) - metricPair (g p) (1,u) (1,u) ≤ (16*K*B^2) * |s| := by
    unfold metricPair
    simp only [← Finset.sum_sub_distrib, ← sub_mul]
    have h := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset Index)) =>
      Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset Index)) => hterm i j
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h
    convert h using 1
    ring
  linarith only [hsum]

private theorem trace_metric_entries_lipschitz {c : Constants} {A : Wait} (hS : SolvedWait c A)
    {f : ℝ → Four} (hf : Continuous f) (hTimes : ∀ t ∈ Icc (0 : ℝ) 1, (f t).1 ∈ A.times) :
    ∃ ρ > 0, ∃ K ≥ 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ d ∈ Icc (-ρ) ρ,
      (f t + d • ((1,0) : Four)).1 ∈ A.times ∧
        ∀ i j, |A.metric (f t + d • ((1,0) : Four)) i j - A.metric (f t) i j| ≤ K * |d| := by
  have hTube : ∀ᶠ d : ℝ in 𝓝 0, ∀ t ∈ Icc (0 : ℝ) 1, (f t + d • ((1,0) : Four)).1 ∈ A.times := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hCont : Continuous (fun z : ℝ × ℝ => (f z.2 + z.1 • ((1,0) : Four)).1) :=
      ((hf.comp continuous_snd).add (continuous_fst.smul continuous_const)).fst
    exact hCont.continuousAt.tendsto.eventually (hS.times_open.mem_nhds (by simpa using hTimes t ht))
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff.mp hTube
  let ρ := r/2
  have hρ : 0 < ρ := half_pos hr
  let P : ℝ × ℝ → Four := fun z => f z.1 + z.2 • ((1,0) : Four)
  let T : Set Four := P '' (Icc (0 : ℝ) 1 ×ˢ Icc (-ρ) ρ)
  have hT : IsCompact T := (isCompact_Icc.prod isCompact_Icc).image
    ((hf.comp continuous_fst).add (continuous_snd.smul continuous_const))
  have hInside {t d : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (-ρ) ρ) : (P (t,d)).1 ∈ A.times := by
    have hdBall : dist d 0 < r := by
      rw [dist_zero_right,Real.norm_eq_abs]
      exact (abs_le.mpr hd).trans_lt (half_lt_self hr)
    exact hBall hdBall t ht
  have hStrip : T ⊆ A.times ×ˢ univ := by
    rintro p ⟨⟨t,d⟩,⟨ht,hd⟩,rfl⟩
    exact ⟨hInside ht hd,mem_univ _⟩
  have hMetricDiff {p : Four} (hp : p ∈ T) (i j : Index) :
      ContDiffAt ℝ 1 (fun q => A.metric q i j) p :=
    ((hS.metric_smooth i j).of_le (by simp)).contDiffAt
      ((hS.times_open.prod isOpen_univ).mem_nhds (hStrip hp))
  have hCont (i j : Index) : ContinuousOn (fun p => d4 (fun q => A.metric q i j) 0 p) T := by
    intro p hp
    exact (((hMetricDiff hp i j).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  choose B hB using fun i j => hT.exists_bound_of_continuousOn (hCont i j)
  let K : ℝ := ∑ i : Index, ∑ j : Index, max 0 (B i j)
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hBound {p : Four} (hp : p ∈ T) (i j : Index) : ‖d4 (fun q => A.metric q i j) 0 p‖ ≤ K := by
    calc
      _ ≤ B i j := hB i j p hp
      _ ≤ max 0 (B i j) := le_max_right _ _
      _ ≤ ∑ j : Index, max 0 (B i j) := Finset.single_le_sum (fun _ _ => le_max_left _ _) (Finset.mem_univ j)
      _ ≤ K := Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left _ _) (Finset.mem_univ i)
  refine ⟨ρ,hρ,K,hK,fun t ht d hd => ⟨hInside ht hd,?_⟩⟩
  intro i j
  let a := fun d => A.metric (P (t,d)) i j
  have hD (s : ℝ) (hs : s ∈ Icc (-ρ) ρ) :
      HasDerivAt a (d4 (fun q => A.metric q i j) 0 (P (t,s))) s := by
    have hp : P (t,s) ∈ T := ⟨(t,s),⟨ht,hs⟩,rfl⟩
    have hLine : HasDerivAt (fun d : ℝ => P (t,d)) (unit4 0) s := by
      change HasDerivAt (fun d : ℝ => f t + d • ((1,0) : Four)) ((1,0) : Four) s
      have hh := ((hasDerivAt_id s).smul_const ((1,0) : Four)).const_add (f t)
      rw [one_smul] at hh
      exact hh.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    exact ((hMetricDiff hp i j).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s hLine
  have hMod := (convex_Icc (-ρ) ρ).norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hD s hs).differentiableAt) (fun s hs => by rw [(hD s hs).deriv]; exact hBound ⟨(t,s),⟨ht,hs⟩,rfl⟩ i j)
    (x := 0) (y := d) ⟨neg_nonpos.mpr hρ.le,hρ.le⟩ hd
  simpa only [a,P,Real.norm_eq_abs,sub_zero,zero_smul,add_zero] using hMod

private theorem metricPair_smul_both (g : Tensor) (a b : ℝ) (v w : Four) :
    metricPair g (a • v) (b • w) = a * b * metricPair g v w := by
  simp only [metricPair, ← coordinate_apply,map_smul,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Smoothness confines the metric variation on a compact vertical tube.
A uniform negative mixed pairing on normalized causal velocities therefore
supplies the two trace bounds for displacing arbitrary causal pieces. -/
theorem vertical_causal_trace_bounds {c : Constants} {A : Wait} (hS : SolvedWait c A)
    {C κ : ℝ} (hSpeed : CausalSpeedBound A C)
    (hVert : ∀ p : Four, p.1 ∈ A.times → metricPair (A.metric p) (1,0) (1,0) < 0)
    (hMixed : ∀ p : Four, p.1 ∈ A.times → ∀ u : Space3, ‖u‖ ≤ C →
      metricPair (A.metric p) (1,u) (1,0) + metricPair (A.metric p) (1,0) (1,u) ≤ -κ)
    {f : ℝ → Four} (hf : ContDiff ℝ 1 f)
    (hCausal : ∀ t ∈ Icc (0 : ℝ) 1, (f t).1 ∈ A.times ∧ 0 ≤ (deriv f t).1 ∧
      metricPair (A.metric (f t)) (deriv f t) (deriv f t) ≤ 0) :
    ∃ ρ > 0, ∃ L ≥ 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ d ∈ Icc (-ρ) ρ,
      let q := f t + d • ((1,0) : Four)
      let v := deriv f t
      q.1 ∈ A.times ∧ metricPair (A.metric q) (1,0) (1,0) < 0 ∧
        metricPair (A.metric q) v v ≤ L * |d| * v.1 ∧
        metricPair (A.metric q) v (1,0) + metricPair (A.metric q) (1,0) v ≤ -κ * v.1 := by
  obtain ⟨ρ,hρ,K,hK,hTube⟩ := trace_metric_entries_lipschitz hS hf.continuous (fun t ht => (hCausal t ht).1)
  have hIcc : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨M,hM⟩ := hIcc.exists_bound_of_continuousOn hf.continuous_deriv_one.fst.continuousOn
  let L₀ := 16*K*(max 1 C)^2
  have hL₀ : 0 ≤ L₀ := by dsimp [L₀]; positivity
  refine ⟨ρ,hρ,L₀ * max 0 M,mul_nonneg hL₀ (le_max_left _ _),?_⟩
  intro t ht d hd q v
  obtain ⟨htA,htD,hqForm⟩ := hCausal t ht
  have hqT := (hTube t ht d hd).1
  refine ⟨hqT,hVert q hqT,?_⟩
  rcases eq_or_lt_of_le htD with he | hp
  · change 0 = v.1 at he
    have hSpace : v.2 = 0 := norm_le_zero_iff.mp (by
      have h := hSpeed (f t) htA v htD hqForm
      rwa [← he,mul_zero] at h)
    have hvz : v = 0 := Prod.ext he.symm hSpace
    simp [hvz,metricPair,← coordinate_apply]
  · let u := v.1⁻¹ • v.2
    have hu : ‖u‖ ≤ C := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
      change v.1⁻¹ * ‖v.2‖ ≤ C
      calc
        _ ≤ v.1⁻¹ * (C * v.1) :=
          mul_le_mul_of_nonneg_left (hSpeed (f t) htA v htD hqForm) (inv_pos.mpr hp).le
        _ = (v.1⁻¹ * v.1) * C := by ring
        _ = C := by rw [inv_mul_cancel₀ hp.ne',one_mul]
    have hv : v.1 • ((1,u) : Four) = v := by
      apply Prod.ext
      · simp
      · change v.1 • (v.1⁻¹ • v.2) = v.2
        rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
    have hBase : metricPair (A.metric (f t)) (1,u) (1,u) ≤ 0 := by
      have he := metricPair_smul_both (A.metric (f t)) v.1 v.1 (1,u) (1,u)
      rw [hv] at he
      exact nonpos_of_mul_nonpos_right (he ▸ hqForm) (mul_pos hp hp)
    have hQ := metricPair_time_shift_bound hK (hTube t ht d hd).2 hu
    have hSq : metricPair (A.metric q) v v ≤ v.1 * v.1 * (L₀ * |d|) := by
      have he := metricPair_smul_both (A.metric q) v.1 v.1 (1,u) (1,u)
      rw [hv] at he
      rw [he]
      exact mul_le_mul_of_nonneg_left (hQ.trans (by linarith only [hBase])) (mul_nonneg hp.le hp.le)
    have hV : v.1 ≤ max 0 M := (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs] using hM t ht : |v.1| ≤ M).trans (le_max_right _ _))
    refine ⟨hSq.trans ?_,?_⟩
    · calc
        _ = (L₀ * |d| * v.1) * v.1 := by ring
        _ ≤ (L₀ * |d| * v.1) * max 0 M :=
          mul_le_mul_of_nonneg_left hV (mul_nonneg (mul_nonneg hL₀ (abs_nonneg _)) hp.le)
        _ = _ := by ring
    · have h₁ := metricPair_smul_both (A.metric q) v.1 1 (1,u) (1,0)
      have h₂ := metricPair_smul_both (A.metric q) 1 v.1 (1,0) (1,u)
      simp only [one_smul,hv,mul_one,one_mul] at h₁ h₂
      rw [h₁,h₂,← mul_add,mul_comm (-κ)]
      exact mul_le_mul_of_nonneg_left (hMixed q hqT u hu) hp.le

private theorem small_shift_in_neighborhood {q : Four} {shift : ℝ → Four}
    (hShift : ContinuousAt shift 0) (hZero : shift 0 = q) {ρ : ℝ} (hρ : 0 < ρ)
    {W : Set Four} (hW : W ∈ 𝓝 q) : ∃ ε > 0, ε ≤ ρ ∧ shift ε ∈ W := by
  have hIn : ∀ᶠ ε in 𝓝[>] (0 : ℝ), shift ε ∈ W := by
    apply hShift.continuousWithinAt.tendsto.eventually
    rwa [hZero]
  have hSmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ρ :=
    eventually_nhdsWithin_of_eventually_nhds (isOpen_Iio.mem_nhds hρ)
  have hPos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,hεSmall,hεW⟩ := (hPos.and (hSmall.and hIn)).exists
  exact ⟨ε,hε,hεSmall.le,hεW⟩

/-- On a solved wait with uniform spatial speed and a negative vertical
mixed pairing, each of the two directed endpoint perturbations follows from
smoothness of the metric. Consequently the closed causal relation composes
with an actual segment toward the mark. -/
theorem closedCausalComposition_of_vertical_cone_margin {c : Constants} {A : Wait}
    (hS : SolvedWait c A) (hI : OrdConnected A.times) {C κ : ℝ}
    (hC : 0 ≤ C) (hκ : 0 < κ) (hSpeed : CausalSpeedBound A C)
    (hVert : ∀ p : Four, p.1 ∈ A.times → metricPair (A.metric p) (1,0) (1,0) < 0)
    (hMixed : ∀ p : Four, p.1 ∈ A.times → ∀ u : Space3, ‖u‖ ≤ C →
      metricPair (A.metric p) (1,u) (1,0) + metricPair (A.metric p) (1,0) (1,u) ≤ -κ) :
    ClosedCausalComposition A := by
  apply closedCausalComposition_of_piece_pushup hS hI hC hSpeed hVert
  · rintro p q ⟨f,rfl,rfl,hf,hCone⟩ W hW
    obtain ⟨ρ,hρ,L,hL,hTrace⟩ := vertical_causal_trace_bounds hS hSpeed hVert hMixed hf hCone
    let shift : ℝ → Four := fun d => f 1 + d • ((1,0) : Four)
    have hShift : Continuous shift := continuous_const.add (continuous_id.smul continuous_const)
    obtain ⟨ε,hε,hερ,hεW⟩ := small_shift_in_neighborhood hShift.continuousAt (by simp [shift]) hρ hW
    have hStrict := causalPiece_pushup_of_trace_bounds hS hf hL hκ (fun t ht => (hCone t ht).2.1)
      (by
        intro t ht d hd
        have h := hTrace t ht d ⟨(neg_nonpos.mpr hρ.le).trans hd.1,hd.2⟩
        simpa only [abs_of_nonneg hd.1] using h) hε hερ
    have hPair : Tendsto (fun p' : Four => (p',shift ε)) (𝓝 (f 0)) (𝓝 (f 0,shift ε)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact ⟨shift ε,hεW,hPair.eventually hStrict⟩
  · rintro p q ⟨f,rfl,rfl,hf,hCone⟩ W hW
    obtain ⟨ρ,hρ,L,hL,hTrace⟩ := vertical_causal_trace_bounds hS hSpeed hVert hMixed hf hCone
    let shift : ℝ → Four := fun d => f 0 - d • ((1,0) : Four)
    have hShift : Continuous shift := continuous_const.sub (continuous_id.smul continuous_const)
    obtain ⟨ε,hε,hερ,hεW⟩ := small_shift_in_neighborhood hShift.continuousAt (by simp [shift]) hρ hW
    have hStrict := causalPiece_past_pushup_of_trace_bounds hS hf hL hκ (fun t ht => (hCone t ht).2.1)
      (by
        intro t ht d hd
        have h := hTrace t ht (-d) ⟨neg_le_neg hd.2,(neg_nonpos.mpr hd.1).trans hρ.le⟩
        simpa only [abs_neg,abs_of_nonneg hd.1,neg_smul,← sub_eq_add_neg] using h) hε hερ
    have hPair : Tendsto (fun q' : Four => (shift ε,q')) (𝓝 (f 1)) (𝓝 (shift ε,f 1)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact ⟨shift ε,hεW,hPair.eventually hStrict⟩

end QG.Scalar.Geometry
