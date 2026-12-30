import QG.Scalar.Geometry.Flow.CutCompact
import QG.Scalar.Geometry.Dirichlet.StrongBranch
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Removing the spectral cutoff on a strictly smaller time interval. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Boson QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2500000

/-- The Hamiltonian multiplier loses at most the two available weights
when its output is measured in physical L². -/
theorem vectorField_amplitude_bound {y : Amp} (hy : X 2 y) :
    Amplitude (vectorField y) ∧ normAmp (vectorField y) ≤ xNorm 2 y := by
  have hMeas : Measurable (fun k : Space3 => ‖k‖) := measurable_norm
  have hb (k : Space3) : |‖k‖| ≤ 1 * bracket k ^ 2 := by
    rw [abs_of_nonneg (norm_nonneg _), one_mul, bracket, Real.sq_sqrt (by positivity)]
    nlinarith only [sq_nonneg (‖k‖ - 1)]
  have hw := weighted_amplitude_of_X hy hMeas hb
  have hI := amplitude_smul (-Complex.I) hw.1
  have he : vectorField y = (-Complex.I) • weightedAmp y (fun k => ‖k‖) := by
    funext k i
    simp only [vectorField, weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul, mul_assoc]
  rw [he]
  refine ⟨hI, ?_⟩
  rw [← ampLp_norm hI, ampLp_smul _ hw.1, norm_smul, norm_neg, Complex.norm_I,
    one_mul, ampLp_norm hw.1]
  simpa only [one_mul] using hw.2

/-- A derivative in the order-m coordinates gives the weighted physical
difference quotient on the punctured time neighbourhood. -/
theorem weighted_slope_of_coordinates_hasDerivAt {m : ℕ} {f : ℝ → Amp} {t : ℝ} {v : Amp}
    (ht : X m (f t)) (hv : X m v) (hf : ∀ᶠ τ in 𝓝 t, X m (f τ))
    (hd : HasDerivAt (fun τ => coordinates m (f τ)) (coordinates m v) t) :
    L2Limit (𝓝[≠] (0 : ℝ)) (fun h => xWeight m (h⁻¹ • (f (t + h) - f t))) (xWeight m v) := by
  have hT : Tendsto (fun h : ℝ => t + h) (𝓝 0) (𝓝 t) := by
    have hconst : Tendsto (fun _ : ℝ => t) (𝓝 0) (𝓝 t) := tendsto_const_nhds
    have hid : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) := tendsto_id
    simpa only [add_zero] using hconst.add hid
  have hnear : ∀ᶠ h in 𝓝[≠] (0 : ℝ), X m (f (t + h)) :=
    (hT.eventually hf).filter_mono nhdsWithin_le_nhds
  refine L2Limit_weighted_of_coordinates hv (hnear.mono fun h hh => x_smul h⁻¹ (x_sub hh ht)) ?_
  apply hd.tendsto_slope_zero.congr'
  filter_upwards [hnear] with h hh
  rw [coordinates_smul h⁻¹ (x_sub hh ht), coordinates_sub hh ht]

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

/-- Local Lipschitz control of the full Hamiltonian velocity in physical L²
from the analytic weighted gradient. -/
theorem vectorField_grad_lipschitz :
    ∃ r > 0, r ≤ G.radius ∧ ∃ K > 0, ∀ u v, inBall r u → inBall r v →
      normAmp (vectorField (G.grad u) - vectorField (G.grad v)) ≤
        K * ‖coordinates 2 u - coordinates 2 v‖ := by
  let P := physicalRiesz ∘ G.load
  have hP : AnalyticAt ℝ P 0 :=
    (physicalRiesz.analyticAt _).comp (G.analytic 0 (by simpa using G.positive))
  have hD : ContDiffAt ℝ 1 P 0 := hP.contDiffAt
  obtain ⟨L, s, hs, hLip⟩ := hD.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  let R := min r G.radius
  let C := Real.sqrt (Fintype.card Component)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  let K := C * (L : ℝ) + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos (mul_nonneg hC L.coe_nonneg) zero_lt_one
  refine ⟨R, lt_min hr G.positive, min_le_right _ _, K, hK, ?_⟩
  intro u v hu hv
  have hM {y : Amp} (hy : inBall R y) : coordinates 2 y ∈ s := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    exact (coordinates_norm_le_xNorm hy.1).trans_lt (hy.2.trans_le (min_le_left _ _))
  have hPgrad (y : Amp) : coordinates 2 (G.grad y) = P (coordinates 2 y) :=
    coordinates_loadAmplitude _
  let d := G.grad u - G.grad v
  have hd : X 2 d := x_sub (G.grad_X u) (G.grad_X v)
  have hJ : vectorField (G.grad u) - vectorField (G.grad v) = vectorField d := by
    funext k i
    simp only [d, Pi.sub_apply, vectorField, mul_sub]
  have hPdif : ‖P (coordinates 2 u) - P (coordinates 2 v)‖ ≤
      (L : ℝ) * ‖coordinates 2 u - coordinates 2 v‖ :=
    lipschitzOnWith_iff_norm_sub_le.mp hLip (hM hu) (hM hv)
  rw [hJ]
  calc
    _ ≤ xNorm 2 d := (vectorField_amplitude_bound hd).2
    _ ≤ C * ‖coordinates 2 d‖ := xNorm_le_coordinates hd
    _ ≤ C * ((L : ℝ) * ‖coordinates 2 u - coordinates 2 v‖) := by
      change C * ‖coordinates 2 (G.grad u - G.grad v)‖ ≤ _
      rw [coordinates_sub (G.grad_X u) (G.grad_X v), hPgrad, hPgrad]
      exact mul_le_mul_of_nonneg_left hPdif hC
    _ ≤ K * ‖coordinates 2 u - coordinates 2 v‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

/-- Uniform bounds at every order and a strict radial margin allow the
cutoff solutions to converge to a solution of the full equation. -/
theorem cut_limit :
    ∃ r > 0, r ≤ G.radius ∧ ∀ {s T H : ℝ} {y : Amp} {u : ℕ → ℝ → Amp},
      s ≤ r → 0 < T → T < H → X 2 y →
      (∀ n, solves s (fun z => energyCutoff n (G.grad z)) (energyCutoff n y) (u n) H) →
      (∀ n t, |t| ≤ H → xNorm 2 (u n t) ≤ s / 2) →
      (∀ m, ∃ K : ℝ, ∀ n t, |t| ≤ H → xNorm m (u n t) ≤ K ∧
        xNorm m (vectorField (energyCutoff n (G.grad (u n t)))) ≤ K) →
      ∃ f, solves s G.grad y f T ∧ ∀ m,
        TendstoUniformlyOn (fun n t => coordinates m (u n t)) (fun t => coordinates m (f t))
          atTop (Icc (-T) T) := by
  obtain ⟨rC, hrC, hrCG, hc⟩ := G.cut_cauchy
  obtain ⟨rV, hrV, _, L, hL, hvLip⟩ := G.vectorField_grad_lipschitz
  obtain ⟨rG, J, hrG, _, hJ, hsmall, hgrad, _⟩ := gradient_estimates G
  let r := min rC (min rV rG)
  refine ⟨r, lt_min hrC (lt_min hrV hrG), (min_le_left _ _).trans hrCG, ?_⟩
  intro s T H y u hs hT hTH hy hu hmargin hB
  let S := Icc (-H) H
  have hH : 0 < H := hT.trans hTH
  have h0S : (0 : ℝ) ∈ S := ⟨neg_nonpos.mpr hH.le, hH.le⟩
  have hSpos : 0 < s := (xNorm_nonneg _ _).trans_lt ((hu 0).2 0 h0S).1.2
  have hsC : s ≤ rC := hs.trans (min_le_left _ _)
  have hsV : s ≤ rV := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsG : s ≤ rG := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have huBall (n : ℕ) (t : ℝ) (ht : t ∈ S) : inBall s (u n t) := ((hu n).2 t ht).1
  have huS (n : ℕ) (t : ℝ) (ht : t ∈ S) : SmoothEnergy (u n t) := ((hu n).2 t ht).2.1
  obtain ⟨M, hM⟩ := hB 2
  have hspeed (n : ℕ) (t : ℝ) (ht : |t| ≤ H) :
      ‖coordinates 2 (vectorField (energyCutoff n (G.grad (u n t))))‖ ≤ M :=
    (coordinates_norm_le_xNorm (cutJ_X n (G.grad_X _))).trans (hM n t ht).2
  have hcauchy (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ n ≥ N, ∀ j ≥ N, ∀ t ∈ S,
      normAmp (u n t - u j t) ≤ ε := by
    obtain ⟨N, hN⟩ := hc hsC hy hu hspeed ε hε
    exact ⟨N, fun n hn j hj t ht => hN n hn j hj t (abs_le.mpr ht)⟩
  have hbound (m : ℕ) : ∃ K : ℝ, ∀ n t, t ∈ S → xNorm m (u n t) ≤ K := by
    obtain ⟨K, hK⟩ := hB m
    exact ⟨K, fun n t ht => (hK n t (abs_le.mpr ht)).1⟩
  obtain ⟨f, hf, hfconv⟩ := smooth_limit_of_coordinate_cauchy huS
    (coordinate_cauchy_of_physical_cauchy huS hbound hcauchy)
  have hfBall (t : ℝ) (ht : t ∈ S) : inBall s (f t) := by
    refine ⟨hf t ht 2, ?_⟩
    exact (xNorm_le_of_coordinates_tendsto (fun n => huS n t ht 2) (hf t ht 2)
      (fun n => hmargin n t (abs_le.mpr ht)) ((hfconv 2).tendsto_at ht)).trans_lt (half_lt_self hSpos)
  let w (n : ℕ) (t : ℝ) := vectorField (energyCutoff n (G.grad (u n t)))
  let W (t : ℝ) := vectorField (G.grad (f t))
  have hw (n : ℕ) (t : ℝ) : SmoothEnergy (w n t) := cutJ_smooth n (G.grad_X _)
  have hWA (t : ℝ) : Amplitude (W t) := (vectorField_amplitude_bound (G.grad_X _)).1
  have htail (n : ℕ) (t : ℝ) (ht : t ∈ S) :
      normAmp (w n t - vectorField (G.grad (u n t))) ≤ ((n : ℝ) + 1)⁻¹ := by
    have hbase : inBall rG (u n t) := ⟨(huBall n t ht).1, (huBall n t ht).2.trans_le hsG⟩
    have hJn : 0 ≤ J := zero_le_one.trans (B.bound_ge_one.trans hJ)
    have hgs : xNorm 2 (G.grad (u n t)) ≤ 1 / 2 :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans
        ((hgrad _ hbase).trans ((mul_le_mul_of_nonneg_left hbase.2.le hJn).trans hsmall))
    calc
      _ ≤ 2 * ((n : ℝ) + 1)⁻¹ * xNorm 2 (G.grad (u n t)) :=
        (cutoff_velocity_error n (G.grad_X _)).2
      _ ≤ 2 * ((n : ℝ) + 1)⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left hgs (by positivity)
      _ = _ := by ring
  have hVlim (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ t ∈ S, normAmp (w n t - W t) < ε := by
    have hq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have hεh : 0 < ε / 2 := half_pos hε
    have hδ : 0 < (ε / 2) / L := div_pos hεh hL
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hfconv 2) _ hδ),
      hq.eventually (gt_mem_nhds hεh)] with n hn hqn t ht
    let V := vectorField (G.grad (u n t))
    have hV : Amplitude V := (vectorField_amplitude_bound (G.grad_X _)).1
    have hfV : inBall rV (f t) := ⟨(hfBall t ht).1, (hfBall t ht).2.trans_le hsV⟩
    have huV : inBall rV (u n t) := ⟨(huBall n t ht).1, (huBall n t ht).2.trans_le hsV⟩
    have hdist : ‖coordinates 2 (f t) - coordinates 2 (u n t)‖ < (ε / 2) / L := by
      simpa only [dist_eq_norm] using hn t ht
    have hfull : normAmp (W t - V) < ε / 2 := by
      apply (hvLip (f t) (u n t) hfV huV).trans_lt
      rw [mul_comm]
      exact (lt_div_iff₀ hL).mp hdist
    have he : w n t - W t = (w n t - V) - (W t - V) := by abel
    rw [he]
    exact (normAmp_sub_le_add (amplitude_sub (amplitude_norm_of_order (hw n t 2)).1 hV)
      (amplitude_sub (hWA t) hV)).trans_lt
      (by linarith only [(htail n t ht).trans_lt hqn, hfull])
  have hwCauchy (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ n ≥ N, ∀ j ≥ N, ∀ t ∈ S,
      normAmp (w n t - w j t) ≤ ε := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hVlim (ε / 2) (half_pos hε))
    refine ⟨N, ?_⟩
    intro n hn j hj t ht
    have he : w n t - w j t = (w n t - W t) - (w j t - W t) := by abel
    rw [he]
    exact (normAmp_sub_le_add (amplitude_sub (amplitude_norm_of_order (hw n t 2)).1 (hWA t))
      (amplitude_sub (amplitude_norm_of_order (hw j t 2)).1 (hWA t))).trans
      (by linarith only [hN n hn t ht, hN j hj t ht])
  have hwBound (m : ℕ) : ∃ K : ℝ, ∀ n t, t ∈ S → xNorm m (w n t) ≤ K := by
    obtain ⟨K, hK⟩ := hB m
    exact ⟨K, fun n t ht => (hK n t (abs_le.mpr ht)).2⟩
  obtain ⟨v, hv, hvconv⟩ := smooth_limit_of_coordinate_cauchy (fun n t _ => hw n t)
    (coordinate_cauchy_of_physical_cauchy (fun n t _ => hw n t) hwBound hwCauchy)
  have hvW (t : ℝ) (ht : t ∈ S) : v t =ᵐ[volume] W t := by
    have hvA := (amplitude_norm_of_order (hv t ht 2)).1
    have hLpv : Tendsto (fun n => ampLp (w n t)) atTop (𝓝 (ampLp (v t))) :=
      ampLp_tendsto_of_coordinates (hv t ht 2) (fun n => hw n t 2) ((hvconv 2).tendsto_at ht)
    have hLpW : Tendsto (fun n => ampLp (w n t)) atTop (𝓝 (ampLp (W t))) := by
      apply (ampLp_tendsto (fun n => (amplitude_norm_of_order (hw n t 2)).1) (hWA t)).2
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hVlim ε hε] with n hh
      have hn : 0 ≤ normAmp (w n t - W t) := Real.sqrt_nonneg _
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hn] using hh t ht
    exact ae_of_ampLp_eq hvA (hWA t) (tendsto_nhds_unique hLpv hLpW)
  have hf0 : f 0 =ᵐ[volume] y := by
    have hfirst : Tendsto (fun n => ampLp (u n 0)) atTop (𝓝 (ampLp (f 0))) :=
      ampLp_tendsto_of_coordinates (hf 0 h0S 2) (fun n => huS n 0 h0S 2) ((hfconv 2).tendsto_at h0S)
    have hcut : Tendsto (fun n => ampLp (energyCutoff n y)) atTop (𝓝 (ampLp y)) :=
      ampLp_tendsto_of_coordinates hy (fun n => energyCutoff_smooth hy n 2) (coordinates_cutoff_tendsto hy)
    have hsecond : Tendsto (fun n => ampLp (u n 0)) atTop (𝓝 (ampLp y)) :=
      hcut.congr fun n => (ampLp_congr (amplitude_norm_of_order (huS n 0 h0S 2)).1
        (amplitude_norm_of_order (energyCutoff_smooth hy n 2)).1 (hu n).1).symm
    exact ae_of_ampLp_eq (amplitude_norm_of_order (hf 0 h0S 2)).1 (amplitude_norm_of_order hy).1
      (tendsto_nhds_unique hfirst hsecond)
  have hopen (t : ℝ) (ht : t ∈ Icc (-T) T) : t ∈ Ioo (-H) H :=
    ⟨(neg_lt_neg hTH).trans_le ht.1, ht.2.trans_lt hTH⟩
  refine ⟨f, ⟨hf0, ?_⟩, fun m => (hfconv m).mono (fun t ht => Ioo_subset_Icc_self (hopen t ht))⟩
  intro t ht
  have ht' := hopen t ht
  have htS : t ∈ S := Ioo_subset_Icc_self ht'
  refine ⟨hfBall t htS, hf t htS, ?_⟩
  intro m
  have hd : HasDerivAt (fun τ => coordinates m (f τ)) (coordinates m (v t)) t :=
    hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo ((hvconv m).mono Ioo_subset_Icc_self)
      (Eventually.of_forall fun n τ hτ =>
        solves_coordinates_hasDerivAt (hu n) m τ (Ioo_subset_Icc_self hτ))
      (fun τ hτ => (hfconv m).tendsto_at (Ioo_subset_Icc_self hτ)) ht'
  have hWX : X m (W t) := x_of_ae (hv t htS m) (hvW t htS)
  rw [SmallBranch.coordinates_congr (hv t htS m) hWX (hvW t htS)] at hd
  have hnear : ∀ᶠ τ in 𝓝 t, X m (f τ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht'] with τ hτ
    exact hf τ (Ioo_subset_Icc_self hτ) m
  exact weighted_slope_of_coordinates_hasDerivAt (hf t htS m) hWX hnear hd

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
