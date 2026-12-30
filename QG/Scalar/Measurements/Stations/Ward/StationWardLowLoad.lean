import QG.Scalar.Measurements.Stations.Ward.StationWardLoad
import QG.Scalar.Measurements.Stations.Ward.StationWardMasterLoad
import QG.Scalar.Measurements.Stations.Ward.StationWardVirialCost

/-! Loading a compact Ward window sends a local mode-square estimate to an energy estimate. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWardVirialCost_slices
  from QG.Scalar.Measurements.Stations.Ward.StationWardVirialCost

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem stationWardLowLoad {T b : ℝ} (hT : 0 < T) (hb : T < b)
    {ψ : QuotientPoint → ℝ} (cut : StationWaveWindow 0 T b ψ) :
    ∃ K > (0:ℝ), ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {τ a : ℝ} {p θ : Param}
    {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
    {H : Amp → FaceAffineL2 (B.D θ).B} {u v : QuotientPoint → ℝ}
    {C : StationRankCone D B θ u v H} {f : Amp} {Z : ModeIndex → QuotientPoint → ℝ},
    C.MasterRead f Z → ∀ (P V : ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ)),
    (∀ j, Continuous (P j)) → (∀ j, Continuous (V j)) →
    (∀ j t, HasDerivAt (P j) (V j t) t) →
    (∀ j t, ⇑(P j t) =ᵐ[volume] fun x => stationWaveLoad ψ (Z j) (t,x)) →
    ∀ (J : Finset ModeIndex) (L : ℝ), 0 ≤ L →
    (∀ q ∈ tsupport ψ, 0 < q.2 → (∑ j ∈ J,
      ((Z j q)^2 + (angularSliceDeriv (Z j) q)^2)) ≤ L) →
    (∑ j ∈ J, ∫ t in (0:ℝ)..T, ‖P j t‖^2 + ‖V j t‖^2) ≤ K * L := by
  have hb₀ : 0 < b := hT.trans hb
  have hψ : ContDiff ℝ 1 ψ := cut.smooth.of_le (by simp)
  have hψt := (stationWardVirialCost_slices (S := tsupport ψ) (fun _ _ => hψ.contDiffAt)).1
  obtain ⟨A, hA⟩ := cut.compact.bddAbove_image hψt.abs
  let M := max 1 A
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let F := 3 * M^2
  refine ⟨T * (b * F), mul_pos hT (mul_pos hb₀ (by positivity)), ?_⟩
  intro c x e χ hχ τ a p θ D B H u v C f Z h P V hP hV hDeriv hLoad J L hL hLocal
  choose W hPositive hAxis hMatch using h.regularRepresentative
  have hRegular (j : ModeIndex) (q : QuotientPoint)
      (ht : 0 ≤ q.1) (hcone : q.1+q.2 ≤ b) (hr : 0 ≤ q.2) : ContDiffAt ℝ 1 (W j) q := by
    rcases q with ⟨t,r⟩
    rcases hr.eq_or_lt with hz | hp
    · change 0 = r at hz
      subst r
      exact (hAxis j t ⟨ht, by simpa only [add_zero] using hcone⟩).1
    · exact hPositive j (t,r) ht hcone hp
  have hReadV (j : ModeIndex) (t : ℝ) :
      ⇑(V j t) =ᵐ[volume] fun x => if 0 < x then
        angularSliceDeriv (fun q => ψ q * W j q) (t,x) else 0 := by
    obtain ⟨P', V', _, _, hD, _, _, hLoad', hV', _⟩ :=
      stationWardLoad hb cut (hRegular j) (fun t ht => (hAxis j t ht).2) (hMatch j)
    have hEq : P' = P j := funext fun t => Lp.ext ((hLoad' t).trans (hLoad j t).symm)
    rw [hEq] at hD
    rw [← (hD t).unique (hDeriv j t)]
    exact hV' t
  have hSlice (t r : ℝ) {G : QuotientPoint → ℝ} (hg : ContDiffAt ℝ 1 G (t,r)) :
      DifferentiableAt ℝ (fun s : ℝ => G (s,r)) t :=
    hg.differentiableAt_one.comp t (differentiableAt_id.prodMk (differentiableAt_const r))
  have hTimeIn (j : ModeIndex) (t r : ℝ) (hq : (t,r) ∈ tsupport ψ) (hr : 0 < r) :
      angularSliceDeriv (fun q => ψ q * W j q) (t,r) =
        angularSliceDeriv ψ (t,r) * Z j (t,r) + ψ (t,r) * angularSliceDeriv (Z j) (t,r) := by
    obtain ⟨ht, _, hcone⟩ := cut.support (t,r) hq
    have hEq : (fun s : ℝ => W j (s,r)) =ᶠ[𝓝 t] (fun s : ℝ => Z j (s,r)) :=
      ((lt_mem_nhds ht).and (gt_mem_nhds (show t < b-r by linarith))).mono fun s hs =>
        hMatch j (s,r) hs.1.le (by linarith [hs.2]) hr
    have hw := hSlice t r (hPositive j (t,r) ht.le hcone.le hr)
    change deriv ((fun s : ℝ => ψ (s,r)) * fun s : ℝ => W j (s,r)) t =
      deriv (fun s : ℝ => ψ (s,r)) t * Z j (t,r) + ψ (t,r) * deriv (fun s : ℝ => Z j (s,r)) t
    have hAt : W j (t,r) = Z j (t,r) := hEq.eq_of_nhds
    rw [deriv_mul (hSlice t r hψ.contDiffAt) hw, hEq.deriv_eq, hAt]
  have hTimeOut (j : ModeIndex) (t r : ℝ) (hq : (t,r) ∉ tsupport ψ) :
      angularSliceDeriv (fun q => ψ q * W j q) (t,r) = 0 := by
    have hOff : ψ =ᶠ[𝓝 (t,r)] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hq
    have hPath : Tendsto (fun s : ℝ => (s,r)) (𝓝 t) (𝓝 (t,r)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hEq : (fun s : ℝ => ψ (s,r) * W j (s,r)) =ᶠ[𝓝 t] (fun _ => 0) :=
      (hOff.comp_tendsto hPath).mono fun s hs => by
        change ψ (s,r) = 0 at hs
        change ψ (s,r) * W j (s,r) = 0
        rw [hs, zero_mul]
    exact hEq.deriv_eq.trans (deriv_const t 0)
  have hSq (q : QuotientPoint) (hq : q ∈ tsupport ψ) (z w : ℝ) :
      (ψ q * z)^2 + (angularSliceDeriv ψ q * z + ψ q * w)^2 ≤ F * (z^2 + w^2) := by
    have hψabs : |ψ q| ≤ M := (cut.bound q).trans (le_max_left _ _)
    have htAbs : |angularSliceDeriv ψ q| ≤ M := (hA ⟨q,hq,rfl⟩).trans (le_max_right _ _)
    have hψsq := pow_le_pow_left₀ (abs_nonneg _) hψabs 2
    have htsq := pow_le_pow_left₀ (abs_nonneg _) htAbs 2
    rw [sq_abs] at hψsq htsq
    have hp := mul_le_mul_of_nonneg_right hψsq (sq_nonneg z)
    have hv := mul_le_mul_of_nonneg_right htsq (sq_nonneg z)
    have hh := mul_le_mul_of_nonneg_right hψsq (sq_nonneg w)
    unfold F
    nlinarith only [hp, hv, hh, sq_nonneg (angularSliceDeriv ψ q * z - ψ q * w),
      mul_nonneg (sq_nonneg M) (sq_nonneg w)]
  have hAE (t : ℝ) : ∀ᵐ r ∂(volume : Measure ℝ),
      (∑ j ∈ J, ((P j t r)^2 + (V j t r)^2)) ≤ (Ioc (0:ℝ) b).indicator (fun _ => F * L) r := by
    filter_upwards [(eventually_all_finset J).mpr (fun j _ => (hLoad j t).and (hReadV j t))] with r hr
    have hNonneg : 0 ≤ (Ioc (0:ℝ) b).indicator (fun _ => F * L) r :=
      indicator_nonneg (fun _ _ => mul_nonneg (by positivity) hL) _
    by_cases hr₀ : 0 < r
    · by_cases hq : (t,r) ∈ tsupport ψ
      · obtain ⟨ht, _, hcone⟩ := cut.support (t,r) hq
        rw [indicator_of_mem (show r ∈ Ioc (0:ℝ) b from ⟨hr₀,by linarith⟩)]
        calc
          _ ≤ ∑ j ∈ J, F * ((Z j (t,r))^2 + (angularSliceDeriv (Z j) (t,r))^2) := by
            apply Finset.sum_le_sum
            intro j hj
            rw [(hr j hj).1, (hr j hj).2, stationWaveLoad, ite_eq_left hr₀, ite_eq_left hr₀,
              hTimeIn j t r hq hr₀]
            exact hSq (t,r) hq (Z j (t,r)) (angularSliceDeriv (Z j) (t,r))
          _ ≤ _ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hLocal (t,r) hq hr₀) (by positivity)
      · have hOff : ψ (t,r) = 0 := image_eq_zero_of_notMem_tsupport hq
        have hZero (j : ModeIndex) (hj : j ∈ J) : (P j t r)^2 + (V j t r)^2 = 0 := by
          simp only [(hr j hj).1, (hr j hj).2, stationWaveLoad, ite_eq_left hr₀,
            hOff, hTimeOut j t r hq, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero]
        rw [Finset.sum_eq_zero hZero]
        exact hNonneg
    · have hZero (j : ModeIndex) (hj : j ∈ J) : (P j t r)^2 + (V j t r)^2 = 0 := by
        simp only [(hr j hj).1, (hr j hj).2, stationWaveLoad, ite_eq_right hr₀,
          zero_pow (by decide : 2 ≠ 0), add_zero]
      rw [Finset.sum_eq_zero hZero]
      exact hNonneg
  have hSqNorm (u : Lp ℝ 2 (volume : Measure ℝ)) : (∫ r : ℝ, (u r)^2) = ‖u‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hRad (t : ℝ) : (∑ j ∈ J, (‖P j t‖^2 + ‖V j t‖^2)) ≤ b * (F * L) := by
    have hInt (j : ModeIndex) : Integrable (fun r => (P j t r)^2 + (V j t r)^2) volume :=
      ((Lp.memLp (P j t)).integrable_sq).add ((Lp.memLp (V j t)).integrable_sq)
    have hMaj : Integrable ((Ioc (0:ℝ) b).indicator (fun _ => F * L)) volume :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    calc
      _ = ∫ r : ℝ, ∑ j ∈ J, ((P j t r)^2 + (V j t r)^2) := by
        rw [integral_finsetSum J fun j _ => hInt j]
        apply Finset.sum_congr rfl
        intro j _
        rw [integral_add (Lp.memLp (P j t)).integrable_sq (Lp.memLp (V j t)).integrable_sq,
          hSqNorm, hSqNorm]
      _ ≤ ∫ r : ℝ, (Ioc (0:ℝ) b).indicator (fun _ => F * L) r :=
        integral_mono_ae (integrable_finsetSum J fun j _ => hInt j) hMaj (hAE t)
      _ = _ := by
        rw [integral_indicator measurableSet_Ioc, setIntegral_const, Measure.real, Real.volume_Ioc,
          sub_zero, ENNReal.toReal_ofReal hb₀.le, smul_eq_mul]
  have hTime (j : ModeIndex) : Continuous (fun t => ‖P j t‖^2 + ‖V j t‖^2) :=
    ((hP j).norm.pow 2).add ((hV j).norm.pow 2)
  rw [← intervalIntegral.integral_finsetSum (fun j _ => (hTime j).intervalIntegrable 0 T)]
  calc
    _ ≤ ∫ _ in (0:ℝ)..T, b * (F * L) :=
      intervalIntegral.integral_mono_on hT.le
        ((continuous_finsetSum J fun j _ => hTime j).intervalIntegrable 0 T)
        (continuous_const.intervalIntegrable 0 T) (fun t _ => hRad t)
    _ = _ := by rw [intervalIntegral.integral_const]; simp only [sub_zero, smul_eq_mul]; ring

end QG.Scalar.Measurements.Stations
