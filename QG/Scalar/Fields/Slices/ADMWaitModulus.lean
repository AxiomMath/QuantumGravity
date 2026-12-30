import QG.Scalar.Fields.Slices.ADMWaitBounds
import QG.Scalar.Fields.Peierls.WaitJets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The uniform metric modulus of the matched ADM background. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace QG.Scalar.Fields
open ScalarModel Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

private theorem cis_sub_le (s t : ℝ) : ‖cis s - cis t‖ ≤ ‖s-t‖ := by
  have hmul : cis t * cis (s-t) = cis s := by
    rw [cis, cis, ← Complex.exp_add, cis, ← mul_add, ← Complex.ofReal_add]
    congr 2
    ring
  rw [show cis s - cis t = cis t * (cis (s-t) - 1) by rw [mul_sub, hmul, mul_one], norm_mul,
    show ‖cis t‖ = 1 from Complex.norm_exp_I_mul_ofReal t, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem translatedCoordinates_ae {y : Amp} {m : ℕ} (hy : X m y) (x : Space3)
    (i : Component) :
    ⇑(coordinates m (DS.translate (-x) y) i) =ᵐ[volume]
      fun k => cis ⟪k,x⟫_ℝ * xWeight m y k i := by
  have h := X_translate hy (-x)
  rw [coordinates, dite_eq_left (h.1 i)]
  apply ((h.1 i).coeFn_toLp).trans
  filter_upwards with k
  simp only [xWeight, weightedAmp, DS.translate, inner_neg_right, neg_neg, Pi.smul_apply,
    Complex.real_smul, smul_eq_mul]
  ring

private theorem coordinates_ae_wait {y : Amp} {m : ℕ} (hy : X m y) (i : Component) :
    ⇑(coordinates m y i) =ᵐ[volume] fun k => xWeight m y k i := by
  rw [coordinates, dite_eq_left (hy.1 i)]
  exact (hy.1 i).coeFn_toLp

/-- Translating both vectors at the same point costs no weighted norm. A
change in the spatial point costs one Fourier weight. -/
private theorem translatedCoordinates_sub_le {y z : Amp} (hy : X 2 y) (hz : X 3 z)
    (x x' : Space3) :
    ‖coordinates 2 (DS.translate (-x) y) - coordinates 2 (DS.translate (-x') z)‖ ≤
      ‖coordinates 2 y - coordinates 2 z‖ + ‖x-x'‖ * xNorm 3 z := by
  have hz₂ := (lower_X (by decide : (2 : ℕ) ≤ 3) hz).1
  let Y := coordinates 2 (DS.translate (-x) y)
  let Z := coordinates 2 (DS.translate (-x) z)
  let Z' := coordinates 2 (DS.translate (-x') z)
  have htime : ‖Y-Z‖ ≤ ‖coordinates 2 y - coordinates 2 z‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    change ‖Y i - Z i‖ ≤ _
    apply le_trans _ (norm_le_pi_norm (coordinates 2 y - coordinates 2 z) i)
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (Y i) (Z i), Lp.coeFn_sub (coordinates 2 y i) (coordinates 2 z i),
      translatedCoordinates_ae hy x i, translatedCoordinates_ae hz₂ x i,
      coordinates_ae_wait hy i, coordinates_ae_wait hz₂ i] with k h₀ h₁ hY hZ hyk hzk
    simp only [h₀, h₁, Pi.sub_apply, Y, Z, hY, hZ, hyk, hzk, ← mul_sub, norm_mul,
      Complex.norm_exp_I_mul_ofReal, cis, one_mul, le_refl]
  have hspace : ‖Z-Z'‖ ≤ ‖x-x'‖ * xNorm 3 z := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (xNorm_nonneg _ _))).2
    intro i
    change ‖Z i - Z' i‖ ≤ _
    calc
      _ ≤ ‖x-x'‖ * ‖coordinates 3 z i‖ := by
        apply Lp.norm_le_mul_norm_of_ae_le_mul
        filter_upwards [Lp.coeFn_sub (Z i) (Z' i), translatedCoordinates_ae hz₂ x i,
          translatedCoordinates_ae hz₂ x' i, coordinates_ae_wait hz i] with k h₀ hZ hZ' hzk
        simp only [h₀, Pi.sub_apply, Z, Z', hZ, hZ', hzk, ← sub_mul, norm_mul]
        have hbr : ‖k‖ ≤ bracket k := Real.le_sqrt_of_sq_le (by linarith)
        calc
          _ ≤ ‖⟪k,x⟫_ℝ - ⟪k,x'⟫_ℝ‖ * ‖xWeight 2 z k i‖ :=
            mul_le_mul_of_nonneg_right (cis_sub_le _ _) (norm_nonneg _)
          _ ≤ (‖k‖ * ‖x-x'‖) * ‖xWeight 2 z k i‖ := by
            rw [← inner_sub_right]
            exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
          _ ≤ (bracket k * ‖x-x'‖) * ‖xWeight 2 z k i‖ := by gcongr
          _ = _ := by
            unfold xWeight weightedAmp
            have hbr₀ : 0 ≤ bracket k := Real.sqrt_nonneg _
            simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (pow_nonneg hbr₀ 2), abs_of_nonneg (pow_nonneg hbr₀ 3)]
            ring
      _ ≤ ‖x-x'‖ * xNorm 3 z :=
        mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ i).trans (coordinates_norm_le_xNorm hz))
          (norm_nonneg _)
  change ‖Y-Z'‖ ≤ _
  calc
    ‖Y-Z'‖ = ‖(Y-Z)+(Z-Z')‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖Y-Z‖ + ‖Z-Z'‖ := norm_add_le _ _
    _ ≤ _ := add_le_add htime hspace

private theorem compact_date_coordinates_modulus {f : ℝ → Phase} {I : Set ℝ} {a b : ℝ}
    (hJ : Icc a b ⊆ I) (hf : ContDiffOn ℝ 1 f I) :
    ∃ C ≥ (0 : ℝ), ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖f s - f t‖ ≤ C * ‖s-t‖ := by
  obtain ⟨C, hC⟩ := (hf.mono hJ).exists_lipschitzOnWith one_ne_zero (convex_Icc a b) isCompact_Icc
  exact ⟨C, C.coe_nonneg, fun s hs t ht => lipschitzOnWith_iff_norm_sub_le.mp hC hs ht⟩

private theorem readingMetric_origin_lipschitz {c : Constants} (B : StationaryEnergy c) :
    ∃ R > (0 : ℝ), R ≤ B.radius ∧ ∃ L : ℝ≥0,
      LipschitzOnWith L (fun z : Phase => (fun μ ν => strongReadingMetric B z 0 μ ν))
        (Metric.ball 0 R) := by
  have hc : ContDiffAt ℝ 1 (fun z : Phase => (fun μ ν => strongReadingMetric B z 0 μ ν)) 0 := by
    apply contDiffAt_pi.mpr
    intro μ
    apply contDiffAt_pi.mpr
    intro ν
    exact (strongReadingMetric_contDiffAt B (Metric.mem_ball_self B.positive) 0 μ ν).of_le (by simp)
  obtain ⟨L, S, hS, hL⟩ := hc.exists_lipschitzOnWith
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hS
  exact ⟨min R B.radius, lt_min hR B.positive, min_le_right _ _, L,
    hL.mono ((Metric.ball_subset_ball (min_le_left _ _)).trans hball)⟩

/-- The actual matched wait satisfies the near-flat ADM strip hypotheses
on every closed interior time interval. The entrance radius is shared by
all such waits. The metric modulus may depend on the particular interval
and trajectory. -/
theorem EinsteinFlow.waitMetric_nearFlatADM {c : Constants} (F : EinsteinFlow c) :
    ∃ r > (0 : ℝ), r ≤ F.size ∧
      ∀ {x : Realized c} (e : Canonical.Background x),
        e.flow = F.flow → e.lift = F.base.lift → e.small ≤ r → e.time ≤ F.time →
        ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
        ∀ {a b : ℝ}, Icc a b ⊆ interior d i →
        ∃ L, NearFlatADMStrip (Canonical.waitMetric e d i) (waitSpatialMetric e d i)
          (waitLapse e d i) (waitShift e d i) (Icc a b) L := by
  obtain ⟨rs, hrs, hrsF, hstrip⟩ := EinsteinFlow.waitMetric_nearFlatADM_of_modulus F
  obtain ⟨R, hR, hRB, C, hmetric⟩ := readingMetric_origin_lipschitz F.base
  obtain ⟨rm, hrm, hrmF, hsmall⟩ := F.uniform_graph_entrance hR
  refine ⟨min rs rm, lt_min hrs hrm, (min_le_left _ _).trans hrsF, ?_⟩
  intro x e hf hl hre htime d i hd hi a b hJ
  let x₀ := Canonical.restart e d i
  obtain ⟨δ, hδ, hsize, _, hI, _, _⟩ := e.regularOpening hd hi
  have hx₀ : SmoothEnergy x₀ := (hd ⟨i,hi⟩).1
  have hδm : δ ∈ Ioc 0 rm := ⟨hδ.1,hδ.2.trans (hre.trans (min_le_right _ _))⟩
  have hδF : δ ∈ Ioc 0 F.size := ⟨hδ.1,hδm.2.trans hrmF⟩
  have hwindow : Icc a b ⊆ Ioo (-(4 * F.time / δ)) (4 * F.time / δ) := by
    have hT := (div_le_div_of_nonneg_right htime hδ.1.le).trans (F.public_time hδ.1).le
    exact hJ.trans (hI.trans (Ioo_subset_Ioo (neg_le_neg hT) hT))
  obtain ⟨hsol, hgrowth⟩ := F.solved x₀ hx₀ δ hsize (F.public_size hδF)
  have hseg : Canonical.segment e d i = F.flow x₀ := congrFun hf x₀
  have ht {t : ℝ} (ht : t ∈ Icc a b) : |t| ≤ 4 * F.time / δ := (abs_lt.mpr (hwindow ht)).le
  have hs (t : ℝ) (ht' : t ∈ Icc a b) : SmoothEnergy (F.flow x₀ t) :=
    (hsol.2 t (abs_le.mp (ht ht'))).2.1
  have hn (t : ℝ) (ht' : t ∈ Icc a b) : xNorm 2 (F.flow x₀ t) < R :=
    (le_add_of_nonneg_right (norm_nonneg (F.base.w (coordinates 2 (F.flow x₀ t))))).trans_lt
      (hsmall hx₀ hsize hδm (ht ht'))
  have hX (t : ℝ) (ht' : t ∈ Icc a b) : xNorm 3 (F.flow x₀ t) ≤ F.growth * δ :=
    ((lower_X (by decide : (3 : ℕ) ≤ 6) (hs t ht' 6)).2).trans (hgrowth t (ht ht'))
  have hD : 0 ≤ F.growth * δ := mul_nonneg
    (zero_le_one.trans (F.bound_ge_one.trans F.sizes.2.2.1)) hδ.1.le
  obtain ⟨A, hA, htimePh⟩ := compact_date_coordinates_modulus hwindow
    ((F.smooth_time hx₀ hsize hδF 2).of_le (by simp))
  let Z (p : Four) := coordinates 2 (DS.translate (-p.2) (F.flow x₀ p.1))
  let M (z : Phase) : Index → Index → ℝ := fun μ ν => strongReadingMetric F.base z 0 μ ν
  have hZ (p : Four) (hp : p.1 ∈ Icc a b) : Z p ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]
    refine (coordinates_norm_le_xNorm (X_translate (hs p.1 hp 2) _)).trans_lt ?_
    rw [xNorm_translate]
    exact hn p.1 hp
  have he (p : Four) (hp : p.1 ∈ Icc a b) : M (Z p) = Canonical.waitMetric e d i p := by
    have hy : inBall F.base.radius (F.flow x₀ p.1) := ⟨hs p.1 hp 2, (hn p.1 hp).trans_le hRB⟩
    simpa only [M, Z, Canonical.waitMetric, hseg, hl, metricPath] using
      congrArg (fun A : Tensor => fun μ ν => A μ ν)
        (WaitJets.metric_at_translated_origin F.base hy (hs p.1 hp) p.2)
  let K := (C : ℝ) * (A + F.growth * δ)
  have hK : 0 ≤ K := mul_nonneg C.coe_nonneg (add_nonneg hA hD)
  refine ⟨1296*K, hstrip e hf hl (hre.trans (min_le_left _ _)) htime hd hi hJ hK ?_⟩
  intro p q hp hq μ ν
  have h₁ : ‖p.1-q.1‖ ≤ dist p q := by rw [dist_eq_norm]; exact norm_fst_le (p-q)
  have h₂ : ‖p.2-q.2‖ ≤ dist p q := by rw [dist_eq_norm]; exact norm_snd_le (p-q)
  have hdist : ‖Z p-Z q‖ ≤ (A + F.growth * δ) * dist p q := by
    calc
      _ ≤ ‖coordinates 2 (F.flow x₀ p.1) - coordinates 2 (F.flow x₀ q.1)‖ +
          ‖p.2-q.2‖ * xNorm 3 (F.flow x₀ q.1) :=
        translatedCoordinates_sub_le (hs p.1 hp 2) (hs q.1 hq 3) p.2 q.2
      _ ≤ A * dist p q + dist p q * (F.growth * δ) :=
        add_le_add ((htimePh p.1 hp q.1 hq).trans (mul_le_mul_of_nonneg_left h₁ hA))
          (mul_le_mul h₂ (hX q.1 hq) (xNorm_nonneg _ _) dist_nonneg)
      _ = _ := by ring
  rw [← he p hp, ← he q hq, ← Real.norm_eq_abs]
  change ‖(M (Z p) - M (Z q)) μ ν‖ ≤ K * dist p q
  calc
    _ ≤ ‖(M (Z p) - M (Z q)) μ‖ := norm_le_pi_norm _ _
    _ ≤ ‖M (Z p) - M (Z q)‖ := norm_le_pi_norm _ _
    _ ≤ (C : ℝ) * ‖Z p-Z q‖ := lipschitzOnWith_iff_norm_sub_le.mp hmetric (hZ p hp) (hZ q hq)
    _ ≤ K * dist p q := by
      change _ ≤ ((C : ℝ) * (A + F.growth * δ)) * dist p q
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hdist C.coe_nonneg

end QG.Scalar.Fields
