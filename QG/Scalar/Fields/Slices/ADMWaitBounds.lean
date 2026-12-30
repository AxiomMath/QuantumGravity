import QG.Scalar.Fields.Slices.ADMStripSupport
import QG.Scalar.Geometry.Flow.MetricTTPath

/-! Uniform ADM coefficient bounds on the actual matched signed wait. -/

noncomputable section

open Matrix Set
open scoped Matrix

namespace QG.Scalar.Fields
open ScalarModel Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

def waitSpatialMetric {c : Constants} {x : Realized c} (e : Canonical.Background x)
    (d : History) (i : ℕ) (p : Four) : Mat3 :=
  spatialMetric c (Canonical.segment e d i p.1) (e.lift (Canonical.segment e d i p.1)) p.2

def waitLapse {c : Constants} {x : Realized c} (e : Canonical.Background x)
    (d : History) (i : ℕ) (p : Four) : ℝ :=
  1 + (e.lift (Canonical.segment e d i p.1)).2.1 p.2

def waitShift {c : Constants} {x : Realized c} (e : Canonical.Background x)
    (d : History) (i : ℕ) (p : Four) : Space3 :=
  WithLp.toLp 2 (fun j => (e.lift (Canonical.segment e d i p.1)).2.2 j p.2)

private theorem admSpatialPair_bounds_of_margins {M : Mat3}
    (hlo : (M - (2 : ℝ)⁻¹ • (1 : Mat3)).PosDef) (hhi : ((2 : ℝ) • (1 : Mat3) - M).PosDef)
    (u : Space3) :
    (‖u‖/2)^2 ≤ admSpatialPair M (fun j => u j) (fun j => u j) ∧
      admSpatialPair M (fun j => u j) (fun j => u j) ≤ (2*‖u‖)^2 := by
  let v : Axis → ℝ := fun j => u j
  have hnorm : v ⬝ᵥ v = ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Axis => ℝ)]
    simp only [v, dotProduct, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_congr rfl fun _ _ => (pow_two _).symm
  have hL := hlo.posSemidef.dotProduct_mulVec_nonneg v
  have hU := hhi.posSemidef.dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hnorm] at hL hU
  change (‖u‖/2)^2 ≤ v ⬝ᵥ (M *ᵥ v) ∧ v ⬝ᵥ (M *ᵥ v) ≤ (2*‖u‖)^2
  constructor
  · nlinarith only [hL, sq_nonneg ‖u‖]
  · nlinarith only [hU, sq_nonneg ‖u‖]

/-- A single strong radius controls the spatial eigenvalues, lapse, and
Euclidean shift at every spatial point of the stationary lift. -/
theorem stationary_adm_nearFlat_bounds (c : Constants) :
    ∃ r > (0 : ℝ), ∀ (y : Amp) (p : Auxiliary 2), SmoothEnergy y →
      xNorm 2 y + ‖p‖ < r → ∀ z : Space3,
      let h := spatialMetric c y (realizeAux p) z
      let N := 1 + (realizeAux p).2.1 z
      let V : Space3 := WithLp.toLp 2 (fun j => (realizeAux p).2.2 j z)
      h.PosDef ∧ (1/2 ≤ N ∧ N ≤ 2) ∧ ‖V‖ ≤ 1/1000 ∧
        ∀ u : Space3, (‖u‖/2)^2 ≤ admSpatialPair h (fun j => u j) (fun j => u j) ∧
          admSpatialPair h (fun j => u j) (fun j => u j) ≤ (2*‖u‖)^2 := by
  obtain ⟨r, hr, hm⟩ := realizeAux_metric_lapse_bounds c
  let A := ‖scalarDerivativeBCF [] (by simp)‖
  let ε := (1/3000 : ℝ) / (1+A)
  have hA : 0 ≤ A := norm_nonneg (scalarDerivativeBCF [] (by simp))
  have hden : 0 < 1+A := by positivity
  refine ⟨min r ε, lt_min hr (div_pos (by norm_num) hden), ?_⟩
  intro y p hy hyp z h N V
  obtain ⟨hlo, hhi, hN⟩ := hm y p hy (hyp.trans_le (min_le_left _ _)) z
  have hpos : h.PosDef := by
    have hI : ((2 : ℝ)⁻¹ • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul (by norm_num)
    simpa only [sub_add_cancel] using hlo.add hI
  have hp : ‖p‖ < ε := ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans_lt hyp).trans_le
    (min_le_right _ _)
  have hAε : A * ‖p‖ < 1/3000 := calc
    _ ≤ (1+A) * ‖p‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < _ := by rw [mul_comm]; exact (lt_div_iff₀ hden).mp hp
  have hNu : (realizeAux p).2.1 z ≤ 1/3000 := by
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, auxiliarySlot] using
      (realizeAux_pointwise p (true, none) z).trans hAε.le)
  have hV (j : Axis) : ‖V j‖ ≤ 1/3000 :=
    (realizeAux_pointwise p (true, some j) z).trans hAε.le
  have hVnorm : ‖V‖ ≤ 1/1000 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Axis => ℝ)]
    calc
      _ ≤ ∑ _j : Axis, (1/3000 : ℝ)^2 := Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hV j) 2
      _ ≤ _ := by norm_num [Finset.sum_const, nsmul_eq_mul]
  refine ⟨hpos, ⟨hN.le, ?_⟩, hVnorm, admSpatialPair_bounds_of_margins hlo hhi⟩
  dsimp [N]
  linarith only [hNu]

/-- The auxiliary and flow estimates supply all near-flat strip margins
on the matched wait, leaving an entrywise metric modulus as input. -/
theorem EinsteinFlow.waitMetric_nearFlatADM_of_modulus {c : Constants} (F : EinsteinFlow c) :
    ∃ r > (0 : ℝ), r ≤ F.size ∧
      ∀ {x : Realized c} (e : Canonical.Background x),
        e.flow = F.flow → e.lift = F.base.lift → e.small ≤ r → e.time ≤ F.time →
        ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
        ∀ {a b K : ℝ}, Icc a b ⊆ interior d i → 0 ≤ K →
        (∀ p q : Four, p.1 ∈ Icc a b → q.1 ∈ Icc a b → ∀ μ ν,
          |Canonical.waitMetric e d i p μ ν - Canonical.waitMetric e d i q μ ν| ≤ K * dist p q) →
        NearFlatADMStrip (Canonical.waitMetric e d i) (waitSpatialMetric e d i)
          (waitLapse e d i) (waitShift e d i) (Icc a b) (1296*K) := by
  obtain ⟨ρ, hρ, hmetrics⟩ := stationary_adm_nearFlat_bounds c
  obtain ⟨r, hr, hrF, hsmall⟩ := F.uniform_graph_entrance hρ
  refine ⟨r, hr, hrF, ?_⟩
  intro x e hf hl hre htime d i hd hi a b K hJ hK hmod
  let x₀ := Canonical.restart e d i
  obtain ⟨δ, hδ, hsize, _, hI, _, _⟩ := e.regularOpening hd hi
  have hx₀ : SmoothEnergy x₀ := (hd ⟨i,hi⟩).1
  have hδr : δ ∈ Ioc 0 r := ⟨hδ.1,hδ.2.trans hre⟩
  have hδF : δ ∈ Ioc 0 F.size := ⟨hδ.1,hδr.2.trans hrF⟩
  have hwithin {t : ℝ} (ht : t ∈ Icc a b) : |t| ≤ 4 * F.time / δ := by
    have hT := (div_le_div_of_nonneg_right htime hδ.1.le).trans (F.public_time hδ.1).le
    exact (abs_lt.mpr (hI (hJ ht))).le.trans hT
  have hsol := (F.solved x₀ hx₀ δ hsize (F.public_size hδF)).1
  have hseg : Canonical.segment e d i = F.flow x₀ := congrFun hf x₀
  have hm (p : Four) (hp : p.1 ∈ Icc a b) :
      (waitSpatialMetric e d i p).PosDef ∧
        (1/2 ≤ waitLapse e d i p ∧ waitLapse e d i p ≤ 2) ∧
        ‖waitShift e d i p‖ ≤ 1/1000 ∧
        ∀ u : Space3,
          (‖u‖/2)^2 ≤ admSpatialPair (waitSpatialMetric e d i p) (fun j => u j) (fun j => u j) ∧
          admSpatialPair (waitSpatialMetric e d i p) (fun j => u j) (fun j => u j) ≤ (2*‖u‖)^2 := by
    have h := hwithin hp
    simpa only [waitSpatialMetric, waitLapse, waitShift, hseg, hl, StationaryEnergy.lift] using
      hmetrics (F.flow x₀ p.1) (F.base.w (coordinates 2 (F.flow x₀ p.1)))
        (hsol.2 p.1 (abs_le.mp h)).2.1 (hsmall hx₀ hsize hδr h) p.2
  refine ⟨by positivity, fun _ _ => rfl, fun p hp => (hm p hp).1,
    fun p hp => (hm p hp).2.1, fun p hp => (hm p hp).2.2.1, fun p hp => (hm p hp).2.2.2, ?_⟩
  intro p q hp hq s hs u hu
  exact adm_trace_metric_modulus (J := Prod.fst ⁻¹' Icc a b) hK
    (fun p hp q hq => hmod p q hp hq) hp hq hs hu

end QG.Scalar.Fields
