import QG.Scalar.Geometry.Flow.ReadingBilinear

/-! Identification with the scalar finite-plane Hessian under local
order-zero coordinate regularity on the actual solved family. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.EinsteinFlow
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1700000

private theorem mixed_deriv_of_c2 {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : E → Y} (hg : ContDiffAt ℝ 2 g 0) (q r : E) :
    HasDerivAt (fun h : ℝ => deriv (fun k : ℝ => g (h • q + k • r)) 0)
      (iteratedFDeriv ℝ 2 g 0 ![q, r]) 0 := by
  have hq : HasDerivAt (fun h : ℝ => h • q) q 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const q
  have hF := hg.fderiv_right (m := 1) (by norm_num)
  have hd := (hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hq
    ((zero_smul ℝ q).symm)
  let A := ContinuousLinearMap.apply ℝ Y r
  have hp := A.hasFDerivAt.comp_hasDerivAt 0 hd
  rw [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
  apply hp.congr_of_eventuallyEq
  have hline : Tendsto (fun h : ℝ => h • q) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using hq.continuousAt.tendsto
  filter_upwards [hline.eventually (hg.eventually (by norm_num))] with h hh
  have hr : HasDerivAt (fun k : ℝ => h • q + k • r) r 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const r).const_add (h • q)
  exact ((hh.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hr
    (by simp only [zero_smul, add_zero])).deriv

private theorem plane_flow_smooth {c : Constants} (F : EinsteinFlow c) {δ t : ℝ} {x : Amp}
    (hδ : δ ∈ Ioc 0 F.size) (hx : SmoothEnergy x) (hb : xNorm 6 x ≤ δ)
    (ht : |t| ≤ F.time / δ) {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, SmoothEnergy (v i)) :
    ∀ᶠ p : Fin n → ℝ in 𝓝 0, SmoothEnergy (F.flow (x + ∑ i, p i • v i) t) := by
  let φ (p : Fin n → ℝ) := xNorm 6 x + ∑ i, |p i| * xNorm 6 (v i)
  have hc : Continuous φ := by unfold φ; fun_prop
  have hsmall : φ 0 < 2 * δ := by
    simpa [φ] using hb.trans_lt (by linarith [hδ.1] : δ < 2 * δ)
  have hδ₂ : 2 * δ ∈ Ioc 0 (2 * F.size) :=
    ⟨mul_pos zero_lt_two hδ.1, mul_le_mul_of_nonneg_left hδ.2 zero_le_two⟩
  have htt : |t| ≤ 4 * F.time / (2 * δ) := ht.trans (by
    rw [div_le_div_iff₀ hδ.1 hδ₂.1]
    nlinarith only [mul_pos F.sizes.2.1 hδ.1])
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hsmall)] with p hp
  exact ((F.solved _ (fun m => (energyPlane (hx m) (fun i => hv i m) p).1)
    _ ((energyPlane (hx 6) (fun i => hv i 6) p).2.2.trans hp.le) hδ₂).1.2 t
      (abs_le.mp htt)).2.1

private theorem energy_plane_two_lines {n : ℕ} (x : Amp) (v : Fin n → Amp)
    (q r : Fin n → ℝ) (h k : ℝ) :
    x + ∑ i, (h • q + k • r) i • v i =
      x + h • (∑ i, q i • v i) + k • (∑ i, r i • v i) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
    Finset.smul_sum, smul_smul, add_assoc]

/-- The two second-reading conclusions in `RegularFlow.Jets` follow on the
same signed slab once the order-zero solution coordinates are locally
`C²` on smooth finite planes. At physical constants `units` the ray is
definitionally the canonical `RegularFlow.ray`. -/
theorem reading_second_of_plane_c2 {c : Constants} (F : EinsteinFlow c) :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧
    ∀ {δ : ℝ}, δ ∈ Ioc 0 d → ∃ C : Amp → ℝ, (∀ b, 0 ≤ C b) ∧
      ∀ {x : Amp} {t : ℝ}, SmoothEnergy x → xNorm 6 x ≤ δ → |t| ≤ τ / δ →
        (∀ n (v : Fin n → Amp), (∀ i, SmoothEnergy (v i)) →
          ContDiffAt ℝ 2 (fun p : Fin n → ℝ =>
            coordinates 0 (F.flow (x + ∑ i, p i • v i) t)) 0) →
        ∀ b, Annular b → ∃ L : Bilinear, ‖L‖ ≤ C b ∧
          (∀ v, Amplitude v → SmoothEnergy (toEnergy c v) →
            let f := fun h : ℝ => ell c b (F.flow (x + h • toEnergy c v) t)
            ContDiffAt ℝ 2 f 0 ∧ iteratedDeriv 2 f 0 =
              L (coordinates 6 (toEnergy c v)) (coordinates 6 (toEnergy c v))) ∧
          ∀ n (v : Fin n → Amp), (∀ i, SmoothEnergy (v i)) →
            let f := fun p : Fin n → ℝ => ell c b (F.flow (x + ∑ i, p i • v i) t)
            ContDiffAt ℝ 2 f 0 ∧ ∀ q r : Fin n → ℝ,
              iteratedFDeriv ℝ 2 f 0 ![q, r] =
                L (coordinates 6 (∑ i, q i • v i)) (coordinates 6 (∑ i, r i • v i)) := by
  obtain ⟨d, hd, hdF, τ, hτ, hτF, H⟩ := F.reading_second_extension
  refine ⟨d, hd, hdF, τ, hτ, hτF, ?_⟩
  intro δ hδ
  obtain ⟨C, hC, HE⟩ := H hδ
  refine ⟨C, hC, ?_⟩
  intro x t hx hb ht hreg b hbA
  obtain ⟨L, hL, hmatch⟩ := HE hx hb ht b hbA
  have hδF : δ ∈ Ioc 0 F.size := ⟨hδ.1, hδ.2.trans hdF⟩
  have htF := ht.trans (div_le_div_of_nonneg_right hτF hδ.1.le)
  have hplane (n : ℕ) (v : Fin n → Amp) (hv : ∀ i, SmoothEnergy (v i)) :
      let f := fun p : Fin n → ℝ => ell c b (F.flow (x + ∑ i, p i • v i) t)
      ContDiffAt ℝ 2 f 0 ∧ ∀ q r : Fin n → ℝ,
        iteratedFDeriv ℝ 2 f 0 ![q, r] =
          L (coordinates 6 (∑ i, q i • v i)) (coordinates 6 (∑ i, r i • v i)) := by
    let g (p : Fin n → ℝ) := coordinates 0 (F.flow (x + ∑ i, p i • v i) t)
    let f (p : Fin n → ℝ) := ell c b (F.flow (x + ∑ i, p i • v i) t)
    let P := annularPhase c b
    have hg : ContDiffAt ℝ 2 g 0 := hreg n v hv
    have hEq : f =ᶠ[𝓝 0] P ∘ g := by
      filter_upwards [F.plane_flow_smooth hδF hx hb htF hv] with p hp
      exact (annularPhase_coordinates c hbA (hp 0)).symm
    change ContDiffAt ℝ 2 f 0 ∧ _
    refine ⟨(P.contDiff.contDiffAt.comp 0 hg).congr_of_eventuallyEq hEq, ?_⟩
    intro q r
    let a := ∑ i, q i • v i
    let w := ∑ i, r i • v i
    have ha : SmoothEnergy a := fun m =>
      (coordinates_sum Finset.univ (fun i => x_smul (q i) (hv i m))).1
    have hw : SmoothEnergy w := fun m =>
      (coordinates_sum Finset.univ (fun i => x_smul (r i) (hv i m))).1
    obtain ⟨u, hu, hd, he⟩ := hmatch ha hw
    have hder := mixed_deriv_of_c2 hg q r
    simp only [g, energy_plane_two_lines] at hder
    have hu' := hder.unique hd
    have hEq₂ := (hEq.iteratedFDeriv (𝕜 := ℝ) 2).self_of_nhds
    change iteratedFDeriv ℝ 2 f 0 ![q, r] = _
    have hcomp := P.iteratedFDeriv_comp_left hg (i := 2) (by norm_num)
    rw [hEq₂, hcomp]
    change P (iteratedFDeriv ℝ 2 g 0 ![q, r]) = _
    rw [hu', annularPhase_coordinates c hbA (hu 0)]
    exact he
  refine ⟨L, hL, ?_, hplane⟩
  intro v _ hv
  let a := toEnergy c v
  let g (p : Fin 1 → ℝ) := ell c b (F.flow (x + ∑ i, p i • a) t)
  let f (h : ℝ) := ell c b (F.flow (x + h • a) t)
  let q : Fin 1 → ℝ := fun _ => 1
  have hg : ContDiffAt ℝ 2 g 0 := (hplane 1 (fun _ => a) (fun _ => hv)).1
  have he (h : ℝ) : g (fun _ => h) = f h := by simp [g, f]
  have hconst : ContDiffAt ℝ 2 (fun h : ℝ => fun _ : Fin 1 => h) 0 := by fun_prop
  have hreg' : ContDiffAt ℝ 2 f 0 := by
    have h := hg.comp 0 hconst
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun h => (he h).symm)
  have hd := mixed_deriv_of_c2 hg q q
  have hfun (h : ℝ) : (fun k : ℝ => g (h • q + k • q)) = fun k => f (h + k) := by
    funext k
    rw [← he (h+k)]
    congr 1
    funext i
    simp [q]
  simp_rw [hfun, deriv_comp_const_add, add_zero] at hd
  change ContDiffAt ℝ 2 f 0 ∧ iteratedDeriv 2 f 0 = _
  refine ⟨hreg', ?_⟩
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hd.deriv]
  simpa only [g, a, Fin.sum_univ_one, q, one_smul] using
    (hplane 1 (fun _ => a) (fun _ => hv)).2 q q

end QG.Scalar.Geometry.EinsteinFlow
