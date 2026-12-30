import QG.Scalar.Scattering.Radial.FockRadialAssembly
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Analysis.Calculus.MeanValue

/-! Finite packet nets on a separated compact momentum support. -/

noncomputable section
open Filter MeasureTheory Set BoundedContinuousFunction
open scoped NNReal

namespace QG.Scalar.Scattering
open ScalarModel

private theorem smoothPackets_uniform_net {n : ℕ} {c : Constants}
    {P : Set (Shell n)} {F : Set (Sector n)} (hP : IsCompact P)
    (hF : SmoothPackets c F P) (η : ℝ) (hη : 0 < η) :
    ∃ G : Set (Sector n), G.Finite ∧ G ⊆ F ∧
      ∀ u ∈ F, ∃ v ∈ G, ∀ k ∈ P, ∀ i, ‖u k i - v k i‖ ≤ η := by
  classical
  let : CompactSpace P := isCompact_iff_compactSpace.mp hP
  obtain ⟨B, hB⟩ := hF.2 0
  obtain ⟨D, hD⟩ := hF.2 1
  let L : ℝ≥0 := ⟨max D 0, le_max_right _ _⟩
  have hSize (u : F) (k : Shell n) : ‖u.val k‖ ≤ max B 0 := by
    refine (pi_norm_le_iff_of_nonneg (le_max_right B 0)).mpr fun i => ?_
    exact (by simpa only [norm_iteratedFDeriv_zero] using hB u.val u.property i k
      : ‖u.val k i‖ ≤ B).trans (le_max_left _ _)
  have hLip (u : F) (i : Spins n) : LipschitzWith L (fun k : Shell n => u.val k i) := by
    refine lipschitzWith_of_nnnorm_fderiv_le
      (((hF.1 u.val u.property).2.2 i 1).differentiable (by norm_num)) fun k => ?_
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ (fun y : Shell n => u.val y i) k‖ ≤ max D 0
    rw [← norm_iteratedFDeriv_one]
    exact (hD u.val u.property i k).trans (le_max_left _ _)
  let profile (u : F) : P →ᵇ (Spins n → ℂ) :=
    ofNormedAddCommGroup (fun k => u.val k.val)
      (continuous_pi fun i => (hLip u i).continuous.comp continuous_subtype_val)
      (max B 0) (fun k => hSize u k.val)
  let A := range profile
  have hRange (f : P →ᵇ (Spins n → ℂ)) (k : P) (hf : f ∈ A) :
      f k ∈ Metric.closedBall 0 (max B 0) := by
    obtain ⟨u, rfl⟩ := hf
    change dist (u.val k.val) 0 ≤ max B 0
    simpa only [dist_zero_right] using hSize u k.val
  have hEqui : Equicontinuous ((↑) : A → P → (Spins n → ℂ)) := by
    apply (LipschitzWith.uniformEquicontinuous _ L ?_).equicontinuous
    intro f
    obtain ⟨u, hu⟩ := f.property
    rw [← hu]
    refine LipschitzWith.of_dist_le_mul fun k l => ?_
    exact (dist_pi_le_iff (mul_nonneg L.coe_nonneg dist_nonneg)).mpr
      (fun i => (hLip u i).dist_le_mul k.val l.val)
  have hCompact : IsCompact (closure A) :=
    arzela_ascoli _ (isCompact_closedBall _ _) _ hRange hEqui
  have hTotal : TotallyBounded A := hCompact.totallyBounded.subset subset_closure
  obtain ⟨Q, hQA, hQ, hCover⟩ := Metric.finite_approx_of_totallyBounded hTotal η hη
  let := hQ.fintype
  choose rep hrep using fun w : Q => hQA w.property
  refine ⟨range (fun w : Q => (rep w).val), finite_range _, ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact (rep w).property
  · intro u hu
    obtain ⟨w, hw, hDist⟩ := mem_iUnion₂.mp (hCover (mem_range_self (⟨u, hu⟩ : F)))
    let z : Q := ⟨w, hw⟩
    refine ⟨(rep z).val, mem_range_self z, fun k hk i => ?_⟩
    have hProfile : dist (profile ⟨u, hu⟩) (profile (rep z)) < η := by
      rw [hrep z]
      exact hDist
    rw [← dist_eq_norm]
    exact (dist_le_pi_dist (profile ⟨u, hu⟩ ⟨k, hk⟩) (profile (rep z) ⟨k, hk⟩) i).trans
      ((dist_coe_le_dist (⟨k, hk⟩ : P)).trans hProfile.le)

/-- Smooth packets with common compact momentum support separated from zero in
each leg admit a finite net in the ordered Cartesian sector norm, using volume
on `Shell n` and summing over `Spins n`. The representatives lie in `F`, and
one net works for all of `F` at each positive tolerance. -/
theorem smoothPackets_finite_net {n : ℕ} {c : Constants} {P : Set (Shell n)}
    {F : Set (Sector n)} (hP : IsCompact P) {δ : ℝ} (hδ : 0 < δ)
    (hlegs : ∀ k ∈ P, ∀ j, δ ≤ ‖k j‖) (hF : SmoothPackets c F P)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ G : Set (Sector n), G.Finite ∧ G ⊆ F ∧
      ∀ u ∈ F, ∃ v ∈ G, normSector (cartesian c (u-v)) < ε := by
  classical
  let P' := (fun k : Shell n => c.hbar • k) ⁻¹' P
  have hP' : IsCompact P' := by
    let e : Shell n ≃ₜ Shell n := Homeomorph.smulOfNeZero c.hbar c.quantum.ne'
    change IsCompact (e ⁻¹' P)
    rw [← e.image_symm]
    exact hP.image e.symm.continuous
  let J := Real.sqrt ((2 * Real.pi)^3 * 2 * δ / c.hbar^3)
  have hJ : 0 < J := Real.sqrt_pos.2 (by positivity [Real.pi_pos, c.quantum])
  have hJac (k : Shell n) (hk : k ∈ P') : J^n ≤ jac c (c.hbar • k) := by
    calc
      J^n = ∏ _j : Fin n, J := by simp
      _ ≤ _ := by
        unfold jac
        refine Finset.prod_le_prod₀ (fun _ _ => hJ.le) fun j _ => ?_
        apply Real.sqrt_le_sqrt
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hlegs _ hk j)
          (by positivity [Real.pi_pos])) (by positivity [c.quantum])
  let C := Real.sqrt ((Fintype.card (Spins n) : ℝ) * volume.real P')
  let scale := ε / (C+1)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hScale : 0 < scale := div_pos hε (by linarith)
  obtain ⟨G, hG, hGF, hNet⟩ :=
    smoothPackets_uniform_net hP hF (scale * J^n) (mul_pos hScale (pow_pos hJ _))
  refine ⟨G, hG, hGF, fun u hu => ?_⟩
  obtain ⟨v, hv, hUV⟩ := hNet u hu
  refine ⟨v, hv, ?_⟩
  let w := cartesian c (u-v)
  have hPoint (k : Shell n) (hk : k ∈ P') (i : Spins n) : ‖w k i‖ ≤ scale := by
    have hPos := (pow_pos hJ n).trans_le (hJac k hk)
    change ‖((u-v) (c.hbar • k) i) / (jac c (c.hbar • k) : ℂ)‖ ≤ scale
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hPos.le, div_le_iff₀ hPos]
    exact (hUV _ hk i).trans (mul_le_mul_of_nonneg_left (hJac k hk) hScale.le)
  have hLp (i : Spins n) : MemLp (fun k => w k i) 2 volume := by
    simp only [w, cartesian, Pi.sub_apply, sub_div]
    exact ((hF.1 u hu).2.1.1 i).sub ((hF.1 v (hGF hv)).2.1.1 i)
  let R := (Fintype.card (Spins n) : ℝ) * scale^2
  have hBound : ∀ᵐ k ∂(volume : Measure (Shell n)),
      (∑ i : Spins n, ‖w k i‖^2) ≤ P'.indicator (fun _ => R) k := by
    let hS := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) c.quantum.ne'
    filter_upwards [hS.ae (hF.1 u hu).1.2, hS.ae (hF.1 v (hGF hv)).1.2] with k hu₀ hv₀
    by_cases hk : k ∈ P'
    · rw [indicator_of_mem hk]
      calc
        _ ≤ ∑ _ : Spins n, scale^2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hPoint k hk i) _
        _ = R := by simp [R]
    · rw [indicator_of_notMem hk]
      simp [w, cartesian, hu₀ hk, hv₀ hk]
  have hIntegrable : Integrable (P'.indicator (fun _ => R)) :=
    (integrableOn_const hP'.measure_lt_top.ne).integrable_indicator hP'.measurableSet
  have hNorm : normSector w ≤ Real.sqrt (R * volume.real P') := by
    rw [normSector, sectorInner_diag_re]
    apply Real.sqrt_le_sqrt
    exact (integral_mono_ae
      (integrable_finsetSum _ fun i _ => (hLp i).integrable_norm_pow (by decide))
      hIntegrable hBound).trans_eq (by
        rw [integral_indicator hP'.measurableSet, setIntegral_const, smul_eq_mul, mul_comm])
  have hEq : Real.sqrt (R * volume.real P') = scale * C := by
    unfold R C
    rw [show (Fintype.card (Spins n) : ℝ) * scale^2 * volume.real P' =
      scale^2 * ((Fintype.card (Spins n) : ℝ) * volume.real P') by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hScale.le]
  refine (hNorm.trans_eq hEq).trans_lt ?_
  unfold scale
  rw [div_mul_eq_mul_div, div_lt_iff₀ (show 0 < C+1 by linarith)]
  rw [mul_add, mul_one]
  exact lt_add_of_pos_right _ hε

end QG.Scalar.Scattering
