import QG.Scalar.BlackHoles.Records.Memory.Flagged
import QG.Scalar.BlackHoles.Records.Memory.Leakage
import QG.Scalar.BlackHoles.Records.Memory.EntropyIso

/-! Endpoint entropy from a projection on the environment of a pure state. -/

noncomputable section
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel Recognition Witness

variable {H K L E : Hilbert}

/-- A pure split with a finite left factor has finite right entropy, even if
its ambient right factor is infinite-dimensional. -/
theorem pure_finite_left_entropy [FiniteDimensional ℂ H.E] (D : Split H K L)
    {ω : State L} {a : State H} {b : State K} (hω : Pure ω)
    (ha : Reduced D.left.pull ω a) (hb : Reduced D.right.pull ω b) :
    EntropyRead b (entropy a) := by
  obtain ⟨v, e, q, _, _, hq, hqm, haq, _, hnorm, hread⟩ := pure_schmidt D hω ha hb
  let n := Module.finrank ℂ H.E
  let w (i : Fin n) := schmidtSlice D v (e i)
  let S : Submodule ℂ K.E := Submodule.span ℂ (Set.range w)
  let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range w)
  let F : Hilbert := .mk S
  let V : Iso F K := S.subtypeₗᵢ
  let u (i : Fin n) : F.E := ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hVu (i : Fin n) : V (u i) = w i := rfl
  have hfixed (i : Fin n) : projector V (w i) = w i := by
    rw [← hVu i]
    change V (V.toContinuousLinearMap.adjoint (V (u i))) = V (u i)
    rw [adjointIso]
  have hproj : b.read (projector V) = 1 := by
    rw [hread]
    change (∑ i : Fin n, ⟪w i, projector V (w i)⟫_ℂ) = 1
    have hn (i : Fin n) : ‖w i‖ ^ 2 = q i := hnorm i
    simp only [hfixed, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, hn, ← Complex.ofReal_sum]
    exact_mod_cast hqm
  obtain ⟨b₀, hb₀⟩ := compressedState_of_read_projector V b hproj
  have hread₀ (T : Op F) : b₀.read T = ∑ i, ev (u i) T := by
    calc
      b₀.read T = b.read ((inverseChannel V b₀).pull T) := by
        rw [hb₀, inverseChannel_left]
      _ = ∑ i, ev (u i) T := by
        rw [hread]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ev (w i) ((inverseChannel V b₀).pull T) = _
        rw [← hVu i, ev, inverseChannel_on_range, V.inner_map_map]
        rfl
  have hqent : entropy a = ∑ i, entropyWeight (q i) :=
    entropyRead_unique (finiteEntropy a) (entropy_spectral a e q hq hqm haq)
  have hupper : entropy b₀ ≤ entropy a := by
    rw [hqent]
    simpa only [show ∀ i : Fin n, ‖u i‖ ^ 2 = q i from hnorm] using
      entropy_le_squares b₀ u hread₀
  have hright := (EntropyRead_isometry V hb₀ _).mpr (finiteEntropy b₀)
  have hlower := pure_vonNeumann_le_right D hω ha hb
  rw [(finiteEntropy a).2.2, hright.2.2] at hlower
  have heq := le_antisymm hupper ((ENNReal.ofReal_le_ofReal_iff hright.2.1).mp hlower)
  rwa [heq] at hright

private theorem entropy_eq_of_entropyRead {ρ : State K} {s : ℝ} (h : EntropyRead ρ s) :
    entropy ρ = s := by
  rw [entropy, h.2.2, ENNReal.toReal_ofReal h.2.1]

private theorem pure_marginal_readings (D : Split H K L) (v : L.E) (hv : ‖v‖ = 1) :
    ∃ (a : State H) (b : State K),
      (∀ T : Op H, a.read T = ev v (D.left.pull T)) ∧
      (∀ T : Op K, b.read T = ev v (D.right.pull T)) := by
  let ρ : State L := Density.pure v hv
  obtain ⟨a, ha⟩ := channelState D.left ρ
  obtain ⟨b, hb⟩ := channelState D.right ρ
  exact ⟨a, b, fun T => (ha T).symm.trans (pureRead v hv _),
    fun T => (hb T).symm.trans (pureRead v hv _)⟩

private theorem pure_vector_marginal_entropy [FiniteDimensional ℂ H.E] (D : Split H K L)
    (v : L.E) (hv : ‖v‖ = 1) {a : State H} {b : State K}
    (ha : ∀ T : Op H, a.read T = ev v (D.left.pull T))
    (hb : ∀ T : Op K, b.read T = ev v (D.right.pull T)) : EntropyRead b (entropy a) :=
  pure_finite_left_entropy D ⟨v, hv, pureRead v hv⟩
    (fun T => (ha T).trans (pureRead v hv _).symm)
    (fun T => (hb T).trans (pureRead v hv _).symm)

private theorem ev_projection_commute {P T : Op L} (hP : IsStarProjection P)
    (hPT : Commute P T) (v : L.E) : ev (P v) T = ⟪v, T (P v)⟫_ℂ := by
  have hIdem : P (P v) = P v := DFunLike.congr_fun hP.isIdempotentElem.eq v
  have hComm : P (T (P v)) = T (P (P v)) := DFunLike.congr_fun hPT.eq (P v)
  rw [ev, ← ContinuousLinearMap.adjoint_inner_right, hP.isSelfAdjoint.adjoint_eq, hComm, hIdem]

private theorem ev_projection {P : Op L} (hP : IsStarProjection P) (v : L.E) :
    ev v P = (‖P v‖ ^ 2 : ℝ) := by
  simpa only [ev, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] using
      (ev_projection_commute hP (Commute.one_right P) v).symm

/-- Squared norm of the rejected column equals its Born probability. -/
theorem environment_rejection_probability (D : Split H K L) (v : L.E) (P : Op K)
    (hP : IsStarProjection P) :
    ‖(1 - D.right.pull P) v‖ ^ 2 = (ev v (D.right.pull (1 - P))).re := by
  have hQ : IsStarProjection (D.right.pull P) := split_left_projection (swapLegs D) hP
  rw [map_sub, D.right.total, ev_projection hQ.one_sub v, Complex.ofReal_re]

private theorem ev_normalize_weight (v : L.E) (T : Op L) :
    (‖v‖ ^ 2 : ℝ) * ev (NormedSpace.normalize v) T = ev v T := by
  have h : (‖v‖ : ℂ) • NormedSpace.normalize v = v := by
    rw [Complex.coe_smul, NormedSpace.norm_smul_normalize]
  conv_rhs => rw [← h]
  simp only [ev, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_pow]
  ring

/-- Projection onto an environmental subspace. Both branch states are the
marginals of the explicitly normalized projected vectors. -/
theorem environment_projection_branches (D : Split H K L) (v : L.E) (hv : ‖v‖ = 1)
    (P : Op K) (hP : IsStarProjection P) :
    let Q := D.right.pull P
    let p := ‖(1 - Q) v‖ ^ 2
    let good := NormedSpace.normalize (Q v)
    let bad := NormedSpace.normalize ((1 - Q) v)
    0 < p → p < 1 →
    ∃ (ag ab : State H) (bg bb : State K),
      ‖good‖ = 1 ∧ ‖bad‖ = 1 ∧
      (∀ T : Op H, ag.read T = ev good (D.left.pull T)) ∧
      (∀ T : Op H, ab.read T = ev bad (D.left.pull T)) ∧
      (∀ T : Op K, bg.read T = ev good (D.right.pull T)) ∧
      (∀ T : Op K, bb.read T = ev bad (D.right.pull T)) ∧
      bg.read P = 1 ∧
      (∀ T : Op H, ev v (D.left.pull T) = ((1 - p : ℝ) : ℂ) * ag.read T + (p : ℂ) * ab.read T) := by
  dsimp only
  intro hp hp₁
  let Q := D.right.pull P
  let p := ‖(1 - Q) v‖ ^ 2
  let good := NormedSpace.normalize (Q v)
  let bad := NormedSpace.normalize ((1 - Q) v)
  have hQ : IsStarProjection Q := split_left_projection (swapLegs D) hP
  have hadd (T : Op L) : ⟪v, T (Q v)⟫_ℂ + ⟪v, T ((1 - Q) v)⟫_ℂ = ev v T := by
    rw [← inner_add_right, ← map_add, ← add_apply, add_sub_cancel, one_apply_eq_self]
    rfl
  have hmass : ‖Q v‖ ^ 2 = 1 - p := by
    have hs : ev v Q + ev v (1 - Q) = ev v 1 := by
      simpa only [one_apply_eq_self, ev] using hadd (1 : Op L)
    have hvone : ev v 1 = 1 := by simp [ev, inner_self_eq_norm_sq_to_K, hv]
    rw [ev_projection hQ v, ev_projection hQ.one_sub v, hvone] at hs
    have hr := congrArg Complex.re hs
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at hr
    dsimp only [p]
    linarith
  have hgood : ‖good‖ = 1 := NormedSpace.norm_normalize (by
    intro he
    rw [he, norm_zero, zero_pow (by decide)] at hmass
    exact hp₁.ne (by linarith only [hmass]))
  have hbad : ‖bad‖ = 1 := NormedSpace.norm_normalize (by
    intro he
    change 0 < ‖(1 - Q) v‖ ^ 2 at hp
    simp [he] at hp)
  obtain ⟨ag, bg, hag, hbg⟩ := pure_marginal_readings D good hgood
  obtain ⟨ab, bb, hab, hbb⟩ := pure_marginal_readings D bad hbad
  refine ⟨ag, ab, bg, bb, hgood, hbad, hag, hab, hbg, hbb, ?_, fun T => ?_⟩
  · have hfix : Q good = good := by
      change Q (‖Q v‖⁻¹ • (Q v)) = ‖Q v‖⁻¹ • (Q v)
      simp only [← Complex.coe_smul, map_smul,
        show Q (Q v) = Q v from DFunLike.congr_fun hQ.isIdempotentElem.eq v]
    rw [hbg]
    change ⟪good, Q good⟫_ℂ = 1
    simp [hfix, inner_self_eq_norm_sq_to_K, hgood]
  · change ev v (D.left.pull T) = ((1 - p : ℝ) : ℂ) * ag.read T + (p : ℂ) * ab.read T
    rw [hag, hab, ← hmass]
    change _ = (‖Q v‖ ^ 2 : ℝ) * ev (NormedSpace.normalize (Q v)) (D.left.pull T) +
      (‖(1 - Q) v‖ ^ 2 : ℝ) * ev (NormedSpace.normalize ((1 - Q) v)) (D.left.pull T)
    rw [ev_normalize_weight, ev_normalize_weight]
    have hc : Commute (D.left.pull T) Q := split_commute D T P
    have hc' : Commute (D.left.pull T) (1 - Q) := (Commute.one_right _).sub_right hc
    rw [ev_projection_commute hQ hc.symm, ev_projection_commute hQ.one_sub hc'.symm]
    exact (hadd (D.left.pull T)).symm

/-- The discarded branch costs at most the logarithm of the left dimension,
while the successful branch contributes its own finite complementary entropy. -/
theorem environment_projection_entropy [FiniteDimensional ℂ H.E]
    (D : Split H K L) (v : L.E) (hv : ‖v‖ = 1) (P : Op K) (hP : IsStarProjection P)
    {a : State H} {b : State K}
    (ha : ∀ T : Op H, a.read T = ev v (D.left.pull T))
    (hb : ∀ T : Op K, b.read T = ev v (D.right.pull T)) :
    let Q := D.right.pull P
    let p := ‖(1 - Q) v‖ ^ 2
    0 < p → p < 1 →
    ∃ (ag ab : State H) (bg bb : State K),
      (∀ T : Op K, bg.read T = ev (NormedSpace.normalize (Q v)) (D.right.pull T)) ∧
      bg.read P = 1 ∧ EntropyRead b (entropy a) ∧ EntropyRead bg (entropy ag) ∧
      EntropyRead bb (entropy ab) ∧
      entropy b ≤ binaryEntropy p + p * Real.log (Module.finrank ℂ H.E) + (1 - p) * entropy bg := by
  dsimp only
  intro hp hp₁
  let p := ‖(1 - D.right.pull P) v‖ ^ 2
  obtain ⟨ag, ab, bg, bb, hg, hbad, hag, hab, hbg, hbb, hproj, hmix⟩ :=
    environment_projection_branches D v hv P hP hp hp₁
  have hS := pure_vector_marginal_entropy D v hv ha hb
  have hSg := pure_vector_marginal_entropy D _ hg hag hbg
  have hSb := pure_vector_marginal_entropy D _ hbad hab hbb
  refine ⟨ag, ab, bg, bb, hbg, hproj, hS, hSg, hSb, ?_⟩
  change entropy b ≤ binaryEntropy p + p * Real.log (Module.finrank ℂ H.E) + (1 - p) * entropy bg
  rw [entropy_eq_of_entropyRead hS, entropy_eq_of_entropyRead hSg]
  have hcombo := (entropy_mixture (ρ := ag) (σ := ab) (τ := a) (p := p) ⟨hp.le, hp₁.le⟩
    (fun T => (ha T).trans (hmix T))).2
  have hfail := mul_le_mul_of_nonneg_left (entropy_le_log_rank (finiteEntropy ab)) hp.le
  unfold binaryEntropy
  linarith

/-- A state supported on a finite isometric band has entropy controlled by
its weight outside a given ray in that band. -/
theorem entropy_supported_clock_ray [FiniteDimensional ℂ E.E] (V : Iso E K) (b : State K)
    (hband : b.read (projector V) = 1) (z : E.E) (hz : ‖z‖ = 1)
    {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2)
    (hray : 1 - δ ≤ (b.read (outer (V z) (V z))).re) :
    entropy b ≤ binaryEntropy δ + δ * Real.log (Module.finrank ℂ E.E) := by
  obtain ⟨c, hc⟩ := compressedState_of_read_projector V b hband
  have houter : isometry V (outer (V z) (V z)) = outer z z := by
    apply ContinuousLinearMap.ext
    intro y
    change V.toContinuousLinearMap.adjoint (outer (V z) (V z) (V y)) = outer z z y
    simp only [outer, InnerProductSpace.rankOne_apply, V.inner_map_map, map_smul, adjointIso]
  rw [hc, houter] at hray
  unfold entropy
  rw [vonNeumann_isometry V hc]
  exact entropy_small_leak c z hz hδ hhalf hray

/-- The two-leak estimate uses the left dimension on rejection and only the
finite clock-band dimension on success. The ambient environment can be infinite. -/
theorem environment_clock_entropy [FiniteDimensional ℂ H.E] [FiniteDimensional ℂ E.E]
    (D : Split H K L) (v : L.E) (hv : ‖v‖ = 1) (V : Iso E K)
    {a : State H} {b : State K}
    (ha : ∀ T : Op H, a.read T = ev v (D.left.pull T))
    (hb : ∀ T : Op K, b.read T = ev v (D.right.pull T))
    (z : E.E) (hz : ‖z‖ = 1) {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) :
    let Q := D.right.pull (projector V)
    let p := ‖(1 - Q) v‖ ^ 2
    p < 1 →
    1 - δ ≤ (ev (NormedSpace.normalize (Q v)) (D.right.pull (outer (V z) (V z)))).re →
    EntropyRead b (entropy a) ∧
    entropy b ≤ binaryEntropy p + p * Real.log (Module.finrank ℂ H.E) +
      binaryEntropy δ + δ * Real.log (Module.finrank ℂ E.E) := by
  dsimp only
  intro hp₁ hray
  let Q := D.right.pull (projector V)
  by_cases hp : 0 < ‖(1 - Q) v‖ ^ 2
  · obtain ⟨_, _, bg, _, hbg, hproj, hS, _, _, hbound⟩ :=
      environment_projection_entropy D v hv (projector V) (projector_star V) ha hb hp hp₁
    have hRay := entropy_supported_clock_ray V bg hproj z hz hδ hhalf
      (by rw [hbg]; exact hray)
    have hmul := mul_le_of_le_one_left (b := entropy bg) ENNReal.toReal_nonneg
      (sub_le_self (1 : ℝ) hp.le)
    exact ⟨hS, by linarith⟩
  · have hzero : (1 - Q) v = 0 := norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm (le_of_not_gt hp) (sq_nonneg _)))
    have hfixed : Q v = v := (sub_eq_zero.mp hzero).symm
    have hnormalized : NormedSpace.normalize (Q v) = v := by
      simp [hfixed, NormedSpace.normalize, hv]
    have hproj : b.read (projector V) = 1 := by
      rw [hb]
      change ⟪v, Q v⟫_ℂ = 1
      simp [hfixed, inner_self_eq_norm_sq_to_K, hv]
    have hRay := entropy_supported_clock_ray V b hproj z hz hδ hhalf (by
      rw [hb]
      change 1 - δ ≤ (ev (NormedSpace.normalize (Q v))
        (D.right.pull (outer (V z) (V z)))).re at hray
      rwa [hnormalized] at hray)
    refine ⟨pure_vector_marginal_entropy D v hv ha hb, ?_⟩
    change entropy b ≤ binaryEntropy (‖(1 - Q) v‖ ^ 2) +
      ‖(1 - Q) v‖ ^ 2 * Real.log (Module.finrank ℂ H.E) +
      binaryEntropy δ + δ * Real.log (Module.finrank ℂ E.E)
    simpa [hzero, binaryEntropy, entropyWeight] using hRay

end QG.Scalar.Records
