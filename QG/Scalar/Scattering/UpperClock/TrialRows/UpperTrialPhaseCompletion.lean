import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialInducedCuts
import Mathlib.Analysis.Normed.Operator.Completeness

/-! Full output comparison for asymptotically isometric phase realizations. -/

noncomputable section
open Filter Set QG.ScalarModel
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering

variable {ι : Type*} {l : Filter ι} {G H G' H' : Hilbert}

/-- A linear choice of realizing families for the Hilbert completion at one
signed time end. A realization at a fixed time need not be bounded. -/
structure PhaseRealization (l : Filter ι) (G H : Hilbert) where
  family : ι → G.E →ₗ[ℂ] H.E
  inner_tendsto : ∀ v w, Tendsto (fun t => ⟪family t v, family t w⟫_ℂ) l (𝓝 ⟪v, w⟫_ℂ)

namespace PhaseRealization

open private realizingNorm from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialInducedCuts

variable (J : PhaseRealization l G H) (K : PhaseRealization l G' H')

theorem norm_tendsto (v : G.E) : Tendsto (fun t => ‖J.family t v‖) l (𝓝 ‖v‖) :=
  realizingNorm J.family J.inner_tendsto v

/-- The physical output of `C` on a realizing family approaches a realization
of the induced output `A`. The target Hilbert can differ from the source. -/
def Intertwines (C : H.E →L[ℂ] H'.E) (A : G.E →L[ℂ] G'.E) : Prop :=
  ∀ v, Tendsto (fun t => ‖C (J.family t v) - K.family t (A v)‖) l (𝓝 0)

/-- Approximation of full physical outputs by finite output compressions.
For each fixed input and accuracy the estimate is eventually uniform at the
signed time end once the compression is sufficiently large. -/
def OutputTails (C : H.E →L[ℂ] H'.E) (D : ℕ → H.E →L[ℂ] H'.E) : Prop :=
  ∀ v ε, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ t in l, ‖C (J.family t v) - D n (J.family t v)‖ ≤ ε

private theorem norm_sub_triangle {L : Hilbert} (x y z : L.E) :
    ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

/-- A finite-input comparison on a dense coefficient subspace extends to the
whole completion. The approximating phase families use the same realizing maps
on both inputs, so only their asymptotic Hilbert norms enter the bound. -/
theorem intertwines_of_dense {S : Set G.E} (hS : Dense S)
    (C : H.E →L[ℂ] H'.E) (A : G.E →L[ℂ] G'.E)
    (hCore : ∀ v ∈ S, Tendsto (fun t => ‖C (J.family t v) - K.family t (A v)‖) l (𝓝 0)) :
    J.Intertwines K C A := by
  intro v
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := ‖C‖ + ‖A‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := ε / (4 * M)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨u, hu, hvu⟩ := Metric.mem_closure_iff.mp (hS v) δ hδ
  rw [dist_eq_norm] at hvu
  have hk : ‖A (v - u)‖ < (‖A‖ + 1) * δ := by
    refine (A.le_opNorm _).trans_lt ?_
    nlinarith [mul_le_mul_of_nonneg_left hvu.le (norm_nonneg A)]
  filter_upwards [(J.norm_tendsto (v - u)).eventually_lt_const hvu,
    (hCore u hu).eventually_lt_const (show 0 < ε / 4 by positivity),
    (K.norm_tendsto (A (v - u))).eventually_lt_const hk] with t hJ hErr hK
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hC := C.le_opNorm (J.family t (v - u))
  rw [map_sub, map_sub] at hC hK
  have h₁ := norm_sub_triangle (C (J.family t v)) (C (J.family t u)) (K.family t (A v))
  have h₂ := norm_sub_triangle (C (J.family t u)) (K.family t (A u)) (K.family t (A v))
  rw [norm_sub_rev (K.family t (A u)) (K.family t (A v))] at h₂
  rw [map_sub] at hJ
  have ht : M * δ = ε / 4 := by dsimp [δ]; field_simp
  dsimp [M] at ht
  nlinarith [mul_le_mul_of_nonneg_left hJ.le (norm_nonneg C)]

/-- A uniformly bounded output compression needs a vanishing omitted-output
estimate only on the dense input core. -/
theorem outputTails_of_dense {S : Set G.E} (hS : Dense S)
    (C : H.E →L[ℂ] H'.E) (D : ℕ → H.E →L[ℂ] H'.E) {M : ℝ}
    (hBound : ∀ n, ‖D n‖ ≤ M)
    (hCore : ∀ v ∈ S, ∀ ε, 0 < ε →
      ∀ᶠ n in atTop, ∀ᶠ t in l, ‖C (J.family t v) - D n (J.family t v)‖ ≤ ε) :
    J.OutputTails C D := by
  intro v ε hε
  have hM : 0 ≤ M := (norm_nonneg (D 0)).trans (hBound 0)
  let L := ‖C‖ + M + 1
  have hL : 0 < L := by dsimp [L]; positivity
  let δ := ε / (4 * L)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨u, hu, hvu⟩ := Metric.mem_closure_iff.mp (hS v) δ hδ
  rw [dist_eq_norm] at hvu
  filter_upwards [hCore u hu (ε / 4) (by positivity)] with n hn
  filter_upwards [hn, (J.norm_tendsto (v - u)).eventually_lt_const hvu] with t hCore' hJ
  have hC := C.le_opNorm (J.family t (v - u))
  have hD := (D n).le_of_opNorm_le (hBound n) (J.family t (v - u))
  rw [map_sub, map_sub] at hC hD
  rw [map_sub] at hJ
  have h₁ := norm_sub_triangle (C (J.family t v)) (C (J.family t u)) (D n (J.family t v))
  have h₂ := norm_sub_triangle (C (J.family t u)) (D n (J.family t u)) (D n (J.family t v))
  rw [norm_sub_rev (D n (J.family t u)) (D n (J.family t v))] at h₂
  have ht : L * δ = ε / 4 := by dsimp [δ]; field_simp
  dsimp [L] at ht
  nlinarith [mul_le_mul_of_nonneg_left hJ.le (norm_nonneg C), mul_le_mul_of_nonneg_left hJ.le hM]

/-- A squared omitted-output estimate with a vanishing rate suffices on
each finite-input vector. A positive count moment can supply this estimate
with its vector-dependent constant. -/
theorem outputTails_of_dense_sqBound {S : Set G.E} (hS : Dense S)
    (C : H.E →L[ℂ] H'.E) (D : ℕ → H.E →L[ℂ] H'.E) {M : ℝ}
    (hBound : ∀ n, ‖D n‖ ≤ M) (rate : ℕ → ℝ) (hRate : Tendsto rate atTop (𝓝 0))
    (hCore : ∀ v ∈ S, ∃ c : ℝ, ∀ n,
      ∀ᶠ t in l, ‖C (J.family t v) - D n (J.family t v)‖ ^ 2 ≤ c * rate n) :
    J.OutputTails C D := by
  apply J.outputTails_of_dense hS C D hBound
  intro v hv ε hε
  obtain ⟨c, hc⟩ := hCore v hv
  have h : Tendsto (fun n => c * rate n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hRate.const_mul c
  filter_upwards [h.eventually_lt_const (sq_pos_of_pos hε)] with n hn
  filter_upwards [hc n] with t ht
  nlinarith [norm_nonneg (C (J.family t v) - D n (J.family t v))]

private theorem norm_le_of_intertwines [l.NeBot] {C : H.E →L[ℂ] H'.E}
    {A : G.E →L[ℂ] G'.E} (h : J.Intertwines K C A) : ‖A‖ ≤ ‖C‖ := by
  apply A.opNorm_le_bound (norm_nonneg C)
  intro v
  have hbound (t : ι) : ‖K.family t (A v)‖ ≤
      ‖C‖ * ‖J.family t v‖ + ‖C (J.family t v) - K.family t (A v)‖ := by
    have h₁ := C.le_opNorm (J.family t v)
    have h₂ := norm_sub_le (C (J.family t v)) (C (J.family t v) - K.family t (A v))
    rw [sub_sub_cancel] at h₂
    exact h₂.trans (add_le_add h₁ le_rfl)
  have hlim := le_of_tendsto_of_tendsto' (K.norm_tendsto (A v))
    (((J.norm_tendsto v).const_mul ‖C‖).add (h v)) hbound
  simpa only [add_zero] using hlim

/-- Uniform finite output comparisons and physical output tails construct a
bounded induced action on the completion, with covariance for the full output. -/
theorem exists_fullOutput_intertwining [l.NeBot] (C : H.E →L[ℂ] H'.E)
    (D : ℕ → H.E →L[ℂ] H'.E) (B : ℕ → G.E →L[ℂ] G'.E) {M : ℝ}
    (hBound : ∀ n, ‖D n‖ ≤ M) (hFinite : ∀ n, J.Intertwines K (D n) (B n))
    (hTails : J.OutputTails C D) :
    ∃ A : G.E →L[ℂ] G'.E, ‖A‖ ≤ ‖C‖ ∧ J.Intertwines K C A ∧
      ∀ v, Tendsto (fun n => B n v) atTop (𝓝 (A v)) := by
  have hCauchy (v : G.E) : CauchySeq fun n => B n v := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let δ := ε / 5
    have hδ : 0 < δ := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hTails v δ hδ)
    refine ⟨N, fun n hn m hm => ?_⟩
    have hb : ∀ᶠ t in l, ‖K.family t (B n v - B m v)‖ ≤ 4 * δ := by
      filter_upwards [hN n hn, hN m hm, (hFinite n v).eventually_lt_const hδ,
        (hFinite m v).eventually_lt_const hδ] with t htn htm hfn hfm
      rw [map_sub]
      have hTri (x y z : H'.E) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
        simpa only [dist_eq_norm] using dist_triangle x y z
      have e₁ := hTri (K.family t (B n v)) (D n (J.family t v)) (C (J.family t v))
      have e₂ := hTri (C (J.family t v)) (D m (J.family t v)) (K.family t (B m v))
      rw [norm_sub_rev (K.family t (B n v)) (D n (J.family t v)),
        norm_sub_rev (D n (J.family t v)) (C (J.family t v))] at e₁
      exact (hTri _ (C (J.family t v)) _).trans (by linarith)
    rw [dist_eq_norm]
    exact (le_of_tendsto (K.norm_tendsto _) hb).trans_lt (by dsimp [δ]; linarith)
  choose f hf using fun v => cauchySeq_tendsto_of_complete (hCauchy v)
  have hRange : Bornology.IsBounded (Set.range B) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (J.norm_le_of_intertwines K (hFinite n)).trans (hBound n)
  let A := ContinuousLinearMap.ofTendstoOfBoundedRange f B (tendsto_pi_nhds.mpr hf) hRange
  have hStrong (v : G.E) : Tendsto (fun n => B n v) atTop (𝓝 (A v)) := hf v
  have hFull : J.Intertwines K C A := by
    intro v
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := ε / 4
    have hδ : 0 < δ := by positivity
    have hA : ∀ᶠ n in atTop, ‖B n v - A v‖ < δ := by
      simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp (hStrong v) δ hδ)
    obtain ⟨n, hn, hTail⟩ := (hA.and (hTails v δ hδ)).exists
    have hK := (K.norm_tendsto (B n v - A v)).eventually_lt_const hn
    filter_upwards [hTail, (hFinite n v).eventually_lt_const hδ, hK] with t ht hF hR
    rw [map_sub] at hR
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hTri (x y z : H'.E) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
      simpa only [dist_eq_norm] using dist_triangle x y z
    have h₁ := hTri (C (J.family t v)) (D n (J.family t v)) (K.family t (A v))
    have h₂ := hTri (D n (J.family t v)) (K.family t (B n v)) (K.family t (A v))
    dsimp [δ] at *
    linarith
  exact ⟨A, J.norm_le_of_intertwines K hFull, hFull, hStrong⟩

private theorem inner_tendsto_of_intertwines {C : H.E →L[ℂ] H'.E}
    {A : G.E →L[ℂ] G'.E} (h : J.Intertwines K C A) (v : G.E) (w : G'.E) :
    Tendsto (fun t => ⟪K.family t w, C (J.family t v)⟫_ℂ) l (𝓝 ⟪w, A v⟫_ℂ) := by
  have he : Tendsto
      (fun t => ⟪K.family t w, C (J.family t v) - K.family t (A v)⟫_ℂ) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun _ => norm_inner_le_norm _ _)
    simpa only [mul_zero] using (K.norm_tendsto w).mul (h v)
  simpa only [inner_sub_right, add_sub_cancel, add_zero] using
    (K.inner_tendsto w (A v)).add he

/-- Full output comparisons in both directions identify the induced adjoint
on the completed coefficient spaces. -/
theorem adjoint_eq_of_intertwines [l.NeBot] {C : H.E →L[ℂ] H'.E}
    {A : G.E →L[ℂ] G'.E} {A' : G'.E →L[ℂ] G.E}
    (h : J.Intertwines K C A) (h' : K.Intertwines J C.adjoint A') : A.adjoint = A' := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hRight := J.inner_tendsto_of_intertwines K h v w
  have hLeft := K.inner_tendsto_of_intertwines J h' w v
  have hLeft' : Tendsto (fun t => star ⟪J.family t v, C.adjoint (K.family t w)⟫_ℂ) l
      (𝓝 (star ⟪v, A' w⟫_ℂ)) :=
    (continuous_star : Continuous (star : ℂ → ℂ)).continuousAt.tendsto.comp hLeft
  have hPhysical (t : ι) : star ⟪J.family t v, C.adjoint (K.family t w)⟫_ℂ =
      ⟪K.family t w, C (J.family t v)⟫_ℂ :=
    (inner_conj_symm _ _).trans (ContinuousLinearMap.adjoint_inner_left _ _ _)
  have hInduced : star ⟪v, A' w⟫_ℂ = ⟪A' w, v⟫_ℂ := inner_conj_symm _ _
  exact tendsto_nhds_unique hRight (by simpa only [hPhysical, hInduced] using hLeft')

/-- The full induced interaction and its adjoint are obtained from the two
finite-output exhaustions on the same signed phase realization. The physical
source and target may have different supports. -/
theorem exists_fullOutput_adjoint_intertwining [l.NeBot] (C : H.E →L[ℂ] H'.E)
    (D : ℕ → H.E →L[ℂ] H'.E) (B : ℕ → G.E →L[ℂ] G'.E)
    (D' : ℕ → H'.E →L[ℂ] H.E) (B' : ℕ → G'.E →L[ℂ] G.E) {M M' : ℝ}
    (hBound : ∀ n, ‖D n‖ ≤ M) (hBound' : ∀ n, ‖D' n‖ ≤ M')
    (hFinite : ∀ n, J.Intertwines K (D n) (B n))
    (hFinite' : ∀ n, K.Intertwines J (D' n) (B' n))
    (hTail : J.OutputTails C D) (hTail' : K.OutputTails C.adjoint D') :
    ∃ A : G.E →L[ℂ] G'.E, ‖A‖ ≤ ‖C‖ ∧ J.Intertwines K C A ∧
      K.Intertwines J C.adjoint A.adjoint ∧
      (∀ v, Tendsto (fun n => B n v) atTop (𝓝 (A v))) ∧
      (∀ w, Tendsto (fun n => B' n w) atTop (𝓝 (A.adjoint w))) := by
  obtain ⟨A, hA, hCov, hStrong⟩ := J.exists_fullOutput_intertwining K C D B hBound hFinite hTail
  obtain ⟨A', _, hCov', hStrong'⟩ :=
    K.exists_fullOutput_intertwining J C.adjoint D' B' hBound' hFinite' hTail'
  have he := J.adjoint_eq_of_intertwines K hCov hCov'
  exact ⟨A, hA, hCov, he.symm ▸ hCov', hStrong, he.symm ▸ hStrong'⟩

end PhaseRealization
end QG.Scalar.Scattering
