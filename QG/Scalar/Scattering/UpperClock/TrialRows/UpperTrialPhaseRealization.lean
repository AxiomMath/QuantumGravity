import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhaseCompletion
import Mathlib.Analysis.SpecificLimits.Basic

/-! Realizing families on the completion of a dense phase core. -/

noncomputable section
open Filter Set QG.ScalarModel
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering

namespace PhaseRealization

variable {ι : Type*} {l : Filter ι} {G H : Hilbert}
variable {D : Submodule ℂ G.E} (J : ι → D →ₗ[ℂ] H.E)

private def Represents (v : G.E) (f : ι → H.E) : Prop :=
  ∀ ε, 0 < ε → ∃ u : D, ‖v - u.val‖ < ε ∧ ∀ᶠ t in l, ‖f t - J t u‖ < ε

private theorem sub_norm_triangle {L : Hilbert} (x y z : L.E) :
    ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

private def representingSubmodule : Submodule ℂ (G.E × (ι → H.E)) where
  carrier := {p | Represents (l := l) J p.1 p.2}
  zero_mem' := by
    intro ε hε
    exact ⟨0, by simpa using hε, Eventually.of_forall fun t => by simpa using hε⟩
  add_mem' := by
    intro x y hx hy ε hε
    obtain ⟨u, hu, hU⟩ := hx (ε / 2) (by positivity)
    obtain ⟨v, hv, hV⟩ := hy (ε / 2) (by positivity)
    refine ⟨u + v, ?_, ?_⟩
    · change ‖x.1 + y.1 - (u.val + v.val)‖ < ε
      rw [add_sub_add_comm]
      exact (norm_add_le _ _).trans_lt (by linarith)
    · filter_upwards [hU, hV] with t ht hvt
      change ‖x.2 t + y.2 t - J t (u + v)‖ < ε
      rw [map_add, add_sub_add_comm]
      exact (norm_add_le _ _).trans_lt (by linarith)
  smul_mem' := by
    intro c x hx ε hε
    let δ := ε / (‖c‖ + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨u, hu, hU⟩ := hx δ hδ
    have hSmall : ‖c‖ * δ < ε := by
      have h : (‖c‖ + 1) * δ = ε := by dsimp [δ]; field_simp
      linarith
    refine ⟨c • u, ?_, ?_⟩
    · change ‖c • x.1 - c • u.val‖ < ε
      rw [← smul_sub, norm_smul]
      exact (mul_le_mul_of_nonneg_left hu.le (norm_nonneg _)).trans_lt hSmall
    · filter_upwards [hU] with t ht
      change ‖c • x.2 t - J t (c • u)‖ < ε
      rw [map_smul, ← smul_sub, norm_smul]
      exact (mul_le_mul_of_nonneg_left ht.le (norm_nonneg _)).trans_lt hSmall

variable (hCore : ∀ u : D, Tendsto (fun t => ‖J t u‖) l (𝓝 ‖u.val‖))

include hCore in
private theorem exists_representative (hD : Dense (D : Set G.E))
    (clock : ι → ℕ) (hClock : Tendsto clock l atTop) (v : G.E) :
    ∃ f : ι → H.E, Represents (l := l) J v f := by
  classical
  let δ (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hApprox (n : ℕ) : ∃ u : D, ‖v - u.val‖ < δ n := by
    obtain ⟨u, hu, hvu⟩ := Metric.mem_closure_iff.mp (hD v) (δ n) (hδ n)
    exact ⟨⟨u, hu⟩, by simpa only [dist_eq_norm] using hvu⟩
  choose u hu using hApprox
  let good (n : ℕ) (t : ι) := ∀ m ∈ Finset.range (n + 1),
    ‖J t (u n) - J t (u m)‖ < ‖(u n).val - (u m).val‖ + δ n
  have hGood (n : ℕ) : ∀ᶠ t in l, good n t := by
    apply (eventually_all_finset _).mpr
    intro m _
    have ht := (hCore (u n - u m)).eventually_lt_const
      (lt_add_of_pos_right ‖(u n).val - (u m).val‖ (hδ n))
    simpa only [map_sub] using ht
  let stage (t : ι) := Nat.findGreatest (fun n => good n t) (clock t)
  refine ⟨fun t => J t (u (stage t)), ?_⟩
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  change δ m < ε / 3 at hm
  refine ⟨u m, (hu m).trans (by linarith), ?_⟩
  have hClock' : ∀ᶠ t in l, m ≤ clock t := hClock.eventually (eventually_ge_atTop m)
  filter_upwards [hClock', hGood m] with t hc hg
  have hle : m ≤ stage t := Nat.le_findGreatest hc hg
  have hs : good (stage t) t := Nat.findGreatest_spec (P := fun n => good n t) hc hg
  have hrate : δ (stage t) ≤ δ m := by
    dsimp [δ]
    gcongr
  have hTri := sub_norm_triangle (u (stage t)).val v (u m).val
  rw [norm_sub_rev (u (stage t)).val v] at hTri
  have he := hs m (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
  linarith [hu (stage t), hu m]

include hCore in
private theorem representing_norm {v : G.E} {f : ι → H.E}
    (hf : Represents (l := l) J v f) : Tendsto (fun t => ‖f t‖) l (𝓝 ‖v‖) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨u, hu, hU⟩ := hf (ε / 3) (by positivity)
  filter_upwards [hU, Metric.tendsto_nhds.mp (hCore u) (ε / 3) (by positivity)] with t ht hk
  have h₁ := abs_norm_sub_norm_le (f t) (J t u)
  have h₂ := abs_norm_sub_norm_le u.val v
  rw [norm_sub_rev u.val v] at h₂
  exact (dist_triangle4 ‖f t‖ ‖J t u‖ ‖u.val‖ ‖v‖).trans_lt (by
    simp only [Real.dist_eq] at hk ⊢
    linarith)

include hCore in
private theorem representing_core {f : ι → H.E} (w : D)
    (hf : Represents (l := l) J w.val f) :
    Tendsto (fun t => ‖f t - J t w‖) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨u, hu, hU⟩ := hf (ε / 3) (by positivity)
  have ht := (hCore (w - u)).eventually_lt_const hu
  filter_upwards [hU, ht] with t hF hJ
  change ‖J t (w - u)‖ < ε / 3 at hJ
  rw [map_sub, norm_sub_rev (J t w) (J t u)] at hJ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact (sub_norm_triangle (f t) (J t u) (J t w)).trans_lt (by linarith)

include hCore in
/-- Complete the dense phase core in the norm at the signed time end.
Each linear realization agrees asymptotically with the original finite
families. The escaping integer clock permits the diagonal choice to differ
for each coefficient vector. -/
theorem exists_of_denseCore (hD : Dense (D : Set G.E))
    (clock : ι → ℕ) (hClock : Tendsto clock l atTop) :
    ∃ R : PhaseRealization l G H, ∀ u : D,
      Tendsto (fun t => ‖R.family t u.val - J t u‖) l (𝓝 0) := by
  classical
  let basis := Module.Basis.ofVectorSpace ℂ G.E
  choose f hf using fun i => exists_representative J hCore hD clock hClock (basis i)
  let Rep := representingSubmodule (l := l) J
  let lift : G.E →ₗ[ℂ] Rep := basis.constr ℂ fun i => ⟨(basis i, f i), hf i⟩
  let first := (LinearMap.fst ℂ G.E (ι → H.E)).comp Rep.subtype
  let second := (LinearMap.snd ℂ G.E (ι → H.E)).comp Rep.subtype
  have hFirst : first.comp lift = LinearMap.id := by
    apply basis.ext
    intro i
    change first (lift (basis i)) = basis i
    rw [Module.Basis.constr_basis]
    rfl
  let T := second.comp lift
  have hT (v : G.E) : Represents (l := l) J v (T v) := by
    have h := (lift v).property
    have hv := DFunLike.congr_fun hFirst v
    change (lift v).val.1 = v at hv
    change Represents (l := l) J (lift v).val.1 (T v) at h
    rwa [hv] at h
  let L (t : ι) : G.E →ₗ[ℂ] H.E :=
    { toFun := fun v => T v t
      map_add' := fun x y => congrFun (T.map_add x y) t
      map_smul' := fun c x => congrFun (T.map_smul c x) t }
  have hNorm (z : G.E) : Tendsto (fun t => ‖L t z‖) l (𝓝 ‖z‖) :=
    representing_norm J hCore (hT z)
  have hInner (v w : G.E) : Tendsto (fun t => ⟪L t v, L t w⟫_ℂ) l (𝓝 ⟪v, w⟫_ℂ) := by
    have hs (z : G.E) : Tendsto (fun t => (‖L t z‖ : ℂ) ^ 2) l (𝓝 ((‖z‖ : ℂ) ^ 2)) :=
      ((Complex.continuous_ofReal.tendsto _).comp (hNorm z)).pow 2
    simp_rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ)]
    simpa only [map_add, map_sub, map_smul] using!
      (((hs (v + w)).sub (hs (v - w))).add
        (((hs (v - (RCLike.I : ℂ) • w)).sub (hs (v + (RCLike.I : ℂ) • w))).mul_const
          (RCLike.I : ℂ))).div_const 4
  exact ⟨⟨L, hInner⟩, fun u => representing_core J hCore u (hT u.val)⟩

end PhaseRealization
end QG.Scalar.Scattering
