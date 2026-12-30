import QG.Scalar.Fields.Probes.Moments.Response
import QG.Spectral.Interpolate
import QG.Spectral.Weights

/-! Transfer the two one-sided response bounds to every split of the
same total comoving energy order. -/

noncomputable section

open Filter Set
open scoped Topology
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

private theorem responseInversePower_add (A : Spectrum x.H) (hA : A.nonnegative)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (v : x.H.E) :
    inversePower A (p + q) v = inversePower A p (inversePower A q v) := by
  have h := (inversePowerGraph hA hp _ _).mpr (rfl :
    inversePower A p (inversePower A q v) = inversePower A p (inversePower A q v))
  have hk := (inversePowerGraph hA hq _ _).mpr (rfl : inversePower A q v = inversePower A q v)
  exact (inversePowerGraph hA (add_nonneg hp hq) _ _).mp ((powerProduct hA h q v).mp hk)

private theorem responseLeftForm_apply {T : x.H.E → x.H.E} {U : Op x.H} {p : ℝ}
    (hp : 0 ≤ p) (hU : FormExtension (x := x) T p p U) {v : x.H.E}
    (hv : v ∈ (x.F.energy.power (23 / 15)).domain) :
    U v = inversePower x.F.energy p (T v) := by
  let A := x.F.energy
  have hA : A.nonnegative := (Boson.freeOrbit x.F c.quantum).positive
  apply ext_inner_left ℂ
  intro a
  have h := hU (inversePower A p a) v a v ((inversePowerGraph hA hp _ _).mpr rfl)
    (by rw [sub_self]; exact (powerZero A _ _).mpr rfl) hv
  rw [h, ← (inversePowerSelfAdjoint hA hp).adjoint_eq,
    ContinuousLinearMap.adjoint_inner_right, (inversePowerSelfAdjoint hA hp).adjoint_eq]

private theorem responseRightForm_apply {T : x.H.E → x.H.E} {U : Op x.H} {p : ℝ}
    (hp : 23 / 15 ≤ p) (hU : FormExtension (x := x) T p 0 U) {v z : x.H.E}
    (hz : Graph (x.F.energy.power p) v z) : U z = T v := by
  have hA := (Boson.freeOrbit x.F c.quantum).positive
  apply ext_inner_left ℂ
  intro a
  exact hU a v a z ((powerZero x.F.energy _ _).mpr rfl)
    (by rwa [sub_zero]) (powerDomainAnti hA hp hz.choose)

/-- The bounded forms at extreme splits transfer to every split `u` at
the same norm bound. The ket domain is the physical slope domain from
`FormExtension`, even when `p-u` falls below its order. -/
theorem response_formExtension_interpolate {T : x.H.E → x.H.E} {p u C : ℝ}
    (hp : 23 / 15 ≤ p) (hu : u ∈ Icc (0 : ℝ) p) (hC : 0 ≤ C)
    (Bleft Bright : Op x.H) (hleft : FormExtension (x := x) T p p Bleft)
    (hright : FormExtension (x := x) T p 0 Bright)
    (hL : ‖Bleft‖ ≤ C) (hR : ‖Bright‖ ≤ C) :
    ∃ B : Op x.H, FormExtension (x := x) T p u B ∧ ‖B‖ ≤ C := by
  let A := x.F.energy
  let q := p - u
  have hA : A.nonnegative := (Boson.freeOrbit x.F c.quantum).positive
  have hp₀ : 0 < p := (by norm_num : (0 : ℝ) < 23 / 15).trans_le hp
  have hq : 0 ≤ q := sub_nonneg.mpr hu.2
  have hq' : q ≤ p := sub_le_self p hu.1
  have hEndpoint (v z : x.H.E) (hz : Graph (A.power p) v z) :
      A.graphBound p (Bleft v) (C * ‖z‖) := by
    rw [responseLeftForm_apply hp₀.le hleft (powerDomainAnti hA hp hz.choose)]
    exact ⟨T v, (inversePowerGraph hA hp₀.le _ _).mpr rfl,
      responseRightForm_apply hp hright hz ▸ Bright.le_of_opNorm_le hR z⟩
  have hθ : q / p ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hq hp₀.le, (div_le_iff₀ hp₀).mpr (by simpa only [one_mul] using hq')⟩
  have hOrder : p * (q / p) = q := by field_simp
  have hGraph (z : x.H.E) : A.graphBound q (Bleft (inversePower A q z)) (C * ‖z‖) := by
    have hh := powerGraphBoundInterpolate A A hA hA hp₀.le hp₀.le Bleft hC hL hEndpoint
      (q / p) hθ (inversePower A q z) z
    rw [hOrder] at hh
    exact hh ((inversePowerGraph hA hq _ _).mpr rfl)
  let f (z : x.H.E) : x.H.E := (hGraph z).choose
  have hf (z : x.H.E) : Graph (A.power q) (Bleft (inversePower A q z)) (f z) :=
    (hGraph z).choose_spec.1
  let F : x.H.E →ₗ[ℂ] x.H.E :=
    { toFun := f
      map_add' := fun a b => by
        apply (inversePowerInj hA hq)
        simp only [map_add, (inversePowerGraph hA hq _ _).mp (hf a),
          (inversePowerGraph hA hq _ _).mp (hf b), (inversePowerGraph hA hq _ _).mp (hf (a + b))]
      map_smul' := fun r a => by
        apply (inversePowerInj hA hq)
        simp only [map_smul, RingHom.id_apply, (inversePowerGraph hA hq _ _).mp (hf a),
          (inversePowerGraph hA hq _ _).mp (hf (r • a))] }
  have hF (z : x.H.E) : ‖F z‖ ≤ C * ‖z‖ := (hGraph z).choose_spec.2
  refine ⟨F.mkContinuous C hF, ?_, F.mkContinuous_norm_le hC hF⟩
  intro a v a' v' ha hv hDom
  change ⟪a', f v'⟫_ℂ = ⟪a, T v⟫_ℂ
  have hv' : inversePower A q v' = v := (inversePowerGraph hA hq _ _).mp hv
  have hf' : f v' = inversePower A u (T v) := by
    apply inversePowerInj hA hq
    rw [(inversePowerGraph hA hq _ _).mp (hf v'), hv', responseLeftForm_apply hp₀.le hleft hDom,
      ← responseInversePower_add A hA hq hu.1, show q + u = p by dsimp [q]; ring]
  rw [hf', ← (inversePowerSelfAdjoint hA hu.1).adjoint_eq,
    ContinuousLinearMap.adjoint_inner_right, (inversePowerGraph hA hu.1 _ _).mp ha]

private theorem responseSplit_apply {T : x.H.E → x.H.E} {B : Op x.H} {p u : ℝ}
    (hu : 0 ≤ u) (hB : FormExtension (x := x) T p u B) {v z : x.H.E}
    (hv : Graph (x.F.energy.power (p-u)) v z)
    (hDom : v ∈ (x.F.energy.power (23 / 15)).domain) :
    B z = inversePower x.F.energy u (T v) := by
  let A := x.F.energy
  have hA : A.nonnegative := (Boson.freeOrbit x.F c.quantum).positive
  apply ext_inner_left ℂ
  intro a
  rw [hB (inversePower A u a) v a z ((inversePowerGraph hA hu _ _).mpr rfl) hv hDom,
    ← (inversePowerSelfAdjoint hA hu).adjoint_eq, ContinuousLinearMap.adjoint_inner_right,
    (inversePowerSelfAdjoint hA hu).adjoint_eq]

private theorem response_inversePower_dense (A : Spectrum x.H) (hA : A.nonnegative)
    {q : ℝ} (hq : 0 ≤ q) : DenseRange (inversePower A q) := by
  change Dense ((inversePower A q).range : Set x.H.E)
  rw [inversePowerRange hA hq]
  exact (powerSelfAdjoint A q).dense_domain

/-- On a dense inverse-power range the split operator is the right
endpoint followed by the corresponding bounded inverse power. -/
theorem response_split_right_on_range {T : x.H.E → x.H.E} {B Bright : Op x.H}
    {p u : ℝ} (hp : 23 / 15 ≤ p) (hu : u ∈ Icc (0 : ℝ) p)
    (hB : FormExtension (x := x) T p u B) (hR : FormExtension (x := x) T p 0 Bright)
    (v : x.H.E) : B (inversePower x.F.energy u v) = inversePower x.F.energy u (Bright v) := by
  let A := x.F.energy
  have hA : A.nonnegative := (Boson.freeOrbit x.F c.quantum).positive
  have hp₀ := (by norm_num : (0 : ℝ) ≤ 23 / 15).trans hp
  have hq := sub_nonneg.mpr hu.2
  have hv : Graph (A.power p) (inversePower A p v) v := (inversePowerGraph hA hp₀ _ _).mpr rfl
  have hg : Graph (A.power (p-u)) (inversePower A p v) (inversePower A u v) := by
    apply (inversePowerGraph hA hq _ _).mpr
    rw [← responseInversePower_add A hA hq hu.1, sub_add_cancel]
  rw [responseSplit_apply hu.1 hB hg (powerDomainAnti hA hp hv.choose),
    responseRightForm_apply hp hR hv]

/-- The split adjoint is determined on the other inverse-power range
by the right-weighted operator for the adjoint form. -/
theorem response_split_adjoint_on_range {T Tr : x.H.E → x.H.E} {B Br : Op x.H}
    {p u : ℝ} (hp : 23 / 15 ≤ p) (hu : u ∈ Icc (0 : ℝ) p)
    (hB : FormExtension (x := x) T p u B) (hR : FormExtension (x := x) Tr p 0 Br)
    (hAdj : ∀ a v : x.H.E, a ∈ (x.F.energy.power (23 / 15)).domain →
      v ∈ (x.F.energy.power (23 / 15)).domain → ⟪a, T v⟫_ℂ = ⟪Tr a, v⟫_ℂ)
    (v : x.H.E) :
    B.adjoint (inversePower x.F.energy (p-u) v) = inversePower x.F.energy (p-u) (Br v) := by
  let A := x.F.energy
  let q := p-u
  have hA : A.nonnegative := (Boson.freeOrbit x.F c.quantum).positive
  have hp₀ := (by norm_num : (0 : ℝ) ≤ 23 / 15).trans hp
  have hq : 0 ≤ q := sub_nonneg.mpr hu.2
  have gP (z : x.H.E) : Graph (A.power p) (inversePower A p z) z :=
    (inversePowerGraph hA hp₀ _ _).mpr rfl
  have hDom (z : x.H.E) := powerDomainAnti hA hp (gP z).choose
  have huSplit : q + u = p := sub_add_cancel p u
  have hqSplit : u + q = p := by rw [add_comm, huSplit]
  have hf := Continuous.ext_on (response_inversePower_dense A hA hu.1)
    ((continuous_const (y := B.adjoint (inversePower A q v))).inner continuous_id (𝕜 := ℂ))
    ((continuous_const (y := inversePower A q (Br v))).inner continuous_id (𝕜 := ℂ)) (by
        rintro _ ⟨z, rfl⟩
        have gq : Graph (A.power q) (inversePower A p z) (inversePower A u z) := by
          apply (inversePowerGraph hA hq _ _).mpr
          rw [← responseInversePower_add A hA hq hu.1, huSplit]
        have gu : Graph (A.power u) (inversePower A p v) (inversePower A q v) := by
          apply (inversePowerGraph hA hu.1 _ _).mpr
          rw [← responseInversePower_add A hA hu.1 hq, hqSplit]
        change ⟪B.adjoint (inversePower A q v), inversePower A u z⟫_ℂ =
          ⟪inversePower A q (Br v), inversePower A u z⟫_ℂ
        have hI := responseInversePower_add A hA hq hu.1 z
        rw [huSplit] at hI
        rw [ContinuousLinearMap.adjoint_inner_left, hB _ _ _ _ gu gq (hDom z),
          hAdj _ _ (hDom v) (hDom z), ← responseRightForm_apply hp hR (gP v), hI]
        simpa only [(inversePowerSelfAdjoint hA hq).adjoint_eq] using
          ((inversePower A q).adjoint_inner_left (inversePower A u z) (Br v)).symm)
  exact ext_inner_right ℂ (congrFun hf)

private theorem response_strong_denseRange {ι : Type*} {l : Filter ι} {B : ι → Op x.H}
    {C : ℝ} (hC : 0 ≤ C) (hNorm : ∀ᶠ n in l, ‖B n‖ ≤ C)
    {U : Op x.H} (hU : DenseRange U)
    (hOn : ∀ v, Tendsto (fun n => B n (U v)) l (𝓝 0)) :
    ∀ v, Tendsto (fun n => B n v) l (𝓝 0) := by
  intro v
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε / 2 / (C + 1) := by positivity
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := Metric.mem_closure_iff.mp (hU v) _ hδ
  have hu' : ‖v - U u‖ < ε / 2 / (C + 1) := by rwa [dist_eq_norm] at hu
  have hSmall := (hOn u).norm.eventually_lt_const (by simpa : ‖(0 : x.H.E)‖ < ε / 2)
  filter_upwards [hNorm, hSmall] with n hN hS
  rw [dist_zero_right]
  calc
    ‖B n v‖ = ‖B n (v - U u) + B n (U u)‖ := by rw [map_sub, sub_add_cancel]
    _ ≤ ‖B n (v - U u)‖ + ‖B n (U u)‖ := norm_add_le _ _
    _ ≤ (C + 1) * ‖v - U u‖ + ‖B n (U u)‖ := by
      exact add_le_add_left ((B n).le_of_opNorm_le (show ‖B n‖ ≤ C + 1 by linarith) _) _
    _ < ε / 2 + ε / 2 := add_lt_add
      (by rwa [mul_comm, ← lt_div_iff₀ (by positivity : 0 < C + 1)]) hS
    _ = ε := by ring

/-- Strong convergence of the two right-weighted operators yields strong
convergence with adjoints of the split forms. -/
theorem response_split_strongStar {ι : Type} {l : Filter ι}
    {T Tr : ι → x.H.E → x.H.E} {B Bright Br : ι → Op x.H} {p u C : ℝ}
    (hp : 23 / 15 ≤ p) (hu : u ∈ Icc (0 : ℝ) p) (hC : 0 ≤ C)
    (hNorm : ∀ᶠ n in l, ‖B n‖ ≤ C)
    (hB : ∀ᶠ n in l, FormExtension (x := x) (T n) p u (B n))
    (hR : ∀ᶠ n in l, FormExtension (x := x) (T n) p 0 (Bright n))
    (hRev : ∀ᶠ n in l, FormExtension (x := x) (Tr n) p 0 (Br n))
    (hAdj : ∀ᶠ n in l, ∀ a v : x.H.E, a ∈ (x.F.energy.power (23 / 15)).domain →
      v ∈ (x.F.energy.power (23 / 15)).domain → ⟪a, T n v⟫_ℂ = ⟪Tr n a, v⟫_ℂ)
    (hRt : ∀ v, Tendsto (fun n => Bright n v) l (𝓝 0))
    (hLt : ∀ v, Tendsto (fun n => Br n v) l (𝓝 0)) : StrongStar l B := by
  let A := x.F.energy
  have hA : A.nonnegative := (Boson.freeOrbit x.F c.quantum).positive
  have h1 := response_strong_denseRange hC hNorm (response_inversePower_dense A hA hu.1)
    (fun v => by
      have ht := ((inversePower A u).continuous.tendsto 0).comp (hRt v)
      rw [map_zero] at ht
      refine ht.congr' ?_
      filter_upwards [hB, hR] with n hn hr
      exact (response_split_right_on_range hp hu hn hr v).symm)
  have h2 := response_strong_denseRange (B := fun n => (B n).adjoint) hC
    (by simpa using hNorm) (response_inversePower_dense A hA (sub_nonneg.mpr hu.2))
    (fun v => by
      have ht := ((inversePower A (p-u)).continuous.tendsto 0).comp (hLt v)
      rw [map_zero] at ht
      refine ht.congr' ?_
      filter_upwards [hB, hRev, hAdj] with n hn hr ha
      exact (response_split_adjoint_on_range hp hu hn hr ha v).symm)
  exact fun v => ⟨h1 v, h2 v⟩

end QG.Scalar.Fields
