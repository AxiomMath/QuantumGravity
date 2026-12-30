import QG.Scalar.BlackHoles.Records.Histories.LoadedEntranceGraph
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! The prepared rotor has the common plateau price on the actual Haar law. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition

private def rotorMonomial (k : ℕ) (i j : Fin k → Axis) (A : Mat3) : ℂ :=
  ∏ r, (A (i r) (j r) : ℂ)

private theorem rotor_degree_mono {m n : ℕ} (h : m ≤ n) : degree m ≤ degree n := by
  apply Submodule.span_mono
  rintro Y ⟨k, hk, i, j, rfl⟩
  exact ⟨k, hk.trans h, i, j, rfl⟩

private theorem rotor_degree_finite (n : ℕ) : FiniteDimensional ℂ (degree n) := by
  apply FiniteDimensional.span_of_finite
  let index := Σ k : Fin (n + 1), (Fin k.val → Axis) × (Fin k.val → Axis)
  let label : index → Mat3 → ℂ := fun t => rotorMonomial t.1.val t.2.1 t.2.2
  have h : {Y : Mat3 → ℂ | ∃ k ≤ n, ∃ i j : Fin k → Axis,
      Y = fun A => ∏ r, (A (i r) (j r) : ℂ)} = Set.range label := by
    ext Y
    constructor
    · rintro ⟨k, hk, i, j, rfl⟩
      exact ⟨⟨⟨k, Nat.lt_succ_of_le hk⟩, i, j⟩, rfl⟩
    · rintro ⟨⟨k, i, j⟩, rfl⟩
      exact ⟨k, Nat.le_of_lt_succ k.isLt, i, j, rfl⟩
  rw [h]
  exact Set.finite_range label

private theorem rotor_monomial_mem_degree {k n : ℕ} (hk : k ≤ n) (i j : Fin k → Axis) :
    rotorMonomial k i j ∈ degree n :=
  Submodule.subset_span ⟨k, hk, i, j, rfl⟩

private theorem rotor_one_mem_degree (n : ℕ) : (1 : Mat3 → ℂ) ∈ degree n := by
  convert rotor_monomial_mem_degree (Nat.zero_le n) (Fin.elim0 : Fin 0 → Axis) Fin.elim0 using 1
  ext A
  simp [rotorMonomial]

private theorem rotor_mul_mem_degree {m n : ℕ} {f g : Mat3 → ℂ}
    (hf : f ∈ degree m) (hg : g ∈ degree n) : f * g ∈ degree (m + n) := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem f g hf hg =>
    obtain ⟨k, hk, i, j, rfl⟩ := hf
    obtain ⟨l, hl, u, v, rfl⟩ := hg
    convert rotor_monomial_mem_degree (Nat.add_le_add hk hl) (Fin.addCases i u)
      (Fin.addCases j v) using 1
    ext A
    simp [rotorMonomial, Fin.prod_univ_add]
  | zero_left g hg => simp
  | zero_right f hf => simp
  | add_left f₁ f₂ g _ _ _ h₁ h₂ =>
    rw [add_mul]
    exact (degree (m + n)).add_mem h₁ h₂
  | add_right f g₁ g₂ _ _ _ h₁ h₂ =>
    rw [mul_add]
    exact (degree (m + n)).add_mem h₁ h₂
  | smul_left c f g _ _ h =>
    rw [smul_mul_assoc]
    exact (degree (m + n)).smul_mem c h
  | smul_right c f g _ _ h =>
    rw [mul_smul_comm]
    exact (degree (m + n)).smul_mem c h

private theorem rotor_pow_mem_degree {f : Mat3 → ℂ} (hf : f ∈ degree 1) (n : ℕ) :
    f ^ n ∈ degree n := by
  induction n with
  | zero => simpa only [pow_zero] using rotor_one_mem_degree 0
  | succ n ih => rw [pow_succ]; exact rotor_mul_mem_degree ih hf

private theorem rotor_orientation_mem_degree (n : ℕ) :
    (fun A : Mat3 => ((1 + (A.trace : ℂ)) / 4) ^ n) ∈ degree n := by
  change (fun A : Mat3 => (1 + (A.trace : ℂ)) / 4) ^ n ∈ degree n
  apply rotor_pow_mem_degree
  have htrace : (fun A : Mat3 => (A.trace : ℂ)) ∈ degree 1 := by
    have hentry (i : Axis) : (fun A : Mat3 => (A i i : ℂ)) ∈ degree 1 := by
      convert rotor_monomial_mem_degree (le_refl 1) (fun _ => i) (fun _ => i) using 1
      ext A
      simp [rotorMonomial]
    convert (degree 1).sum_mem (t := Finset.univ) (fun i _ => hentry i) using 1
    ext A
    simp [Matrix.trace]
  convert (degree 1).smul_mem ((4 : ℂ)⁻¹)
    ((degree 1).add_mem (rotor_one_mem_degree 1) htrace) using 1
  ext A
  exact div_eq_inv_mul _ _

private theorem rotor_entry_norm_le_one {A : Mat3} (hA : spinFrame A) (i j : Axis) :
    ‖(A i j : ℂ)‖ ≤ 1 := by
  have hcol : ∑ q : Axis, (A q j)^2 = 1 := by
    have hh := congrFun (congrFun hA.1 j) j
    simpa [Matrix.mul_apply, pow_two] using hh
  have hentry : (A i j)^2 ≤ 1 := hcol ▸
    Finset.single_le_sum (fun q _ => sq_nonneg (A q j)) (Finset.mem_univ i)
  rw [Complex.norm_real]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private theorem rotor_degree_comp_memLp_top {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {T : α → Mat3} (hT : Measurable T)
    (hframe : ∀ᵐ a ∂ν, spinFrame (T a)) {n : ℕ} {Y : Mat3 → ℂ}
    (hY : Y ∈ degree n) : MemLp (Y ∘ T) ∞ ν := by
  induction hY using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, _, i, j, rfl⟩ := hf
    apply memLp_top_of_bound (C := 1)
    · have hentry (a b : Axis) : Measurable (fun A : Mat3 => A a b) :=
        (measurable_pi_apply b).comp (measurable_pi_apply a)
      exact ((Finset.measurable_prod Finset.univ fun r _ =>
        Complex.continuous_ofReal.measurable.comp (hentry (i r) (j r))).comp hT).aestronglyMeasurable
    · filter_upwards [hframe] with a ha
      change ‖∏ r, ((T a) (i r) (j r) : ℂ)‖ ≤ 1
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun r _ =>
        rotor_entry_norm_le_one ha (i r) (j r))
  | zero => exact MemLp.zero
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.const_smul c

private theorem rotor_degree_memLp {μ : Measure Mat3} (hμ : uniformFrames μ)
    {n : ℕ} {Y : Mat3 → ℂ} (hY : Y ∈ degree n) : MemLp Y 2 μ := by
  let := hμ.1
  exact (rotor_degree_comp_memLp_top measurable_id hμ.2.1 hY).mono_exponent le_top

private def rotor_degree_toLp {μ : Measure Mat3} (hμ : uniformFrames μ) (n : ℕ) :
    degree n →ₗ[ℂ] Lp ℂ 2 μ where
  toFun Y := (rotor_degree_memLp hμ Y.property).toLp Y.val
  map_add' Y Z := MemLp.toLp_add (rotor_degree_memLp hμ Y.property) (rotor_degree_memLp hμ Z.property)
  map_smul' c Y := MemLp.toLp_const_smul c (rotor_degree_memLp hμ Y.property)

private theorem rotor_inner_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ a, conj (f a) * g a ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with a ha hb
  rw [ha, hb, RCLike.inner_apply, mul_comm]

private theorem rotor_degree_split {μ : Measure Mat3} (hμ : uniformFrames μ) (n : ℕ)
    {Y : Mat3 → ℂ} (hY : Y ∈ degree (n + 1)) :
    ∃ G ∈ degree n, angular μ (n + 1) (Y - G) := by
  let L := rotor_degree_toLp hμ n
  let K := L.range
  let : FiniteDimensional ℂ (degree n) := rotor_degree_finite n
  let : FiniteDimensional ℂ K := L.finiteDimensional_range
  let y : Lp ℂ 2 μ := (rotor_degree_memLp hμ hY).toLp Y
  obtain ⟨G, hG⟩ := (K.starProjection_apply_mem y)
  have hG' : (rotor_degree_memLp hμ G.property).toLp G.val = (K.starProjection y : Lp ℂ 2 μ) := hG
  refine ⟨G.val, G.property, (degree (n + 1)).sub_mem hY
    (rotor_degree_mono (Nat.le_succ n) G.property), ?_⟩
  intro j hj g hg
  have hg' := rotor_degree_mono (Nat.le_of_lt_succ hj) hg
  have hgK : (rotor_degree_memLp hμ hg).toLp g ∈ K := ⟨⟨g, hg'⟩, rfl⟩
  have horth := Submodule.starProjection_inner_eq_zero (K := K) y _ hgK
  rw [← rotor_inner_toLp (rotor_degree_memLp hμ hg)
      ((rotor_degree_memLp hμ hY).sub (rotor_degree_memLp hμ G.property)),
    MemLp.toLp_sub (rotor_degree_memLp hμ hY) (rotor_degree_memLp hμ G.property), hG']
  rw [← inner_conj_symm, horth, map_zero]


variable {d : Mesh} {R : ℝ}

private theorem rotor_product_memLp (D : Rotor d R) {f : Space3 → ℂ} (hf : MemLp f 2 volume)
    {n : ℕ} {Y : Mat3 → ℂ} (hY : Y ∈ degree n) :
    MemLp (fun a : Pose => f a.1 * Y a.2) 2 (volume.prod D.μ) := by
  let := D.uniform.1
  have hframe : ∀ᵐ a : Pose ∂(volume.prod D.μ), spinFrame a.2 :=
    Measure.quasiMeasurePreserving_snd.ae D.uniform.2.1
  exact (hf.comp_fst D.μ).fun_mul (rotor_degree_comp_memLp_top measurable_snd hframe hY)

private theorem rotor_wave_add_ext (D : Rotor d R) {u v w : D.body.E}
    (h : D.wave w =ᵐ[volume.prod D.μ] D.wave u + D.wave v) : w = u + v := by
  let W (v : D.body.E) : Lp ℂ 2 (volume.prod D.μ) := ((D.coordinates v v).1).toLp (D.wave v)
  have hW (a b : D.body.E) : ⟪a,b⟫_ℂ = ⟪W a,W b⟫_ℂ :=
    (D.coordinates a b).2.trans (rotor_inner_toLp _ _).symm
  have he (a : D.body.E) : (W a : Pose → ℂ) =ᵐ[volume.prod D.μ] D.wave a :=
    ((D.coordinates a a).1).coeFn_toLp
  have hs : W w = W u + W v := by
    apply Lp.ext
    filter_upwards [he w, he u, he v, Lp.coeFn_add (W u) (W v), h] with a hw hu hv ha h'
    rw [hw, ha, h', Pi.add_apply, Pi.add_apply, hu, hv]
  apply ext_inner_right ℂ
  intro z
  rw [hW w z, hs, inner_add_left, inner_add_left, ← hW u z, ← hW v z]

private theorem rotor_degree_plateau_graph (D : Rotor d R) (f : Space3 → ℂ)
    (hf : MemLp f 2 volume) (hsupp : ∀ k, D.p < ‖k‖ → f k = 0)
    (n : ℕ) (hn : n ≤ ⌈R * D.p⌉₊) {Y : Mat3 → ℂ} (hY : Y ∈ degree n)
    (v : D.body.E) (hv : D.wave v =ᵐ[volume.prod D.μ] fun a => f a.1 * Y a.2) :
    Graph D.price.operator v ((rotorPlateauPrice D : ℂ) • v) := by
  induction n generalizing Y v with
  | zero =>
    have hangular : angular D.μ 0 Y :=
      ⟨hY, fun j hj => (Nat.not_lt_zero j hj).elim⟩
    exact rotor_plateau_graph D 0 hangular hn f v hv hsupp
  | succ n ih =>
    obtain ⟨G, hG, hangular⟩ := rotor_degree_split D.uniform n hY
    obtain ⟨u, hu⟩ := D.total _ (rotor_product_memLp D hf hG)
    obtain ⟨w, hw⟩ := D.total _ (rotor_product_memLp D hf hangular.1)
    have hgu := ih (Nat.le_of_succ_le hn) hG u hu
    have hgw := rotor_plateau_graph D (n + 1) hangular hn f w hw hsupp
    have hsum : v = u + w := by
      apply rotor_wave_add_ext D
      filter_upwards [hv, hu, hw] with a ha hb hc
      rw [ha, Pi.add_apply, hb, hc, Pi.sub_apply, mul_sub, add_sub_cancel]
    rw [hsum, smul_add]
    exact graphMem.mpr (D.price.operator.graph.add_mem (graphMem.mp hgu) (graphMem.mp hgw))

/-- The actual unplaced prepared rotor is in the graph of its common
plateau price, with its original radial bump and frame law. -/
theorem rotor_prepared_graph (D : Rotor d R) :
    Graph D.price.operator D.initial ((rotorPlateauPrice D : ℂ) • D.initial) := by
  obtain ⟨f, hsmooth, _, hsupport, hw⟩ := D.prepared.2
  let n := ⌈R * D.p⌉₊ / 8
  let g (k : Space3) : ℂ := f k
  have hg : Continuous g := Complex.continuous_ofReal.comp (hsmooth 0).continuous
  have hcompact : HasCompactSupport f :=
    (isCompact_closedBall 0 (D.p / 8)).of_isClosed_subset (isClosed_tsupport f)
      (hsupport.trans Metric.ball_subset_closedBall)
  have hcompact' : HasCompactSupport g :=
    hcompact.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hgsupp (k : Space3) (hk : D.p < ‖k‖) : g k = 0 := by
    by_contra hz
    have hf : f k ≠ 0 := fun h => hz (by simp [g, h])
    have hh := mem_ball_zero_iff.mp (hsupport (subset_tsupport f hf))
    linarith [D.support.1]
  apply rotor_degree_plateau_graph D g (hg.memLp_of_hasCompactSupport hcompact')
    hgsupp n (Nat.div_le_self _ _) (rotor_orientation_mem_degree n) D.initial
  filter_upwards [hw] with a ha
  simpa only [g, n, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat] using ha

section Run

open Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {w : Field x}
  {J : ℝ} {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
  {i : Bool} {b : Radius} {p : Body.Calibration b}
  {M : Body.Assignment f p} {O : Canonical.BH.Occupation B} {h : R ≥ O.first}
  {ε C δ : ℝ} {Q : Plan M O i h d ε C δ} {r : Q.Settings}

/-- The run's transport uses the actual prepared blank graph and registered
stock graph. The incoming field graphs and placed rotor derivatives are
required on the three loaded logical basis columns. -/
theorem engineTransport_of_loaded_entrance_factors (V : Run Q r)
    (hfield : ∀ j : Fin 3, ∃ a, Graph x.D.energy.operator (Q.incoming (ket j)) a)
    (hplaced : ∀ j : Fin 3, ∃ z,
      HasDerivAt (fun t => placedRotorWait Q.base t (Q.base.install (Q.incoming (ket j))))
        (-Complex.I • z) 0) :
    EngineTransport V :=
  engineTransport_of_entrance_factors V (rotor_prepared_graph Q.base.frame) hfield hplaced

end Run

end QG.Scalar.Records
