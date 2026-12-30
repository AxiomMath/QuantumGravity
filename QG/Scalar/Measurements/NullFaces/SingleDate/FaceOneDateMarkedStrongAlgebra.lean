import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedStrongClip
import QG.Recognition.Total

/-! Bounded strong-star approximations of finite ranks and their compressions. -/

noncomputable section
open Filter Set
open scoped Classical Topology
namespace QG.Scalar.Laboratory.MarkedDensity
open QG.ScalarModel QG.Recognition

variable {H K : Hilbert}

/-- A bounded net in a star algebra converging on vectors together with
its adjoint. The bound may depend on the target operator. -/
def BoundedStrongStar (S : StarSubalgebra ℂ (Op H)) (T : Op H) : Prop :=
  ∃ (ι : Type) (l : Filter ι) (_ : l.NeBot) (A : ι → Op H) (M : ℝ),
    (∀ i, A i ∈ S) ∧ (∀ i, ‖A i‖ ≤ M) ∧
    (∀ v, Tendsto (fun i => A i v) l (𝓝 (T v))) ∧
    ∀ v, Tendsto (fun i => star (A i) v) l (𝓝 (star T v))

theorem tendsto_of_finite_approx {T : Op H} {Q : Op H → Prop}
    (h : ∀ (s : Finset H.E) (ε : ℝ), 0 < ε →
      ∃ U : Op H, Q U ∧ ∀ v ∈ s, ‖U v - T v‖ < ε) :
    ∃ (l : Filter (Finset H.E × ℕ)) (_ : l.NeBot) (A : Finset H.E × ℕ → Op H),
      (∀ i, Q (A i)) ∧ ∀ v, Tendsto (fun i => A i v) l (𝓝 (T v)) := by
  choose U hU hconv using fun (i : Finset H.E × ℕ) =>
    h i.1 (1 / ((i.2 : ℝ) + 1)) (by positivity)
  refine ⟨atTop, inferInstance, U, hU, fun v => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop ({v}, n)] with i hi
  rw [dist_eq_norm]
  exact (hconv i v (hi.1 (Finset.mem_singleton_self v))).trans_le
    ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hi.2)).trans hn.le)

theorem boundedStrongStar_of_finite_approx (S : StarSubalgebra ℂ (Op H)) (T : Op H)
    {M : ℝ} (h : ∀ (s : Finset H.E) (ε : ℝ), 0 < ε →
      ∃ U : Op H, U ∈ S ∧ ‖U‖ ≤ M ∧
        ∀ v ∈ s, ‖U v - T v‖ < ε ∧ ‖star U v - star T v‖ < ε) :
    BoundedStrongStar S T := by
  choose U hU hbound hconv using fun (i : Finset H.E × ℕ) =>
    h i.1 (1 / ((i.2 : ℝ) + 1)) (by positivity)
  have he (v : H.E) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in atTop, ‖U i v - T v‖ < ε ∧ ‖star (U i) v - star T v‖ < ε := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop ({v}, n)] with i hi
    have hii : n ≤ i.2 := hi.2
    have hcast : (n : ℝ) ≤ (i.2 : ℝ) := by exact_mod_cast hii
    have hlt := (one_div_le_one_div_of_le (by positivity : 0 < (n : ℝ) + 1)
      (add_le_add hcast (le_rfl : (1 : ℝ) ≤ 1))).trans_lt hn
    have hv := hconv i v (hi.1 (Finset.mem_singleton_self v))
    exact ⟨hv.1.trans hlt, hv.2.trans hlt⟩
  refine ⟨_, atTop, inferInstance, U, M, hU, hbound, ?_, ?_⟩
  · exact fun v => Metric.tendsto_nhds.mpr fun ε hε =>
      (he v ε hε).mono fun i hi => by simpa only [dist_eq_norm] using hi.1
  · exact fun v => Metric.tendsto_nhds.mpr fun ε hε =>
      (he v ε hε).mono fun i hi => by simpa only [dist_eq_norm] using hi.2

theorem boundedStrongStar_const {S : StarSubalgebra ℂ (Op H)} {T : Op H} (h : T ∈ S) :
    BoundedStrongStar S T :=
  ⟨Unit, pure (), inferInstance, fun _ => T, ‖T‖, fun _ => h, fun _ => le_rfl,
    fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds⟩

theorem boundedStrongStar_map {S : StarSubalgebra ℂ (Op H)} {B : Op H}
    {S' : StarSubalgebra ℂ (Op K)} (F : Op H → Op K)
    (hS : ∀ T ∈ S, F T ∈ S') (hN : ∀ T, ‖F T‖ ≤ ‖T‖)
    (hstar : ∀ T, F (star T) = star (F T))
    (hstrong : ∀ {ι : Type} {l : Filter ι} {A : ι → Op H} {T : Op H} {M : ℝ},
      (∀ i, ‖A i‖ ≤ M) → (∀ v, Tendsto (fun i => A i v) l (𝓝 (T v))) →
      ∀ v, Tendsto (fun i => F (A i) v) l (𝓝 (F T v)))
    (hB : BoundedStrongStar S B) : BoundedStrongStar S' (F B) := by
  obtain ⟨ι,l,hl,A,M,hA,hM,h,hAdj⟩ := hB
  refine ⟨ι,l,hl,F ∘ A,M,fun i => hS _ (hA i),fun i => (hN _).trans (hM i),
    hstrong hM h,fun v => ?_⟩
  simpa only [Function.comp_apply, hstar] using hstrong
    (fun i => by simpa only [norm_star] using hM i) hAdj v

/-- Bounded strong-star limits form a star algebra. In multiplication
the two approximating nets are taken on the product filter. -/
def boundedStrongStarAlgebra (S : StarSubalgebra ℂ (Op H)) : StarSubalgebra ℂ (Op H) where
  carrier := {T | BoundedStrongStar S T}
  algebraMap_mem' c := boundedStrongStar_const (S.algebraMap_mem c)
  add_mem' := by
    rintro T U ⟨ι,l,hl,A,M,hA,hM,ha,hadj⟩ ⟨κ,m,hm,B,N,hB,hN,hb,hbdj⟩
    let := hl
    let := hm
    refine ⟨ι × κ, l ×ˢ m, inferInstance, fun i => A i.1 + B i.2, M + N,
      fun i => S.add_mem (hA i.1) (hB i.2),
      fun i => (norm_add_le _ _).trans (add_le_add (hM i.1) (hN i.2)), ?_, ?_⟩
    · intro v
      exact ((ha v).comp tendsto_fst).add ((hb v).comp tendsto_snd)
    · intro v
      simpa only [star_add, add_apply, Function.comp_apply] using
        ((hadj v).comp tendsto_fst).add ((hbdj v).comp tendsto_snd)
  mul_mem' := by
    rintro T U ⟨ι,l,hl,A,M,hA,hM,ha,hadj⟩ ⟨κ,m,hm,B,N,hB,hN,hb,hbdj⟩
    let := hl
    let := hm
    refine ⟨ι × κ, l ×ˢ m, inferInstance, fun i => A i.1 * B i.2, M * N,
      fun i => S.mul_mem (hA i.1) (hB i.2), fun i => (norm_mul_le _ _).trans
        (mul_le_mul (hM i.1) (hN i.2) (norm_nonneg _) ((norm_nonneg _).trans (hM i.1))), ?_, ?_⟩
    · intro v
      exact movingInput (fun i : ι × κ => hM i.1)
        (fun v => (ha v).comp tendsto_fst) ((hb v).comp tendsto_snd)
    · intro v
      simp only [star_mul, mul_apply_eq_comp]
      exact movingInput (fun i : ι × κ => by simpa only [norm_star] using hN i.2)
        (fun v => (hbdj v).comp tendsto_snd) ((hadj v).comp tendsto_fst)
  star_mem' := by
    rintro T ⟨ι,l,hl,A,M,hA,hM,ha,hadj⟩
    exact ⟨ι,l,hl,fun i => star (A i),M,fun i => S.star_mem' (hA i),
      fun i => by simpa only [norm_star] using hM i, hadj, by simpa only [star_star] using ha⟩

theorem unitApprox_of_mem_boundedStrongStarAlgebra {S : StarSubalgebra ℂ (Op H)} {T : Op H}
    (h : T ∈ boundedStrongStarAlgebra S) (hT : ‖T‖ ≤ 1) (s : Finset H.E) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ S, ‖U‖ ≤ 1 ∧ ∀ v ∈ s, ‖U v - T v‖ < ε := by
  obtain ⟨ι,l,hl,A,M,hA,hM,ha,hadj⟩ := h
  let := hl
  exact unitApprox_of_boundedStrongStar S A T (le_max_left 1 M) hT hA
    (fun i => (hM i).trans (le_max_right 1 M)) ha hadj s hε

theorem markedStrongOnTotal {ι J : Type} {l : Filter ι} {v : J → H.E} (hv : Total v)
    {A : ι → Op H} {T : Op H} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ i, ‖A i‖ ≤ M) (h : ∀ j, Tendsto (fun i => A i (v j)) l (𝓝 (T (v j)))) :
    ∀ x : H.E, Tendsto (fun i => A i x) l (𝓝 (T x)) := by
  have hs (f : J →₀ ℂ) :
      Tendsto (fun i => A i (Finsupp.linearCombination ℂ v f)) l
        (𝓝 (T (Finsupp.linearCombination ℂ v f))) := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    exact tendsto_finsetSum _ fun j _ => (h j).const_smul (f j)
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (2 * (1 + M + ‖T‖))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp hv x δ hδ
  let y := Finsupp.linearCombination ℂ v f
  have hxy : dist x y < δ := hf
  filter_upwards [Metric.tendsto_nhds.mp (hs f) (ε / 2) (half_pos hε)] with i hi
  have ha : dist (A i x) (A i y) ≤ M * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (A i).le_of_opNorm_le (hA i) _
  have ht : dist (T y) (T x) ≤ ‖T‖ * dist x y := by
    rw [dist_eq_norm, dist_comm x y, dist_eq_norm, ← map_sub]
    exact T.le_opNorm _
  have he : (M + ‖T‖) * δ ≤ ε / 2 := by
    have hδ' : 2 * (1 + M + ‖T‖) * δ = ε := by
      dsimp [δ]
      field_simp
    nlinarith only [hδ', hδ.le]
  have htriangle := dist_triangle4 (A i x) (A i y) (T y) (T x)
  change dist (A i y) (T y) < ε / 2 at hi
  have ha' := ha.trans (mul_le_mul_of_nonneg_left hxy.le hM)
  have ht' := ht.trans (mul_le_mul_of_nonneg_left hxy.le (norm_nonneg T))
  change dist (A i x) (T x) < ε
  linarith [add_mul M ‖T‖ δ]

open InnerProductSpace

private theorem rankOne_span_mem {ι : Type} (v : ι → H.E)
    {S : StarSubalgebra ℂ (Op H)}
    (hm : ∀ i j, rankOne ℂ (v i) (v j) ∈ S)
    {u w : H.E} (hu : u ∈ Submodule.span ℂ (range v))
    (hw : w ∈ Submodule.span ℂ (range v)) : rankOne ℂ u w ∈ S := by
  have hleft (w : ι) (u : H.E) (hu : u ∈ Submodule.span ℂ (range v)) :
      rankOne ℂ u (v w) ∈ S := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i,rfl⟩ := hu
      exact hm i w
    | zero => simpa only [map_zero, zero_apply] using (show (0 : Op H) ∈ S from S.zero_mem)
    | add x y _ _ hx hy =>
      simpa only [map_add, add_apply] using
        (show rankOne ℂ x (v w) + rankOne ℂ y (v w) ∈ S from S.add_mem hx hy)
    | smul c x _ hx => simpa only [map_smul, smul_apply] using S.smul_mem hx c
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i,rfl⟩ := hw
    exact hleft i u hu
  | zero => simpa only [map_zero] using (show (0 : Op H) ∈ S from S.zero_mem)
  | add x y _ _ hx hy => simpa only [map_add] using
      (show rankOne ℂ u x + rankOne ℂ u y ∈ S from S.add_mem hx hy)
  | smul c x _ hx =>
    rw [map_smulₛₗ]
    exact S.smul_mem hx ((starRingEnd ℂ) c)

/-- A total family of rank-one tests in the bounded strong-star closure
gives strong approximation of every joint contraction by contractions
in the original star algebra. -/
theorem unitApprox_of_total_rankOne {ι : Type} {S : StarSubalgebra ℂ (Op H)}
    (v : ι → H.E) (hv : Total v)
    (hm : ∀ i j, BoundedStrongStar S (rankOne ℂ (v i) (v j)))
    (T : Op H) (hT : ‖T‖ ≤ 1) (r : Finset H.E) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ S, ‖U‖ ≤ 1 ∧ ∀ w ∈ r, ‖U w - T w‖ < ε := by
  let V (s : Finset ι) : Submodule ℂ H.E := Submodule.span ℂ (s.image v : Set H.E)
  have hfinite (s : Finset ι) : FiniteDimensional ℂ (V s) :=
    FiniteDimensional.span_of_finite ℂ (s.image v).finite_toSet
  let P (s : Finset ι) : Op H := (V s).starProjection
  have hP (s : Finset ι) : ‖P s‖ ≤ 1 :=
    (V s).starProjection_norm_le
  have hvP (w : H.E) : Tendsto (fun s => P s w) atTop (𝓝 w) := by
    change Tendsto (fun s => P s w) atTop (𝓝 ((1 : Op H) w))
    apply markedStrongOnTotal hv zero_le_one hP
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
    change v i = (V s).starProjection (v i)
    exact ((V s).starProjection_eq_self_iff.mpr
      (Submodule.subset_span (Finset.mem_image.mpr ⟨i, hs (Finset.mem_singleton_self i), rfl⟩))).symm
  have hcomp (w : H.E) : Tendsto (fun s => (P s * T * P s) w) atTop (𝓝 (T w)) := by
    simp only [mul_apply_eq_comp]
    have h := movingInput (B := (1 : Op H)) hP
      (fun z => by simpa only [one_apply_eq_self] using hvP z)
      ((T.continuous.tendsto _).comp (hvP w))
    simpa only [one_apply_eq_self, Function.comp_apply] using h
  have hev : ∀ᶠ s in atTop, ∀ w ∈ r, ‖(P s * T * P s) w - T w‖ < ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro w _
    exact (Metric.tendsto_nhds.mp (hcomp w) (ε / 2) (half_pos hε)).mono fun _ h =>
      by simpa only [dist_eq_norm] using h
  obtain ⟨s, hs⟩ := hev.exists
  let K := V s
  let : FiniteDimensional ℂ K := hfinite s
  let b := stdOrthonormalBasis ℂ K
  have hsub (z : K) : (z : H.E) ∈ Submodule.span ℂ (range v) :=
    Submodule.span_mono (by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact mem_range_self i) z.property
  have hS : P s * T * P s ∈ boundedStrongStarAlgebra S := by
    have hP' : P s = ∑ i, rankOne ℂ (b i : H.E) (b i : H.E) :=
      b.starProjection_eq_sum_rankOne
    have hsum : P s * T * P s =
        ∑ i, rankOne ℂ (P s (T (b i : H.E))) (b i : H.E) := by
      rw [show P s * T * P s = (P s * T) *
        (∑ i, rankOne ℂ (b i : H.E) (b i : H.E)) from congrArg ((P s * T) * ·) hP']
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => comp_rankOne _ _ _
    rw [hsum]
    apply (boundedStrongStarAlgebra S).sum_mem
    intro i _
    exact rankOne_span_mem v hm (hsub (K.orthogonalProjectionOnto (T (b i : H.E)))) (hsub (b i))
  have hn : ‖P s * T * P s‖ ≤ 1 := by
    have hpt : ‖P s * T‖ ≤ 1 := (norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg T) (hP s)).trans hT)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hP s)).trans hpt)
  obtain ⟨U, hU, hUn, hconv⟩ :=
    unitApprox_of_mem_boundedStrongStarAlgebra hS hn r (half_pos hε)
  refine ⟨U, hU, hUn, fun w hw => ?_⟩
  rw [← sub_add_sub_cancel (U w) ((P s * T * P s) w) (T w)]
  exact (norm_add_le _ _).trans_lt (by linarith [hconv w hw, hs w hw])

end QG.Scalar.Laboratory.MarkedDensity
