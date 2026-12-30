import QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitRealSpan
import QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitModularOperator
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The unrestricted Hilbert sum of the scalar interval graphs. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped ENNReal Topology ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open private first_dense from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitTomita

variable {ι : Type*}

abbrev AreaScalarLogit (c : Constants) := Lp ℂ 2 (areaMonopoleLogitMeasure c)

/-- The angular Hilbert sum with the scalar covariance measure in every channel. -/
abbrev AreaAngularLogit (ι : Type*) (c : Constants) :=
  lp (fun _ : ι => AreaScalarLogit c) 2

private abbrev eval (c : Constants) (i : ι) :
    AreaAngularLogit ι c →L[ℂ] AreaScalarLogit c :=
  lp.evalCLM ℂ (fun _ : ι => AreaScalarLogit c) 2 i

/-- Closed real space obtained by imposing the scalar real space in every channel. -/
def areaAngularLogitReal (ι : Type*) (c : Constants) :
    Submodule ℝ (AreaAngularLogit ι c) where
  carrier := {v | ∀ i, v i ∈ areaMonopoleLogitClosedRealSpan c}
  zero_mem' _ := (areaMonopoleLogitClosedRealSpan c).zero_mem
  add_mem' hv hw i := (areaMonopoleLogitClosedRealSpan c).add_mem (hv i) (hw i)
  smul_mem' r _ hv i := (areaMonopoleLogitClosedRealSpan c).smul_mem r (hv i)

theorem areaAngularLogitReal_isClosed (ι : Type*) (c : Constants) :
    IsClosed (areaAngularLogitReal ι c : Set (AreaAngularLogit ι c)) := by
  change IsClosed {v : AreaAngularLogit ι c | ∀ i, v i ∈ closure (areaMonopoleLogitRealTests c)}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_closure.preimage (eval c i).continuous

/-- Finite sums of the original scalar real tests placed in individual
angular modes generate the full real space after Hilbert closure. -/
theorem areaAngularLogitReal_core (ι : Type*) [DecidableEq ι] (c : Constants) :
    (Submodule.span ℝ {v : AreaAngularLogit ι c | ∃ i : ι, ∃ w ∈ areaMonopoleLogitRealTests c,
      v = lp.single 2 i w}).topologicalClosure = areaAngularLogitReal ι c := by
  let S : Submodule ℝ (AreaAngularLogit ι c) :=
    Submodule.span ℝ {v | ∃ i : ι, ∃ w ∈ areaMonopoleLogitRealTests c, v = lp.single 2 i w}
  change S.topologicalClosure = _
  have hMem (i : ι) {w : AreaScalarLogit c} (hw : w ∈ areaMonopoleLogitClosedRealSpan c) :
      lp.single 2 i w ∈ S.topologicalClosure := by
    change w ∈ closure (areaMonopoleLogitRealTests c) at hw
    have hs := (lp.isometry_single (E := fun _ : ι => AreaScalarLogit c) (p := 2) i).continuous
    exact closure_mono (by
      rintro _ ⟨x, hx, rfl⟩
      exact Submodule.subset_span ⟨i, x, hx, rfl⟩)
      (image_closure_subset_closure_image hs ⟨w, hw, rfl⟩)
  apply le_antisymm
  · change (closure (S : Set (AreaAngularLogit ι c))) ⊆ _
    apply closure_minimal _ (areaAngularLogitReal_isClosed ι c)
    apply Submodule.span_le.mpr
    rintro _ ⟨i, w, hw, rfl⟩ j
    by_cases hj : j = i
    · subst j
      rw [lp.single_apply_self]
      exact subset_closure hw
    · rw [lp.single_apply_ne _ _ _ hj]
      exact (areaMonopoleLogitClosedRealSpan c).zero_mem
  · intro v hv
    have hs := lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ⊤) v
    exact isClosed_closure.mem_of_tendsto hs (Eventually.of_forall fun F =>
      Submodule.sum_mem _ fun i _ => hMem i (hv i))

/-- The maximal direct sum graph. The ambient pair is square summable in
both entries, which enforces the total graph-domain summability. -/
def areaAngularLogitTomitaGraph (ι : Type*) (c : Constants) :
    Set (AreaAngularLogit ι c × AreaAngularLogit ι c) :=
  {uv | ∀ i, (uv.1 i, uv.2 i) ∈ range (areaMonopoleLogitTomitaPair c)}

theorem areaAngularLogitTomita_closed (ι : Type*) (c : Constants) :
    IsClosed (areaAngularLogitTomitaGraph ι c) := by
  change IsClosed {uv : AreaAngularLogit ι c × AreaAngularLogit ι c |
    ∀ i, (uv.1 i, uv.2 i) ∈ range (areaMonopoleLogitTomitaPair c)}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => (areaMonopoleLogitTomitaPair_isClosed c).preimage
    (((eval c i).continuous.comp continuous_fst).prodMk
      ((eval c i).continuous.comp continuous_snd))

/-- The joined graph is the ordinary Tomita graph of the actual joined
real space. -/
theorem areaAngularLogitTomita_coordinates (ι : Type*) (c : Constants) :
    areaAngularLogitTomitaGraph ι c = areaMonopoleTomitaCoordinates (AreaAngularLogit ι c) ''
      ((areaAngularLogitReal ι c : Set (AreaAngularLogit ι c)) ×ˢ
        (areaAngularLogitReal ι c : Set (AreaAngularLogit ι c))) := by
  ext uv
  have hComm (i : ι) :
      (areaMonopoleTomitaCoordinates (AreaScalarLogit c)).symm (uv.1 i, uv.2 i) =
        (((areaMonopoleTomitaCoordinates (AreaAngularLogit ι c)).symm uv).1 i,
         ((areaMonopoleTomitaCoordinates (AreaAngularLogit ι c)).symm uv).2 i) := rfl
  constructor
  · intro h
    let xy := (areaMonopoleTomitaCoordinates (AreaAngularLogit ι c)).symm uv
    refine ⟨xy, ⟨?_, ?_⟩, (areaMonopoleTomitaCoordinates _).apply_symm_apply _⟩
    · intro i
      have hi := h i
      rw [areaMonopoleLogitTomita_closedRealSpan] at hi
      obtain ⟨z, hz, he⟩ := hi
      have h' := (areaMonopoleTomitaCoordinates (AreaScalarLogit c)).symm_apply_eq.mpr he.symm
      rw [hComm i] at h'
      change xy.1 i ∈ areaMonopoleLogitClosedRealSpan c
      have heq : xy.1 i = z.1 := congrArg Prod.fst h'
      rw [heq]
      exact hz.1
    · intro i
      have hi := h i
      rw [areaMonopoleLogitTomita_closedRealSpan] at hi
      obtain ⟨z, hz, he⟩ := hi
      have h' := (areaMonopoleTomitaCoordinates (AreaScalarLogit c)).symm_apply_eq.mpr he.symm
      rw [hComm i] at h'
      change xy.2 i ∈ areaMonopoleLogitClosedRealSpan c
      have heq : xy.2 i = z.2 := congrArg Prod.snd h'
      rw [heq]
      exact hz.2
  · rintro ⟨xy, hxy, rfl⟩ i
    rw [areaMonopoleLogitTomita_closedRealSpan]
    exact ⟨(xy.1 i, xy.2 i), ⟨hxy.1 i, hxy.2 i⟩, rfl⟩

/-- Separation holds without a finite angular cutoff. -/
theorem areaAngularLogitReal_separating (c : Constants) {x y : AreaAngularLogit ι c}
    (hx : x ∈ areaAngularLogitReal ι c) (hy : y ∈ areaAngularLogitReal ι c)
    (h : x + Complex.I • y = 0) : x = 0 ∧ y = 0 := by
  have hOne (i : ι) : x i = 0 ∧ y i = 0 :=
    areaMonopoleLogitRealSpan_separating c (hx i) (hy i)
      (congrArg (fun v : AreaAngularLogit ι c => v i) h)
  exact ⟨lp.ext (funext fun i => (hOne i).1), lp.ext (funext fun i => (hOne i).2)⟩

/-- Single-valued reflection in each scalar component of the joined graph. -/
theorem areaAngularLogitTomita_mem_iff (c : Constants) (v w : AreaAngularLogit ι c) :
    (v,w) ∈ areaAngularLogitTomitaGraph ι c ↔
      ∀ i, w i =ᵐ[volume] areaMonopoleLogitTomita (v i) :=
  forall_congr' fun _ => areaMonopoleLogitTomitaPair_mem_range_iff c _ _

/-- The dense first projection of the direct-sum graph uses all finite-mode
vectors and the density of the original scalar graph domain. -/
theorem areaAngularLogitTomita_dense_domain (ι : Type*) [DecidableEq ι] (c : Constants) :
    Dense (Prod.fst '' areaAngularLogitTomitaGraph ι c) := by
  let S := Prod.fst '' areaAngularLogitTomitaGraph ι c
  let T := Prod.fst '' range (areaMonopoleLogitTomitaPair c)
  have hd : Dense T := by
    change Dense (Prod.fst '' range (areaMonopoleLogitTomitaPair c))
    rw [← range_comp]
    exact first_dense c
  have hSingle (i : ι) (q : AreaScalarLogit c) : lp.single 2 i q ∈ closure S := by
    apply closure_mono _ (image_closure_subset_closure_image
      (lp.isometry_single (E := fun _ : ι => AreaScalarLogit c) (p := 2) i).continuous
      ⟨q, hd q, rfl⟩)
    rintro _ ⟨x, ⟨⟨v, w⟩, hvw, rfl⟩, rfl⟩
    refine ⟨(lp.single 2 i v, lp.single 2 i w), ?_, rfl⟩
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [lp.single_apply_self] using hvw
    · rw [lp.single_apply_ne _ _ _ hj, lp.single_apply_ne _ _ _ hj,
        areaMonopoleLogitTomita_closedRealSpan]
      refine ⟨(0,0), ⟨(areaMonopoleLogitClosedRealSpan c).zero_mem,
        (areaMonopoleLogitClosedRealSpan c).zero_mem⟩, ?_⟩
      change ((0 : AreaScalarLogit c) + Complex.I • 0, 0 - Complex.I • 0) = (0, 0)
      simp
  have hAdd : ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S := by
    rw [show S = Prod.fst '' areaAngularLogitTomitaGraph ι c from rfl, areaAngularLogitTomita_coordinates]
    rintro _ ⟨_, ⟨⟨q,r⟩, ⟨hq,hr⟩, rfl⟩, rfl⟩ _ ⟨_, ⟨⟨w,z⟩, ⟨hw,hz⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨(q+w,r+z), ⟨(areaAngularLogitReal ι c).add_mem hq hw,
      (areaAngularLogitReal ι c).add_mem hr hz⟩, rfl⟩, ?_⟩
    change q+w+Complex.I • (r+z) = (q+Complex.I • r)+(w+Complex.I • z)
    rw [smul_add]
    abel
  have hZero : 0 ∈ S := by
    refine ⟨(0,0), ?_, rfl⟩
    rw [areaAngularLogitTomita_coordinates]
    refine ⟨(0,0), ⟨(areaAngularLogitReal ι c).zero_mem,
      (areaAngularLogitReal ι c).zero_mem⟩, ?_⟩
    change ((0 : AreaAngularLogit ι c) + Complex.I • 0, 0 - Complex.I • 0) = (0, 0)
    simp
  intro v
  have hh := lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ⊤) v
  apply isClosed_closure.mem_of_tendsto hh
  refine Eventually.of_forall fun F => ?_
  induction F using Finset.induction_on with
  | empty => simpa using subset_closure hZero
  | @insert i F hi hF =>
    rw [Finset.sum_insert hi]
    exact map_mem_closure₂ continuous_add (hSingle i (v i)) hF hAdd

/-- Lift an isometric conjugate-linear involution to every coordinate of
an unrestricted square-summable family. -/
private def lpConj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : E ≃ₛₗᵢ[starRingEnd ℂ] E) (hJ : Function.Involutive J) :
    lp (fun _ : ι => E) 2 ≃ₛₗᵢ[starRingEnd ℂ] lp (fun _ : ι => E) 2 := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  let lift (v : lp (fun _ : ι => E) 2) : lp (fun _ : ι => E) 2 :=
    ⟨fun i => J (v i), memℓp_gen (by simpa only [J.norm_map] using
      (Memℓp.summable h2 (lp.memℓp v)))⟩
  have hLift : Function.Involutive lift := fun v => lp.ext (funext fun i => hJ (v i))
  exact {
    toFun := lift
    invFun := lift
    left_inv := hLift
    right_inv := hLift
    map_add' := fun v w => lp.ext (funext fun i => J.map_add (v i) (w i))
    map_smul' := fun z v => lp.ext (funext fun i => J.map_smulₛₗ z (v i))
    norm_map' := fun v => by
      change ‖lift v‖ = ‖v‖
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      have h₁ := lp.norm_rpow_eq_tsum h2 (lift v)
      have h₂ := lp.norm_rpow_eq_tsum h2 v
      simp only [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, Real.rpow_two] at h₁ h₂
      rw [h₁, h₂]
      exact tsum_congr fun i => congrArg (fun x : ℝ => x ^ 2) (J.norm_map (v i)) }

/-- On the coefficient Hilbert space in a real angular basis, conjugation
acts on every complex coefficient. -/
def areaAngularConj (ι : Type*) :
    lp (fun _ : ι => ℂ) 2 ≃ₛₗᵢ[starRingEnd ℂ] lp (fun _ : ι => ℂ) 2 :=
  lpConj {
    toFun := conj
    invFun := conj
    left_inv := star_star
    right_inv := star_star
    map_add' := map_add (starRingEnd ℂ)
    map_smul' z v := map_mul (starRingEnd ℂ) z v
    norm_map' := Complex.norm_conj } star_star

theorem areaAngularConj_apply (v : lp (fun _ : ι => ℂ) 2) (i : ι) :
    areaAngularConj ι v i = conj (v i) := rfl

theorem areaAngularConj_involutive (ι : Type*) : Function.Involutive (areaAngularConj ι) :=
  fun v => lp.ext (funext fun i => star_star (v i))

theorem areaAngularConj_real_smul (r : ℝ) (v : lp (fun _ : ι => ℂ) 2) :
    areaAngularConj ι (r • v) = r • areaAngularConj ι v := by
  apply lp.ext
  funext i
  change conj ((r : ℂ) * v i) = (r : ℂ) * conj (v i)
  rw [map_mul, Complex.conj_ofReal]

/-- Modular conjugation on the angular sum reflects the signed logit
frequency with the scalar compensating weight in each mode. -/
def areaAngularLogitModularConj (ι : Type*) (c : Constants) :
    AreaAngularLogit ι c ≃ₛₗᵢ[starRingEnd ℂ] AreaAngularLogit ι c :=
  lpConj (areaMonopoleLogitModularConj c) (areaMonopoleLogitModularConj_involutive c)

theorem areaAngularLogitModularConj_apply (c : Constants) (v : AreaAngularLogit ι c) (i : ι) :
    areaAngularLogitModularConj ι c v i = areaMonopoleLogitModularConj c (v i) := rfl

theorem areaAngularLogitModularConj_involutive (ι : Type*) (c : Constants) :
    Function.Involutive (areaAngularLogitModularConj ι c) :=
  fun v => lp.ext (funext fun i => areaMonopoleLogitModularConj_involutive c (v i))

/-- The maximal multiplier graph includes square summability of the output
on the entire multiplicity. -/
def areaAngularLogitMulGraph (ι : Type*) (c : Constants) (m : ℝ → ℝ) :
    Set (AreaAngularLogit ι c × AreaAngularLogit ι c) :=
  {uv | ∀ i, (uv.1 i, uv.2 i) ∈ areaMonopoleLogitMulGraph c m}

/-- The joined Tomita graph factors through the maximal modular half-power.
The half-power output uses the conjugate of the given Tomita output, hence
satisfies the full Hilbert summability condition. -/
theorem areaAngularLogitTomita_polar_graph (c : Constants) (u v : AreaAngularLogit ι c) :
    (u,v) ∈ areaAngularLogitTomitaGraph ι c ↔
      ∃ z, (u,z) ∈ areaAngularLogitMulGraph ι c areaMonopoleLogitHalf ∧
        v = areaAngularLogitModularConj ι c z := by
  constructor
  · intro h
    refine ⟨areaAngularLogitModularConj ι c v, ?_,
      (areaAngularLogitModularConj_involutive ι c v).symm⟩
    intro i
    obtain ⟨z, hz, he⟩ := (areaMonopoleLogitTomita_polar_graph c _ _).1 (h i)
    change (u i, areaMonopoleLogitModularConj c (v i)) ∈
      areaMonopoleLogitMulGraph c areaMonopoleLogitHalf
    rw [he, areaMonopoleLogitModularConj_involutive c]
    exact hz
  · rintro ⟨z, hz, rfl⟩ i
    exact (areaMonopoleLogitTomita_polar_graph c _ _).2 ⟨z i, hz i, rfl⟩

/-- The maximal multiplier by `exp(-2π p)` is the modular operator of
the joined real space, characterized by the Tomita form on its full domain. -/
theorem areaAngularLogitDelta_graph_iff_tomita_form [DecidableEq ι]
    (c : Constants) (u z : AreaAngularLogit ι c) :
    (u,z) ∈ areaAngularLogitMulGraph ι c areaMonopoleLogitDelta ↔
      ∃ a, (u,a) ∈ areaAngularLogitTomitaGraph ι c ∧
        ∀ y b : AreaAngularLogit ι c, (y,b) ∈ areaAngularLogitTomitaGraph ι c →
          ⟪a,b⟫_ℂ = ⟪y,z⟫_ℂ := by
  constructor
  · intro h
    choose w hw hform using fun i => (areaMonopoleLogitDelta_graph_iff_tomita_form c _ _).1 (h i)
    have hBound (i : ι) : ‖w i‖^2 ≤ ‖u i‖^2 + ‖z i‖^2 := by
      calc
        ‖w i‖^2 = ‖⟪w i, w i⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ‖⟪u i, z i⟫_ℂ‖ := congrArg norm (hform i _ _ (hw i))
        _ ≤ ‖u i‖ * ‖z i‖ := norm_inner_le_norm _ _
        _ ≤ _ := by nlinarith [sq_nonneg (‖u i‖ - ‖z i‖)]
    have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hSum := (Memℓp.summable h2 (lp.memℓp u)).add (Memℓp.summable h2 (lp.memℓp z))
    have hTwo : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    simp only [hTwo, Real.rpow_two] at hSum
    have hwSum := Summable.of_nonneg_of_le (fun i => sq_nonneg ‖w i‖) hBound hSum
    let a : AreaAngularLogit ι c := ⟨w, memℓp_gen (by simpa only [hTwo, Real.rpow_two] using hwSum)⟩
    refine ⟨a, hw, fun y b hyb => ?_⟩
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    exact tsum_congr fun i => hform i (y i) (b i) (hyb i)
  · rintro ⟨a, ha, hform⟩ i
    apply (areaMonopoleLogitDelta_graph_iff_tomita_form c _ _).2
    refine ⟨a i, ha i, fun y b hyb => ?_⟩
    have hs : (lp.single 2 i y, lp.single 2 i b) ∈ areaAngularLogitTomitaGraph ι c := by
      intro j
      by_cases hj : j = i
      · subst j
        simpa only [lp.single_apply_self] using hyb
      · rw [lp.single_apply_ne _ _ _ hj, lp.single_apply_ne _ _ _ hj,
          areaMonopoleLogitTomita_closedRealSpan]
        refine ⟨(0,0), ⟨(areaMonopoleLogitClosedRealSpan c).zero_mem,
          (areaMonopoleLogitClosedRealSpan c).zero_mem⟩, ?_⟩
        change ((0 : AreaScalarLogit c) + Complex.I • 0, 0 - Complex.I • 0) = (0, 0)
        simp
    simpa only [lp.inner_single_left, lp.inner_single_right] using hform _ _ hs

end QG.Scalar.Laboratory
