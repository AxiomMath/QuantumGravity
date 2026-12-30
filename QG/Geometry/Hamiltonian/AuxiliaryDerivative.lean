import QG.Geometry.Hamiltonian.AuxiliaryVariation

/-! First derivative on a product neighborhood, with no relation
between the TT data, the potentials and the lapse and shift corrections. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry.Hamiltonian
open ScalarModel

set_option synthInstance.maxSize 1024

/-- Both integrals in the derivative are absolutely convergent. -/
structure AuxiliaryAt (c : Constants) (Z : FreeData 5) (a : Unknown 5 × Unknown 5) : Prop where
  analytic : AnalyticAt ℝ (fun x : FreeData 5 × Unknown 5 × Unknown 5 =>
    auxiliaryAction c x.1 x.2) (Z,a)
  agreement : FirstAgreement c (readData Z) (readPotential a.1) (readPotential a.2)
  bounds : ResidualBounds c (readData Z) (readPotential a.1) (readPotential a.2)
  variation (v w : Unknown 5) :
    let z := readData Z
    let p := readPotential a.1
    let m := readPotential a.2
    let A := localDensity c z p (readPotential w)
    let B := gaugeDensity c z p m (readPotential v)
    Integrable A ∧ Integrable B ∧
      fderiv ℝ (auxiliaryAction c Z) a (v,w) = (∫ x, A x) - ∫ x, B x

variable {c : Constants} {Z : FreeData 5} {a : Unknown 5 × Unknown 5}

private theorem restrict_analytic (h : AnalyticAt ℝ
    (fun x : FreeData 5 × Unknown 5 × Unknown 5 => auxiliaryAction c x.1 x.2) (Z,a)) :
    AnalyticAt ℝ (auxiliaryAction c Z) a := by
  have hi : AnalyticAt ℝ (fun w : Unknown 5 × Unknown 5 => (Z,w)) a :=
    analyticAt_const.prod analyticAt_id
  have ha := h.comp_of_eq hi rfl
  exact ha

theorem AuxiliaryAt.analyticAt (h : AuxiliaryAt c Z a) :
    AnalyticAt ℝ (auxiliaryAction c Z) a :=
  restrict_analytic h.analytic

private theorem product_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E × E → ℝ} {p m v w : E} {A B : ℝ} (hf : DifferentiableAt ℝ f (p,m))
    (he : f =ᶠ[𝓝 (p,m)] g)
    (hp : HasDerivAt (fun t : ℝ => g (p + t • v,m)) (-B) 0)
    (hm : HasDerivAt (fun t : ℝ => g (p,m + t • w)) A 0) :
    fderiv ℝ f (p,m) (v,w) = A - B := by
  have h := hf.hasFDerivAt.congr_of_eventuallyEq he.symm
  have h₁ : fderiv ℝ f (p,m) (v,0) = -B :=
    (h.comp_hasDerivAt_of_eq 0 ((pair_derivative p v).prodMk (hasDerivAt_const 0 m))
      (by simp)).unique hp
  have h₂ : fderiv ℝ f (p,m) (0,w) = A :=
    (h.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const 0 p).prodMk (pair_derivative m w))
      (by simp)).unique hm
  have e : (v,w) = (0,w) + (v,0) := Prod.ext (zero_add v).symm (add_zero w).symm
  rw [e, map_add, h₁, h₂, sub_eq_add_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 500000 in
private theorem auxiliary_at (L : E →L[ℝ] FreeData 5) (y : E) (p m : Unknown 5)
    (hs : Symmetric c (readData (L y)) (readPotential p))
    (ha : AnalyticAt ℝ (fun x : FreeData 5 × Unknown 5 × Unknown 5 =>
      auxiliaryAction c x.1 x.2) (L y, p, m))
    (hr : ResidualBounds c (readData (L y)) (readPotential p) (readPotential m))
    (he : ∀ᶠ a : Unknown 5 × Unknown 5 in 𝓝 (p,m),
      FirstAgreement c (readData (L y)) (readPotential a.1) (readPotential a.2))
    (hf : FrozenAt c (fun b : E × Unknown 5 => readData (L b.1))
      (fun b => readPotential b.2) (readPotential m) (y,p)) : AuxiliaryAt c (L y) (p,m) := by
  refine ⟨ha, he.self_of_nhds, hr, fun v w => ?_⟩
  let b := fun t : ℝ => (y, p + t • v)
  have hb : b 0 = (y,p) := by simp [b]
  have hd : HasDerivAt b (0,v) 0 :=
    (hasDerivAt_const (0 : ℝ) y).prodMk (pair_derivative p v)
  obtain ⟨hi, hI⟩ := hr.potential_integral hs v
  have hD := (hf.variation b hb hd.differentiableAt).2
  have hA := restrict_analytic ha
  let g := fun a : Unknown 5 × Unknown 5 =>
    potential c (readData (L y)) (readPotential a.1) (readPotential a.2)
  refine ⟨hr.local_integrable w, hi, product_derivative (g := g) hA.differentiableAt
    (he.mono fun _ h => h.eq) ?_ (hr.multiplier_line he.self_of_nhds.original w)⟩
  rw [← hI]
  exact hD

set_option maxHeartbeats 500000 in
private theorem residual_bounds (c : Constants) :
    ∀ᶠ y : FreeData 5 × Unknown 5 × Unknown 5 in 𝓝 0,
      ResidualBounds c (readData y.1) (readPotential y.2.1) (readPotential y.2.2) := by
  let Z : FreeData 5 × Unknown 5 × Unknown 5 → FreeData 5 := Prod.fst
  let P := fun y : FreeData 5 × Unknown 5 × Unknown 5 => y.2.1
  let M := fun y : FreeData 5 × Unknown 5 × Unknown 5 => y.2.2
  have H := fieldBounds_of_analytic (Z := Z) (P := P) rfl rfl analyticAt_fst
    (analyticAt_fst.comp analyticAt_snd)
  have G := fieldBounds_of_analytic (Z := Z) (P := M) rfl rfl analyticAt_fst
    (analyticAt_snd.comp analyticAt_snd)
  have hn : WithConstant (5+2) (fun y => 1 + (readPotential (M y)).u) :=
    (WithConstant.const _ 1).add G.u.adjoin
  have h (i j : Axis) := H.rate c hn G.Y i j
  have hv := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (h i j).smooth.and (h i j).decay.eventually_falls
  filter_upwards [(H.scalar_residual c).decay.eventually_falls,
    eventually_all.mpr fun i => (H.momentum_residual c i).decay.eventually_falls,
    (H.gauge_trace c hn G.Y).decay.eventually_falls,
    eventually_all.mpr fun i => (H.gauge_shift c hn G.Y i).decay.eventually_falls, hv]
    with y hs hp ht hV hX
  refine ⟨hs, hp, ht, hV, fun i j => ?_⟩
  simp only [metric_component]
  exact ⟨(hX i j).1.of_le (by norm_num), (hX i j).2⟩

set_option maxHeartbeats 500000 in
private theorem auxiliary_near_linear (c : Constants) (L : E →L[ℝ] FreeData 5)
    (hs : ∀ y p, Symmetric c (readData (L y)) p) :
    ∀ᶠ b : E × Unknown 5 × Unknown 5 in 𝓝 0, AuxiliaryAt c (L b.1) b.2 := by
  let Z := L ∘L ContinuousLinearMap.fst ℝ E (Unknown 5 × Unknown 5)
  have he := first_agreement (c := c) (Z := Z) (P := fun y => y.2.1) (M := fun y => y.2.2)
    (map_zero Z) rfl rfl (Z.analyticAt _) (analyticAt_fst.comp analyticAt_snd)
    (analyticAt_snd.comp analyticAt_snd)
    (.of_forall fun y => hs y.1 (readPotential y.2.1))
  have h₁ : Tendsto (fun b : E × Unknown 5 × Unknown 5 => (L b.1,b.2)) (𝓝 0) (𝓝 0) :=
    (Z.continuous.tendsto' _ _ (map_zero Z)).prodMk_nhds continuous_snd.continuousAt
  have h₂ : Tendsto (fun b : E × Unknown 5 × Unknown 5 => (b.1,b.2.1)) (𝓝 0) (𝓝 0) :=
    continuous_fst.continuousAt.prodMk_nhds (continuous_fst.comp continuous_snd).continuousAt
  filter_upwards [h₁.eventually (auxiliary_analytic c 5).1.eventually_analyticAt,
    h₁.eventually (residual_bounds c), he.2.2.eventually_nhds,
    h₂.eventually (linear_variation (s := 5) c L hs)] with b ha hr h hF
  have ht : Tendsto (fun w : Unknown 5 × Unknown 5 => (b.1,w)) (𝓝 b.2) (𝓝 b) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact auxiliary_at L b.1 b.2.1 b.2.2 (hs ..) ha hr (ht.eventually h) (hF b.2.2).2

theorem auxiliary_near (c : Constants) :
    ∀ᶠ b : ttData × Unknown 5 × Unknown 5 in 𝓝 0, AuxiliaryAt c b.1.val b.2 :=
  auxiliary_near_linear (E := ↥ttData) c ttData.subtypeL fun y =>
    symmetric_tt c ((ttData_iff _).mp y.property)

end QG.Geometry.Hamiltonian
