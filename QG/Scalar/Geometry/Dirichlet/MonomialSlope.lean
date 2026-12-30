import QG.Scalar.Geometry.Dirichlet.FieldInput
import QG.Scalar.Geometry.Dirichlet.RateCoefficient

/-! Analytic free derivatives of coefficient-weighted spatial rate pairings. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1300000

private def coefficientValue (x : Space3) : ℝ × ScalarCompletion 2 →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (ScalarCompletion 2) + scalarValue x ∘L ContinuousLinearMap.snd ℝ ℝ (ScalarCompletion 2)

private def coefficientMul : ℝ × ScalarCompletion 2 →L[ℝ] Rate →L[ℝ] Rate :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Rate →L[ℝ] Rate).coprod rateMul

private theorem coefficientMul_ae (k : ℝ × ScalarCompletion 2) (u : Rate) :
    ⇑(rateValue (coefficientMul k u)) =ᵐ[volume] fun x => coefficientValue x k * rateValue u x := by
  change ⇑(rateValue (k.1 • u + rateMul k.2 u)) =ᵐ[volume] _
  rw [map_add, map_smul]
  filter_upwards [Lp.coeFn_add (k.1 • rateValue u) (rateValue (rateMul k.2 u)),
    Lp.coeFn_smul k.1 (rateValue u), rateMul_ae k.2 u] with x h₁ h₂ h₃
  simp only [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul, h₃, coefficientValue,
    add_apply, ContinuousLinearMap.comp_apply, add_mul]
  rfl

private def precompose {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : X →L[ℝ] Y) : (Y →L[ℝ] Z) →L[ℝ] X →L[ℝ] Z :=
  (ContinuousLinearMap.compL ℝ X Y Z).flip T

private def rateL2Pair : Rate →L[ℝ] Rate →L[ℝ] ℝ :=
  let I : RealL2 →L[ℝ] RealL2 →L[ℝ] ℝ := innerSL ℝ
  precompose (Z := ℝ) rateValue ∘L I ∘L rateValue

private theorem rateL2Pair_coefficientMul (k : ℝ × ScalarCompletion 2) (u v : Rate) :
    rateL2Pair (coefficientMul k u) v = rateL2Pair (coefficientMul k v) u := by
  change ⟪rateValue (coefficientMul k u), rateValue v⟫_ℝ =
    ⟪rateValue (coefficientMul k v), rateValue u⟫_ℝ
  simp only [L2.inner_def, Real.inner_apply]
  apply integral_congr_ae
  filter_upwards [coefficientMul_ae k u, coefficientMul_ae k v] with x hu hv
  rw [hu, hv]
  ring

private def rateLoad (A : FieldInput →L[ℝ] Rate) : Rate →L[ℝ] Phase →L[ℝ] ℝ :=
  let I : Rate →L[ℝ] Rate →L[ℝ] ℝ := innerSL ℝ
  precompose (Z := ℝ) (A ∘L ContinuousLinearMap.inl ℝ Phase (Auxiliary 2)) ∘L I

private def scalarLoad (J : Phase →L[ℝ] ScalarCompletion 2) : Rate →L[ℝ] Rate →L[ℝ] Phase →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ Rate (ScalarCompletion 2 →L[ℝ] ℝ) (Phase →L[ℝ] ℝ))
    (precompose (Z := ℝ) J) ∘L valuePair

private theorem coefficientValue_fderiv {f : FieldInput → Function3} {C : FieldInput → ℝ × ScalarCompletion 2}
    {z : FieldInput} {v : FieldInput} {x : Space3} {m : ℝ}
    (hC : DifferentiableAt ℝ C z) (he : ∀ᶠ p in 𝓝 z, f p x = coefficientValue x (C p))
    (hd : HasDerivAt (fun t : ℝ => f (z + t • v) x) m 0) :
    coefficientValue x (fderiv ℝ C z v) = m := by
  let line := fun t : ℝ => z + t • v
  have hline : HasDerivAt line v 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
    rw [one_smul] at h
    exact h
  have hline₀ : line 0 = z := by simp [line]
  have hp := hC.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hline₀.symm
  have hq := (coefficientValue x).hasFDerivAt.comp_hasDerivAt 0 hp
  have ht : Tendsto line (𝓝 0) (𝓝 z) := hline₀ ▸ hline.continuousAt.tendsto
  exact (hq.congr_of_eventuallyEq (ht.eventually he)).unique hd

private theorem fderiv_bilinear_apply {X Y Z W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : Y →L[ℝ] Z →L[ℝ] W) {u : X → Y} {v : X → Z} {z : X}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) (p : X) :
    fderiv ℝ (fun x => T (u x) (v x)) z p =
      T (u z) (fderiv ℝ v z p) + T (fderiv ℝ u z p) (v z) := by
  rw [T.fderiv_of_bilinear hu hv]
  rfl

/-- For one coefficient-weighted rate monomial, its actual spatial integral
and its free derivative have analytic representatives. The smoothed test
amplitude is used only in the three stipulated pairing identities. -/
theorem monomialSlope {ι : Type*} [Fintype ι]
    (sm : Amp → Amp) (A B : FieldInput →L[ℝ] Rate)
    (f : FieldInput → Function3) (hf : Coefficient f)
    (J : ι → Phase →L[ℝ] ScalarCompletion 2) (d : ι → FieldInput → Function3)
    (hd : ∀ i, Coefficient (d i))
    (hdf : ∀ᶠ z in 𝓝 0, ∀ (q : Phase) (x : Space3),
      HasDerivAt (fun t : ℝ => f (z + t • (q, 0)) x) (∑ i, d i z x * scalarValue x (J i q)) 0)
    (hA : ∀ v, X 2 v → ∀ u : Rate,
      ⟪u, A (coordinates 2 (sm v), 0)⟫_ℝ = ⟪rateValue u, rateValue (A (coordinates 2 v, 0))⟫_ℝ)
    (hB : ∀ v, X 2 v → ∀ u : Rate,
      ⟪u, B (coordinates 2 (sm v), 0)⟫_ℝ = ⟪rateValue u, rateValue (B (coordinates 2 v, 0))⟫_ℝ)
    (hJ : ∀ i v, X 2 v → ∀ u w : Rate,
      valuePair u w (J i (coordinates 2 (sm v))) =
        ⟪rateValue (rateMul (J i (coordinates 2 v)) u), rateValue w⟫_ℝ) :
    ∃ (a : FieldInput → ℝ) (L : FieldInput → (Phase →L[ℝ] ℝ)),
      AnalyticAt ℝ a 0 ∧ AnalyticAt ℝ L 0 ∧
      ∀ᶠ z in 𝓝 0, Integrable (fun x => f z x * rateValue (A z) x * rateValue (B z) x) ∧
        a z = (∫ x, f z x * rateValue (A z) x * rateValue (B z) x) ∧
        ∀ v, X 2 v → fderiv ℝ a z (coordinates 2 v, 0) = L z (coordinates 2 (sm v)) := by
  obtain ⟨c, U, hc, hU, _, he⟩ := hf
  let C := fun z : FieldInput => (c z, U z)
  have hC : AnalyticAt ℝ C 0 := hc.prod hU
  have hrep : ∀ᶠ z in 𝓝 0, ∀ x, f z x = coefficientValue x (C z) := he
  have hweighted (i : ι) := (hd i).times_rate A
  choose D hD _ _ hD_ae using hweighted
  let P := fun z => coefficientMul (C z) (A z)
  let Q := fun z => coefficientMul (C z) (B z)
  let a := fun z => rateL2Pair (P z) (B z)
  let L := fun z => rateLoad B (P z) + rateLoad A (Q z) + ∑ i, scalarLoad (J i) (D i z) (B z)
  have hP (z : FieldInput) (hz : AnalyticAt ℝ C z) : AnalyticAt ℝ P z :=
    (coefficientMul.analyticAt_bilinear (C z, A z)).comp
      (f := fun p : FieldInput => (C p, A p)) (hz.prod (A.analyticAt z))
  have hQ : AnalyticAt ℝ Q 0 :=
    (coefficientMul.analyticAt_bilinear (C 0, B 0)).comp
      (f := fun p : FieldInput => (C p, B p)) (hC.prod (B.analyticAt 0))
  have ha : AnalyticAt ℝ a 0 :=
    (rateL2Pair.analyticAt_bilinear (P 0, B 0)).comp
      (f := fun p : FieldInput => (P p, B p)) ((hP 0 hC).prod (B.analyticAt 0))
  have hLsum : AnalyticAt ℝ (fun z => ∑ i, scalarLoad (J i) (D i z) (B z)) 0 := by
    apply Finset.analyticAt_fun_sum
    intro i _
    exact ((scalarLoad (J i)).analyticAt_bilinear (D i 0, B 0)).comp
      (f := fun p : FieldInput => (D i p, B p)) ((hD i).prod (B.analyticAt 0))
  have hL : AnalyticAt ℝ L 0 :=
    ((((rateLoad B).analyticAt (P 0)).comp (f := P) (hP 0 hC)).fun_add
      (((rateLoad A).analyticAt (Q 0)).comp (f := Q) hQ)).fun_add hLsum
  have hDall : ∀ᶠ z in 𝓝 0, ∀ i, ⇑(rateValue (D i z)) =ᵐ[volume]
      fun x => d i z x * rateValue (A z) x := eventually_all.mpr hD_ae
  refine ⟨a, L, ha, hL, ?_⟩
  filter_upwards [hC.eventually_analyticAt, hrep.eventually_nhds, hdf, hDall] with z hCz hrepz hdz hDz
  have heP : (fun x => rateValue (P z) x * rateValue (B z) x) =ᵐ[volume]
      fun x => f z x * rateValue (A z) x * rateValue (B z) x := by
    filter_upwards [coefficientMul_ae (C z) (A z)] with x hx
    rw [hrepz.self_of_nhds x, hx]
  refine ⟨((Lp.memLp (rateValue (P z))).integrable_mul (Lp.memLp (rateValue (B z)))).congr heP, ?_, ?_⟩
  · change ⟪rateValue (P z), rateValue (B z)⟫_ℝ = _
    rw [L2.inner_def]
    exact integral_congr_ae (by simpa only [Real.inner_apply] using heP)
  intro v hv
  let q := coordinates 2 v
  let k := fderiv ℝ C z (q, 0)
  have hcoeff (x : Space3) : coefficientValue x k = ∑ i, d i z x * scalarValue x (J i q) :=
    coefficientValue_fderiv (C := C) (v := (q, 0))
      hCz.differentiableAt (hrepz.mono fun _ h => h x) (hdz q x)
  let W := fun i => rateValue (rateMul (J i q) (D i z))
  have hproduct : rateValue (coefficientMul k (A z)) = ∑ i, W i := by
    apply Lp.ext
    have hW (i : ι) : ⇑(W i) =ᵐ[volume]
        fun x => scalarValue x (J i q) * (d i z x * rateValue (A z) x) :=
      (rateMul_ae (J i q) (D i z)).trans ((hDz i).mono fun x hx => congrArg (scalarValue x (J i q) * ·) hx)
    filter_upwards [coefficientMul_ae k (A z), Lp.coeFn_fun_finsetSum Finset.univ W,
      ae_all_iff.mpr hW] with x hx hsum hWi
    rw [hx, hsum, hcoeff, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hWi i]; ring
  have hP' : fderiv ℝ P z (q, 0) = coefficientMul (C z) (A (q, 0)) + coefficientMul k (A z) := by
    have h := fderiv_bilinear_apply coefficientMul (u := C) (v := (A : FieldInput → Rate))
      hCz.differentiableAt A.differentiableAt
      ((q, 0) : FieldInput)
    rw [A.fderiv] at h
    exact h
  have ha' : fderiv ℝ a z (q, 0) =
      rateL2Pair (P z) (B (q, 0)) + rateL2Pair (coefficientMul (C z) (A (q, 0))) (B z) +
      rateL2Pair (coefficientMul k (A z)) (B z) := by
    have h := fderiv_bilinear_apply rateL2Pair (u := P) (v := (B : FieldInput → Rate))
      (hP z hCz).differentiableAt B.differentiableAt
      ((q, 0) : FieldInput)
    rw [B.fderiv, hP', map_add, add_apply, ← add_assoc] at h
    exact h
  have hright : rateL2Pair (P z) (B (q, 0)) = rateLoad B (P z) (coordinates 2 (sm v)) :=
    (hB v hv (P z)).symm
  have hleft : rateL2Pair (coefficientMul (C z) (A (q, 0))) (B z) =
      rateLoad A (Q z) (coordinates 2 (sm v)) :=
    (rateL2Pair_coefficientMul _ _ _).trans (hA v hv (Q z)).symm
  have hmiddle : rateL2Pair (coefficientMul k (A z)) (B z) =
      ∑ i, scalarLoad (J i) (D i z) (B z) (coordinates 2 (sm v)) := by
    change ⟪rateValue (coefficientMul k (A z)), rateValue (B z)⟫_ℝ = _
    rw [hproduct, sum_inner]
    exact Finset.sum_congr rfl fun i _ => (hJ i v hv (D i z) (B z)).symm
  change fderiv ℝ a z (q, 0) = _
  rw [ha', hright, hleft, hmiddle]
  simp only [L, add_apply, _root_.sum_apply]


end QG.Scalar.Geometry.Dirichlet
