import QG.Scalar.Scattering.Trees.Vertices.WardVariationAlgebra

/-! Exact first variation along differences supported on a single label. -/

noncomputable section
open scoped BigOperators Matrix
namespace QG.Scalar.Scattering.WardJet
open ScalarModel WardFrame

variable {ι : Type} [DecidableEq ι]

theorem momentumFrame_constant (k : ι → Four) (i : Index) (z : ℂ) :
    (momentumFrame k).diff i (constant z) = 0 := by
  ext A
  by_cases hA : A = ∅ <;> simp [momentumFrame_diff, jetD, constant_apply, hA,
    derivativeMultiplier, minkowski]

theorem scalarGradient_perturbation (k : ι → Four) {l : ι} {φ φ' : WardJet ι}
    (hφ : SupportedAt l (φ' - φ)) :
    (momentumFrame k).scalarGradient φ' = (momentumFrame k).scalarGradient φ +
      Matrix.of (fun i j => (momentumFrame k).diff i (φ' - φ) * (momentumFrame k).diff j φ +
         (momentumFrame k).diff i φ * (momentumFrame k).diff j (φ' - φ)) := by
  let D := momentumFrame k
  have hzero (i j : Index) : D.diff i (φ' - φ) * D.diff j (φ' - φ) = 0 :=
    supportedAt_product_zero (supportedAt_diff _ _ hφ) (supportedAt_diff _ _ hφ)
  have he : φ' = φ + (φ' - φ) := by abel
  apply Matrix.ext
  intro i j
  change D.diff i φ' * D.diff j φ' = _
  conv_lhs => rw [he, map_add, map_add]
  simp only [scalarGradient, Matrix.add_apply, Matrix.of_apply]
  linear_combination hzero i j

theorem density_variation (k : ι → Four) (l : ι) (α₀ half₀ : ℂ)
    {g h g' h' : Tensor (WardJet ι)} {φ V φ' V' : WardJet ι}
    (hh : (constant half₀ : WardJet ι) + constant half₀ = 1)
    (hsg : gᵀ = g) (hsg' : g'ᵀ = g') (hsh : hᵀ = h)
    (hg : h * g = 1) (gh : g * h = 1) (hg' : h' * g' = 1) (gh' : g' * h' = 1)
    (hV : IsUnit V) (hv : V * V = -g.det) (hv' : V' * V' = -g'.det)
    (hpg : g'.map (omitLabel l) = g.map (omitLabel l))
    (hph : h'.map (omitLabel l) = h.map (omitLabel l))
    (hpφ : omitLabel l φ' = omitLabel l φ) (hpV : omitLabel l V' = omitLabel l V) :
    let D := momentumFrame k
    let α := constant α₀
    let half := constant half₀
    D.density α half g' h' φ' V' - D.density α half g h φ V =
      contract (D.metricEuler α half V g h φ) (g' - g) +
      (φ' - φ) * (V * D.box h (D.connection half g h) φ) +
      ∑ a, D.diff a
        (α * palatiniCurrent (fun i => D.connection half g' h' i - D.connection half g h i) (V • h) a -
          D.scalarCurrent (V • h) φ (φ' - φ) a) := by
  intro D α half
  let Γ := D.connection half g h
  let Γ' := D.connection half g' h'
  let U := fun a => Γ' a - Γ a
  let W := V • h
  let q := φ' - φ
  let P := omitLabel l
  let C := omitCoordinate l k
  let T := α • D.ricci Γ - half • D.scalarGradient φ
  let T' := α • D.ricci Γ' - half • D.scalarGradient φ'
  let G : Tensor (WardJet ι) := Matrix.of fun i j => D.diff i q * D.diff j φ + D.diff i φ * D.diff j q
  have hδg := (tensorSupportedAt_iff l _ _).mp hpg
  have hδh := (tensorSupportedAt_iff l _ _).mp hph
  have hδV := (omitLabel_eq_iff l _ _).mp hpV
  have hδφ := (omitLabel_eq_iff l _ _).mp hpφ
  have hΓ (a : Index) : (Γ' a).map P = (Γ a).map P := by
    have he := C.pull_connection_eq half hh hsg hg gh a
    have he' := C.pull_connection_eq half hh hsg' hg' gh' a
    rw [omitCoordinate_tensor, omitCoordinate_inverse, omitCoordinate_connection] at he he'
    exact he'.trans (by rw [hpg, hph, ← he])
  have hU (a b : Index) : U a * U b = 0 :=
    product_tensorSupported_zero ((tensorSupportedAt_iff l _ _).mp (hΓ a))
      ((tensorSupportedAt_iff l _ _).mp (hΓ b))
  have hR : (D.ricci Γ').map P = (D.ricci Γ).map P := by
    have he := C.ricci_pullback Γ
    have he' := C.ricci_pullback Γ'
    rw [omitCoordinate_tensor] at he he'
    have hΓp : C.pullConnection Γ' = C.pullConnection Γ := funext fun a => by
      rw [omitCoordinate_connection, omitCoordinate_connection, hΓ]
    exact he'.symm.trans (by rw [hΓp, he])
  have hG : (D.scalarGradient φ').map P = (D.scalarGradient φ).map P := by
    have he := C.pull_scalarGradient φ
    have he' := C.pull_scalarGradient φ'
    rw [omitCoordinate_tensor] at he he'
    change D.scalarGradient (P φ) = _ at he
    change D.scalarGradient (P φ') = _ at he'
    rw [hpφ] at he'
    exact he'.symm.trans he
  have hδT : TensorSupportedAt l (T' - T) := by
    apply (tensorSupportedAt_iff l _ _).mp
    apply Matrix.ext
    intro i j
    have hr := congrArg (fun M : Tensor (WardJet ι) => M i j) hR
    have ht := congrArg (fun M : Tensor (WardJet ι) => M i j) hG
    simp only [Matrix.map_apply, P] at hr ht
    simp only [T, T', Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      map_sub, map_mul, hr, ht]
  have hR' : D.ricci Γ' = D.ricci Γ + D.deltaRicci Γ U := by
    have he : Γ' = fun a => Γ a + U a := by funext a; dsimp [U]; abel
    conv_lhs => rw [he]
    exact D.ricci_add_of_squarezero Γ U hU
  have hT' : T' - T = α • D.deltaRicci Γ U - half • G := by
    dsimp only [T', T]
    rw [hR', scalarGradient_perturbation k hδφ, smul_add, smul_add]
    abel
  have hcomp : D.Compatible g Γ := D.connection_compatible half hh hsg gh
  have htor : TorsionFree Γ := D.connection_torsionFree half hsg
  have hW (a i j : Index) : D.diff a (W i j) = weightedDerivative Γ W a i j :=
    D.d_weighted_inverse gh hg hcomp V half hh hV hv a i j
  have hsym : Wᵀ = W := by simp [W, Matrix.transpose_smul, hsh]
  have hscal := D.scalar_integration Γ W φ q htor hW
  have hpal := D.palatini_contracted Γ U W htor hW
  change V' * contract h' T' - V * contract h T =
    contract (-(V • (h * traceAdjust half g h T * h))) (g' - g) +
      q * (V * D.box h Γ φ) +
      ∑ a, D.diff a (α * palatiniCurrent U W a - D.scalarCurrent W φ q a)
  rw [density_expand hδh hδT hδV, inverse_perturbation hg gh' hδg hδh,
    volume_perturbation hh hV gh hv hv' hδg hδV, metric_variation half V g h T _ hsh hg, hT']
  rw [add_assoc]
  apply congrArg (_ + ·)
  rw [← contract_smul_left, contract_sub, contract_smul, contract_smul,
    D.scalar_gradient_variation half hh W hsym φ q, hpal]
  rw [D.box_smul] at hscal
  rw [← sub_eq_iff_eq_add] at hscal
  rw [← hscal]
  have hd (a : Index) : D.diff a α = 0 := momentumFrame_constant k a α₀
  simp only [map_sub, D.product, hd, zero_mul, zero_add, Finset.sum_sub_distrib, Finset.mul_sum]
  abel

end QG.Scalar.Scattering.WardJet
