import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPhysical

/-! Positive dilation of the physical cubic vertex and its signed gap quotient. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel Boson Boson.TensorTests Fields _root_.QG.Scalar.Geometry
open private wickVertexInput wickVertexWeight wickVertexScreen wickVertexMomenta_smul
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexChart
open private wickVertexSignedPosition wickVertexTensorLeg wickVertexTensorBare wickVertexTensorRow
  wickVertexScalarContraction wickVertexScalarIncident wickVertexTensorIncident
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPhysical
open private phaseDirection from QG.Boson.Symbol.PlaneJet
open private rareSplitGap_smul from QG.Scalar.Fields.Returns.Laws.RareScalarFilters

private theorem fastCubic_numerator_scale (c : Constants) {a : ℝ} (ha : 0 < a)
    (b₀ b₁ b₂ : Component) (q : WickVertexMomenta) :
    wickVertexPhysicalNumerator c b₀ b₁ b₂ (wickVertexInput (a • q)) =
      ((a ^ 2 : ℝ) : ℂ) * wickVertexPhysicalNumerator c b₀ b₁ b₂ (wickVertexInput q) := by
  let d := wickVertexInput q
  let e := wickVertexInput (a • q)
  have hpos (j : Fin 3) : (e j).1 = a • (d j).1 := by
    simp only [d, e, wickVertexInput, wickVertexMomenta_smul, Pi.smul_apply]
  have hrad (j : Fin 3) : (e j).2.1 = a * (d j).2.1 := by
    simp only [d, e, wickVertexInput, wickVertexMomenta_smul, Pi.smul_apply,
      norm_smul, Real.norm_of_nonneg ha.le]
  have hscreen (j : Fin 3) : (e j).2.2 = (d j).2.2 := by
    funext b b'
    change wickVertexScreen (e j).1 b b' = wickVertexScreen (d j).1 b b'
    rw [hpos]
    exact radialMeshScreen_scale b b' _ ha.ne'
  have hperimeter : wickVertexPerimeter e = a * wickVertexPerimeter d := by
    simp only [wickVertexPerimeter, hrad, Finset.mul_sum]
  have hgap : wickVertexGap e = a * wickVertexGap d := by
    simp only [wickVertexGap, hrad]
    ring
  have hgapRatio : wickVertexGap e / wickVertexPerimeter e =
      wickVertexGap d / wickVertexPerimeter d := by
    rw [hgap, hperimeter, mul_div_mul_left _ _ ha.ne']
  have hradRatio (j : Fin 3) : (e j).2.1 / wickVertexPerimeter e =
      (d j).2.1 / wickVertexPerimeter d := by
    rw [hrad, hperimeter, mul_div_mul_left _ _ ha.ne']
  have hsigned (j : Fin 3) :
      wickVertexSignedPosition e j = a • wickVertexSignedPosition d j := by
    simp only [wickVertexSignedPosition, hpos]
    split <;> simp only [smul_neg]
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hphase (j : Fin 3) (i : Axis) :
      phaseDirection (wickVertexSignedPosition e j) i / (wickVertexPerimeter e : ℂ) =
        phaseDirection (wickVertexSignedPosition d j) i / (wickVertexPerimeter d : ℂ) := by
    rw [hsigned, hperimeter]
    simp only [phaseDirection, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    rw [mul_div_assoc, mul_div_mul_left _ _ haC, ← mul_div_assoc]
  have hjet (j : Fin 3) (v : Fibre) :
      wickVertexTensorLeg e j v = wickVertexTensorLeg d j v := by
    simp only [wickVertexTensorLeg, hphase, hradRatio]
  have hbare (b : Spins 3) :
      wickVertexTensorBare c b e = ((a ^ 2 : ℝ) : ℂ) * wickVertexTensorBare c b d := by
    simp only [wickVertexTensorBare, hjet, hgapRatio]
    rw [hperimeter]
    push_cast
    ring
  have hrow (i j : Axis) (b b' : Component) :
      wickVertexTensorRow c i j b b' e =
        ((a ^ 2 : ℝ) : ℂ) * wickVertexTensorRow c i j b b' d := by
    simp only [wickVertexTensorRow, hbare, hscreen, Finset.mul_sum, mul_assoc]
  have hcontract (t s r : Fin 3) (i j : Axis) :
      wickVertexScalarContraction e t s r i j =
        ((a ^ 2 : ℝ) : ℂ) * wickVertexScalarContraction d t s r i j := by
    simp only [wickVertexScalarContraction, hpos, hscreen, PiLp.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun l _ => ?_))
    ring
  change wickVertexPhysicalNumerator c b₀ b₁ b₂ e =
    ((a ^ 2 : ℝ) : ℂ) * wickVertexPhysicalNumerator c b₀ b₁ b₂ d
  rcases b₀ with b₀ | b₀ <;> rcases b₁ with b₁ | b₁ <;> rcases b₂ with b₂ | b₂
  all_goals simp only [wickVertexPhysicalNumerator, hrow, wickVertexScalarIncident,
    wickVertexTensorIncident, hcontract, hgapRatio, mul_zero]
  all_goals ring

private theorem fastCubic_vertex_scale (c : Constants) {a : ℝ} (ha : 0 < a)
    (b₀ b₁ b₂ : Component) (q : WickVertexMomenta) :
    relativeEntry_wickShell_physicalVertex c b₀ b₁ b₂ (a • q) =
      (Real.sqrt a : ℂ) * relativeEntry_wickShell_physicalVertex c b₀ b₁ b₂ q := by
  have hweight (k : Space3) :
      wickVertexWeight (a • k) = (Real.sqrt a)⁻¹ * wickVertexWeight k := by
    rw [wickVertexWeight, norm_smul, Real.norm_of_nonneg ha.le,
      Real.mul_rpow ha.le (norm_nonneg _), Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow]
    rfl
  have hroot : (Real.sqrt a)⁻¹ ^ 3 * a ^ 2 = Real.sqrt a := by
    calc
      _ = (Real.sqrt a)⁻¹ ^ 3 * ((Real.sqrt a) ^ 2) ^ 2 := by rw [Real.sq_sqrt ha.le]
      _ = _ := by field_simp [ne_of_gt (Real.sqrt_pos.mpr ha)]
  simp only [relativeEntry_wickShell_physicalVertex, relativeEntry_wickShell_vertex,
    wickVertexMomenta_smul, Pi.smul_apply, hweight, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, fastCubic_numerator_scale c ha,
    ← Complex.real_smul, ← mul_smul]
  rw [mul_right_comm, hroot]

/-- The uncut physical vertex is homogeneous of degree one half under common
positive dilation of the two daughter momenta. -/
theorem fastCubic_scale (c : Constants) {a : ℝ} (ha : 0 < a)
    (b₀ b₁ b₂ : Component) (z : Space3 × Space3) :
    relativeEntry_wickShell_physicalVertex c b₀ b₁ b₂ (wickVertexPlane (a • z)) =
      (Real.sqrt a : ℂ) * relativeEntry_wickShell_physicalVertex c b₀ b₁ b₂
        (wickVertexPlane z) := by
  have hplane : wickVertexPlane (a • z) = a • wickVertexPlane z := by
    simp only [wickVertexPlane, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_add]
  rw [hplane, fastCubic_vertex_scale c ha]

/-- The corresponding signed gap quotient is homogeneous of degree minus one
half, with the identity valid also at zero gap. -/
theorem fastCubic_divided_scale (c : Constants) {a : ℝ} (ha : 0 < a)
    (b₀ b₁ b₂ : Component) (z : Space3 × Space3) :
    (Real.sqrt a : ℂ) *
      (relativeEntry_wickShell_physicalVertex c b₀ b₁ b₂ (wickVertexPlane (a • z)) /
        (rareSplitGap (a • z) : ℂ)) =
    relativeEntry_wickShell_physicalVertex c b₀ b₁ b₂ (wickVertexPlane z) /
      (rareSplitGap z : ℂ) := by
  rw [fastCubic_scale c ha, rareSplitGap_smul ha.le, Complex.ofReal_mul, ← mul_div_assoc,
    ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt ha.le]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ha.ne')

end QG.Scalar.Scattering
