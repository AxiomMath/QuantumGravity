import QG.Scalar.Laboratory.Communication.Apertures.ApertureNumbers
import QG.Witness.Dilation

/-! Confidence on the actual aperture instrument from a column approximation.
Only the approximating columns need to lie on the physical quadrature graphs. -/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory.ApertureTransfer

open ScalarModel ScalarModel.Lab Recognition Witness CoherentRadius ApertureNumbers

variable {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ}

private theorem contractive_sq_le {H : Hilbert} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (T : H.E →L[ℂ] V)
    (hT : ∀ v, ‖T v‖ ≤ ‖v‖) (v b : H.E) :
    ‖T v‖ ^ 2 ≤ 2 * (‖v - b‖ ^ 2 + ‖T b‖ ^ 2) := by
  have hsplit : T v = T (v - b) + T b := by rw [map_sub, sub_add_cancel]
  have hn : ‖T v‖ ≤ ‖v - b‖ + ‖T b‖ := by
    conv_lhs => rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add_left (hT _) _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (by nlinarith [sq_nonneg (‖v - b‖ - ‖T b‖)])

private theorem sum_sq_transfer {H : Hilbert} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (T : H.E →L[ℂ] V)
    (hT : ∀ v, ‖T v‖ ≤ ‖v‖) (v b : ℕ → H.E) :
    (∑' i, ENNReal.ofReal (‖T (v i)‖ ^ 2)) ≤
      2 * ((∑' i, ENNReal.ofReal (‖v i - b i‖ ^ 2)) +
        ∑' i, ENNReal.ofReal (‖T (b i)‖ ^ 2)) := by
  refine (ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal
    (contractive_sq_le T hT (v i) (b i))).trans_eq ?_
  simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.tsum_mul_left,
    ENNReal.tsum_add, ENNReal.ofReal_ofNat]

private theorem weighted_radius_le (Z : Aperture w j d) (v : x.H.E)
    (u z : Fin d → x.H.E)
    (hq : ∀ k, Graph (w.Φ (Z.modes.q k)).operator v (u k))
    (hp : ∀ k, Graph (w.Φ (Z.modes.p k)).operator v (z k)) :
    ENNReal.ofReal ((⟪v, (Z.POVM.event () {z | Z.R ^ 2 < radiusSq z}).pull 1 v⟫_ℂ).re) ≤
      ((d : ℝ≥0∞) * ENNReal.ofReal (‖v‖ ^ 2) +
        ∑ k, ENNReal.ofReal (‖u k‖ ^ 2 + ‖z k‖ ^ 2)) / ENNReal.ofReal (Z.R ^ 2) := by
  let m (a : Fin d → ℕ) := ‖(Z.modes.V a).toContinuousLinearMap.adjoint v‖ ^ 2
  have hParseval : (∑' a, ENNReal.ofReal (m a)) = ENNReal.ofReal (‖v‖ ^ 2) := by
    have h := QG.Scalar.Laboratory.columnCoefficients_hasSum Z.modes.toColumns v
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable, h.tsum_eq]
  have hSplit (a : Fin d → ℕ) :
      ENNReal.ofReal (((d : ℝ) + ∑ k, (a k : ℝ)) * m a) =
        (d : ℝ≥0∞) * ENNReal.ofReal (m a) +
          ENNReal.ofReal ((∑ k, (a k : ℝ)) * m a) := by
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
  have hR : 0 < Z.R := lt_of_lt_of_le zero_lt_one Z.finite.1
  refine (coherent_radius_tail Z.modes Z.measured v hR).trans ?_
  change (∑' a, ENNReal.ofReal (((d : ℝ) + ∑ k, (a k : ℝ)) * m a / Z.R ^ 2)) ≤ _
  simp_rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hR), hSplit,
    div_eq_mul_inv, ENNReal.tsum_mul_right, ENNReal.tsum_add, ENNReal.tsum_mul_left, hParseval]
  gcongr
  exact occupation_le_quadratures Z.modes v u z hq hp

private theorem radius_transfer (Z : Aperture w j d) (ρ : State x.H)
    (b : ℕ → x.H.E) (u z : ℕ → Fin d → x.H.E)
    (hq : ∀ i k, Graph (w.Φ (Z.modes.q k)).operator (b i) (u i k))
    (hp : ∀ i k, Graph (w.Φ (Z.modes.p k)).operator (b i) (z i k)) :
    ENNReal.ofReal ((Z.POVM.event () {z | Z.R ^ 2 < radiusSq z}).probability ρ) ≤
      2 * ((∑' i, ENNReal.ofReal (‖ρ.vec i - b i‖ ^ 2)) +
        ((d : ℝ≥0∞) * (∑' i, ENNReal.ofReal (‖b i‖ ^ 2)) +
          ∑' i, ∑ k, ENNReal.ofReal (‖u i k‖ ^ 2 + ‖z i k‖ ^ 2)) /
            ENNReal.ofReal (Z.R ^ 2)) := by
  let M := Z.POVM.event () {z | Z.R ^ 2 < radiusSq z}
  obtain ⟨k⟩ := hasKraus M
  let T := stack k.V k.sum k.bound
  have hQuad (v : x.H.E) : (⟪v, M.pull 1 v⟫_ℂ).re = ‖T v‖ ^ 2 := by
    apply (Complex.hasSum_re (k.reading 1 v)).unique
    have h := idleSquare (T v)
    change HasSum (fun i => ‖k.V i v‖ ^ 2) (‖T v‖ ^ 2) at h
    simpa only [one_apply_eq_self, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] using h
  have hs := Complex.hasSum_re (readSum ρ (M.pull 1))
  simp_rw [hQuad] at hs
  change ENNReal.ofReal (ρ.read (M.pull 1)).re ≤ _
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable]
  have hT (v : x.H.E) : ‖T v‖ ≤ ‖v‖ :=
    (T.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (stackBound k.V k.sum k.bound))
  refine (sum_sq_transfer T hT ρ.vec b).trans (mul_le_mul_right (add_le_add_right ?_ _) _)
  have hRow (i : ℕ) : ENNReal.ofReal (‖T (b i)‖ ^ 2) ≤
      ((d : ℝ≥0∞) * ENNReal.ofReal (‖b i‖ ^ 2) +
        ∑ k, ENNReal.ofReal (‖u i k‖ ^ 2 + ‖z i k‖ ^ 2)) / ENNReal.ofReal (Z.R ^ 2) := by
    rw [← hQuad]
    exact weighted_radius_le Z (b i) (u i) (z i) (hq i) (hp i)
  refine (ENNReal.tsum_le_tsum hRow).trans_eq ?_
  simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_right, ENNReal.tsum_add, ENNReal.tsum_mul_left]

private theorem projection_quadratic {H : Hilbert} (F : Op H)
    (hF : F.adjoint = F) (hFF : F * F = F) (v : H.E) :
    (⟪v, F v⟫_ℂ).re = ‖F v‖ ^ 2 := by
  have h := ContinuousLinearMap.adjoint_inner_right F v (F v)
  rw [hF, ← mul_apply_eq_comp, hFF] at h
  rw [h]
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem plane_transfer (Z : Aperture w j d) (ρ : State x.H) (b : ℕ → x.H.E) :
    ENNReal.ofReal (1 - probability ρ (unitaryOp x.J * Z.P * (unitaryOp x.J).adjoint)) ≤
      2 * ((∑' i, ENNReal.ofReal (‖ρ.vec i - b i‖ ^ 2)) +
        ∑' i, ENNReal.ofReal (‖((1 : Op x.H) - Z.P) (x.J.symm (b i))‖ ^ 2)) := by
  let F : Op x.H := 1 - Z.P
  let U := unitaryOp x.J
  let Q := U * Z.P * U.adjoint
  let B : Op x.H := 1 - Q
  have hP : Z.P.adjoint = Z.P := Z.finitePlane.1.adjoint_eq
  have hPP : Z.P * Z.P = Z.P := Z.finitePlane.2.1
  have hF : F.adjoint = F := by simp [F, hP, ContinuousLinearMap.adjoint_one]
  have hFF : F * F = F := by
    simp only [F, sub_mul, mul_sub, one_mul, mul_one, hPP]
    abel
  have hBound (v : x.H.E) : ‖F v‖ ≤ ‖v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    calc
      ‖F v‖ ^ 2 ≤ ‖Z.P v‖ ^ 2 + ‖F v‖ ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
      _ = ‖v‖ ^ 2 := by
        rw [← projection_quadratic _ hP hPP, ← projection_quadratic _ hF hFF,
          ← Complex.add_re, ← inner_add_right, ← add_apply, show Z.P + F = 1 by simp [F]]
        simp only [one_apply_eq_self, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
          ← Complex.ofReal_pow, Complex.ofReal_re]
  let T := F.comp (unitaryOp x.J.symm)
  have hT (v : x.H.E) : ‖T v‖ ≤ ‖v‖ := by
    change ‖F (x.J.symm v)‖ ≤ ‖v‖
    exact (hBound (x.J.symm v)).trans_eq (x.J.symm.norm_map v)
  have hAdj : U.adjoint = unitaryOp x.J.symm := by
    symm
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro v u
    change ⟪x.J.symm v, u⟫_ℂ = ⟪v, x.J u⟫_ℂ
    rw [← x.J.inner_map_map (x.J.symm v) u, x.J.apply_symm_apply]
  have hBv (v : x.H.E) : B v = x.J (T v) := by
    change v - U (Z.P (U.adjoint v)) = U ((x.J.symm v) - Z.P (x.J.symm v))
    rw [hAdj, map_sub]
    change v - U (Z.P (x.J.symm v)) =
      x.J (x.J.symm v) - U (Z.P (x.J.symm v))
    rw [x.J.apply_symm_apply]
  have hQuad (v : x.H.E) : (⟪v, B v⟫_ℂ).re = ‖T v‖ ^ 2 := by
    rw [hBv]
    calc
      _ = (⟪x.J (x.J.symm v), x.J (T v)⟫_ℂ).re := by rw [x.J.apply_symm_apply]
      _ = (⟪x.J.symm v, F (x.J.symm v)⟫_ℂ).re := by rw [x.J.inner_map_map]; rfl
      _ = _ := projection_quadratic F hF hFF (x.J.symm v)
  have hRead : (ρ.read B).re = 1 - (ρ.read Q).re := by
    have he : ρ.read Q + ρ.read B = 1 := by
      rw [← readAdd, show Q + B = 1 by simp [B], readOne]
    have hr := congrArg Complex.re he
    simp only [Complex.add_re, Complex.one_re] at hr
    linarith
  have hs := Complex.hasSum_re (readSum ρ B)
  simp_rw [hQuad] at hs
  change ENNReal.ofReal (1 - (ρ.read Q).re) ≤ _
  rw [← hRead, ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable]
  exact sum_sq_transfer T hT ρ.vec b

/-- Joint squared column error and ordinary plane miss, together with mass
and actual quadrature bounds on the approximating columns, pay for the
original aperture's confidence budget. -/
theorem confidence_of_columns (Z : Aperture w j d) (ρ : State x.H)
    (b : ℕ → x.H.E) (u z : ℕ → Fin d → x.H.E)
    (hq : ∀ i k, Graph (w.Φ (Z.modes.q k)).operator (b i) (u i k))
    (hp : ∀ i k, Graph (w.Φ (Z.modes.p k)).operator (b i) (z i k))
    {E miss mass quadrature ε : ℝ} (hE : 0 ≤ E) (hMiss : 0 ≤ miss)
    (hMass : 0 ≤ mass) (hQuadrature : 0 ≤ quadrature)
    (hError : (∑' i, ENNReal.ofReal (‖ρ.vec i - b i‖ ^ 2)) ≤ ENNReal.ofReal E)
    (hPlane : (∑' i, ENNReal.ofReal (‖((1 : Op x.H) - Z.P) (x.J.symm (b i))‖ ^ 2)) ≤
      ENNReal.ofReal miss)
    (hColumnMass : (∑' i, ENNReal.ofReal (‖b i‖ ^ 2)) ≤ ENNReal.ofReal mass)
    (hGraphs : (∑' i, ∑ k, ENNReal.ofReal (‖u i k‖ ^ 2 + ‖z i k‖ ^ 2)) ≤
      ENNReal.ofReal quadrature)
    (hBudget : 4 * E + 2 * miss + 2 * ((d : ℝ) * mass + quadrature) / Z.R ^ 2 ≤ ε ^ 2) :
    confidence Z ρ ε := by
  obtain ⟨κ, hκ, hLaw⟩ := recordLaw Z.POVM ρ
  let D : Set (Readings d) := {z | Z.R ^ 2 < radiusSq z}
  have hD : MeasurableSet D := measurableSet_radiusTail Z.R
  have hR : 0 < Z.R := lt_of_lt_of_le zero_lt_one Z.finite.1
  have hPlaneReal :
      1 - probability ρ (unitaryOp x.J * Z.P * (unitaryOp x.J).adjoint) ≤ 2 * (E + miss) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add hE hMiss]
    exact (plane_transfer Z ρ b).trans (by gcongr)
  have hTailReal : (κ ()).real D ≤ 2 * (E + ((d : ℝ) * mass + quadrature) / Z.R ^ 2) := by
    rw [hLaw () D hD]
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add hE (by positivity), ENNReal.ofReal_div_of_pos (sq_pos_of_pos hR),
      ENNReal.ofReal_add (by positivity) hQuadrature, ENNReal.ofReal_mul (Nat.cast_nonneg d),
      ENNReal.ofReal_natCast]
    refine (radius_transfer Z ρ b u z hq hp).trans ?_
    gcongr
  refine ⟨κ (), ⟨hκ.isProbabilityMeasure (), hLaw ()⟩, ?_⟩
  exact (add_le_add hPlaneReal hTailReal).trans (by
    convert hBudget using 1
    ring)

end QG.Scalar.Measurements.Laboratory.ApertureTransfer
