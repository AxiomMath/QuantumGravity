import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingConjugatePolar

/-! Simultaneous polar normalization of an isometric half and its real
mate, with a Gram estimate on the entire two-copy coefficient space. -/

noncomputable section

open QG.ScalarModel
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Binding.PressureFillingPairedPolar

/-- The Hilbert sum of the two copies of the retained coefficient space. -/
abbrev pairHilbert (H : Hilbert) : Hilbert where
  E := PiLp 2 (fun _ : Bool => H.E)

variable {H K : Hilbert}

private theorem pair_norm_sq (u : (pairHilbert H).E) :
    ‖u‖ ^ 2 = ‖u false‖ ^ 2 + ‖u true‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_bool, add_comm]

private def coordinateMate (ι : Type) [Fintype ι] :
    EuclideanSpace ℂ ι ≃ₛₗᵢ[starRingEnd ℂ] EuclideanSpace ℂ ι where
  toFun u := WithLp.toLp 2 (fun i => conj (u i))
  invFun u := WithLp.toLp 2 (fun i => conj (u i))
  left_inv u := by
    apply PiLp.ext
    intro i
    exact Complex.conj_conj (u i)
  right_inv u := by
    apply PiLp.ext
    intro i
    exact Complex.conj_conj (u i)
  map_add' u v := by
    apply PiLp.ext
    intro i
    exact map_add (starRingEnd ℂ) (u i) (v i)
  map_smul' a u := by
    apply PiLp.ext
    intro i
    exact map_mul (starRingEnd ℂ) a (u i)
  norm_map' u := by
    change ‖WithLp.toLp 2 (fun i => conj (u i))‖ = ‖u‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (Complex.norm_conj (u i))

/-- Coefficient conjugation in an orthonormal basis of the finite retained space. -/
def finiteMate (H : Hilbert) [FiniteDimensional ℂ H.E] : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E :=
  let B := (stdOrthonormalBasis ℂ H.E).repr
  (B.trans (coordinateMate (Fin (Module.finrank ℂ H.E)))).trans B.symm

theorem finiteMate_involutive (H : Hilbert) [FiniteDimensional ℂ H.E] :
    Function.Involutive (finiteMate H) := by
  intro u
  let B := (stdOrthonormalBasis ℂ H.E).repr
  let J := coordinateMate (Fin (Module.finrank ℂ H.E))
  change B.symm (J (B (B.symm (J (B u))))) = u
  have hJ : J (J (B u)) = B u := J.left_inv (B u)
  rw [B.apply_symm_apply, hJ, B.symm_apply_apply]

/-- The involution on the two-copy coefficients exchanges the copies and
applies the coefficient conjugation. -/
def pairMate (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E) (hJ : Function.Involutive J) :
    (pairHilbert H).E ≃ₛₗᵢ[starRingEnd ℂ] (pairHilbert H).E where
  toFun u := WithLp.toLp 2 (fun b => J (u (!b)))
  invFun u := WithLp.toLp 2 (fun b => J (u (!b)))
  left_inv u := by
    apply PiLp.ext
    intro b
    change J (J (u (!(!b)))) = u b
    rw [Bool.not_not]
    exact hJ (u b)
  right_inv u := by
    apply PiLp.ext
    intro b
    change J (J (u (!(!b)))) = u b
    rw [Bool.not_not]
    exact hJ (u b)
  map_add' u v := by
    apply PiLp.ext
    intro b
    exact J.map_add (u (!b)) (v (!b))
  map_smul' a u := by
    apply PiLp.ext
    intro b
    exact J.map_smulₛₗ a (u (!b))
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [pair_norm_sq, pair_norm_sq]
    change ‖J (u true)‖ ^ 2 + ‖J (u false)‖ ^ 2 = _
    rw [J.norm_map, J.norm_map, add_comm]

theorem pairMate_involutive (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E) (hJ : Function.Involutive J) :
    Function.Involutive (pairMate J hJ) := (pairMate J hJ).left_inv

/-- The second bank uses both anti-linear involutions and is therefore a
complex-linear isometry on the same coefficient space. -/
def reflected (L : Iso H K) (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E)
    (C : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E) : Iso H K where
  toFun u := C (L (J u))
  map_add' u v := by rw [map_add, map_add, map_add]
  map_smul' a u := by
    simp only [map_smulₛₗ, starRingEnd_apply, star_star, RingHom.id_apply]
  norm_map' u := by
    change ‖C (L (J u))‖ = ‖u‖
    rw [C.norm_map, L.norm_map, J.norm_map]

private theorem reflected_apply (L : Iso H K) (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E)
    (C : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E) (u : H.E) : reflected L J C u = C (L (J u)) := rfl

/-- Synthesize both banks by adding the original coefficient columns. -/
def pairSynthesis (L : Iso H K) (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E)
    (C : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E) : (pairHilbert H).E →L[ℂ] K.E :=
  (L.toContinuousLinearMap.comp (PiLp.proj 2 _ false)) +
    ((reflected L J C).toContinuousLinearMap.comp (PiLp.proj 2 _ true))

private theorem pairSynthesis_apply (L : Iso H K) (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E)
    (C : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E) (u : (pairHilbert H).E) :
    pairSynthesis L J C u = L (u false) + reflected L J C (u true) := rfl

private theorem pairSynthesis_mate (L : Iso H K) (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E)
    (C : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E) (hJ : Function.Involutive J) (hC : Function.Involutive C)
    (u : (pairHilbert H).E) : pairSynthesis L J C (pairMate J hJ u) = C (pairSynthesis L J C u) := by
  change L (J (u true)) + C (L (J (J (u false)))) =
    C (L (u false) + C (L (J (u true))))
  rw [map_add, hJ (u false), hC (L (J (u true))), add_comm]

private theorem mixed_norm_bound (u v : (pairHilbert H).E) :
    ‖u false‖ * ‖v true‖ + ‖u true‖ * ‖v false‖ ≤ ‖u‖ * ‖v‖ := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, pair_norm_sq u, pair_norm_sq v]
  nlinarith only [sq_nonneg (‖u false‖ * ‖v false‖ - ‖u true‖ * ‖v true‖)]

/-- A cross-pairing bound gives the identical operator-norm bound on the
Gram minus the identity. No factor depending on the dimension is lost. -/
theorem pairSynthesis_gram (L : Iso H K) (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E)
    (C : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E) {e : ℝ} (he : 0 ≤ e)
    (hCross : ∀ u v, ‖⟪L u, C (L v)⟫_ℂ‖ ≤ e * ‖u‖ * ‖v‖) :
    let V := pairSynthesis L J C
    ‖V.adjoint.comp V - 1‖ ≤ e := by
  intro V
  let Q := V.adjoint.comp V - 1
  have hPair (u v : (pairHilbert H).E) : ‖⟪Q u,v⟫_ℂ‖ ≤ e * ‖u‖ * ‖v‖ := by
    have hQV : ⟪Q u,v⟫_ℂ =
        ⟪L (u false), reflected L J C (v true)⟫_ℂ +
        ⟪reflected L J C (u true), L (v false)⟫_ℂ := by
      change ⟪V.adjoint (V u) - u,v⟫_ℂ = _
      rw [inner_sub_left, V.adjoint_inner_left]
      change ⟪pairSynthesis L J C u,pairSynthesis L J C v⟫_ℂ - ⟪u,v⟫_ℂ = _
      rw [pairSynthesis_apply, pairSynthesis_apply, PiLp.inner_apply, Fintype.sum_bool]
      simp only [inner_add_left, inner_add_right, L.inner_map_map, (reflected L J C).inner_map_map]
      ring
    have hCross' (u' v' : H.E) : ‖⟪L u', reflected L J C v'⟫_ℂ‖ ≤ e * ‖u'‖ * ‖v'‖ := by
      simpa only [reflected, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, J.norm_map]
        using hCross u' (J v')
    rw [hQV]
    have hRev : ‖⟪reflected L J C (u true), L (v false)⟫_ℂ‖ ≤
        e * ‖v false‖ * ‖u true‖ := by
      rw [norm_inner_symm]
      exact hCross' _ _
    refine (norm_add_le _ _).trans ((add_le_add (hCross' _ _) hRev).trans ?_)
    calc
      _ = e * (‖u false‖ * ‖v true‖ + ‖u true‖ * ‖v false‖) := by ring
      _ ≤ e * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left (mixed_norm_bound u v) he
      _ = _ := by ring
  apply Q.opNorm_le_bound he
  intro u
  by_cases h : ‖Q u‖ = 0
  · rw [h]
    positivity
  have hle := hPair u (Q u)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.ofReal_eq_complex_ofReal,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), pow_two] at hle
  exact le_of_mul_le_mul_right hle ((norm_nonneg _).lt_of_ne' h)

/-- The same correction can be bounded by the full Gram defect itself.
This lets one choice of isometry satisfy all available rates. -/
theorem pair_polar_gram (L : Iso H K) (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E)
    (C : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E) (hJ : Function.Involutive J) (hC : Function.Involutive C)
    (hSmall : let V := pairSynthesis L J C; ‖V.adjoint.comp V - 1‖ < 1) :
    let V := pairSynthesis L J C
    ∃ (R : Op (pairHilbert H)) (W : Iso (pairHilbert H) K),
      W.toContinuousLinearMap = V.comp R ∧ ‖W.toContinuousLinearMap - V‖ ≤ ‖V.adjoint.comp V - 1‖ ∧
      ∀ u, W (pairMate J hJ u) = C (W u) := by
  obtain ⟨R, W, _, _, _, hWV, hErr, _, hMate⟩ :=
    PressureFillingConjugatePolar.conjugate_polar_correction (pairSynthesis L J C)
      (pairMate J hJ) C (pairMate_involutive J hJ) hC (pairSynthesis_mate L J C hJ hC)
      hSmall le_rfl
  exact ⟨R, W, hWV, hErr, hMate⟩

/-- The corrected two-bank isometry intertwines the conjugations and has
operator error bounded by the original cross-pairing error. -/
theorem pair_polar (L : Iso H K) (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E)
    (C : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E) (hJ : Function.Involutive J) (hC : Function.Involutive C)
    {e : ℝ} (he : 0 ≤ e) (he₁ : e < 1)
    (hCross : ∀ u v, ‖⟪L u, C (L v)⟫_ℂ‖ ≤ e * ‖u‖ * ‖v‖) :
    let V := pairSynthesis L J C
    ∃ (R : Op (pairHilbert H)) (W : Iso (pairHilbert H) K),
      W.toContinuousLinearMap = V.comp R ∧ ‖W.toContinuousLinearMap - V‖ ≤ e ∧
      ∀ u, W (pairMate J hJ u) = C (W u) := by
  have hG := pairSynthesis_gram L J C he hCross
  obtain ⟨R, W, hWV, hErr, hMate⟩ := pair_polar_gram L J C hJ hC (hG.trans_lt he₁)
  exact ⟨R, W, hWV, hErr.trans hG, hMate⟩

/-- The isometric injection into one side of the two-copy carrier. -/
def side (H : Hilbert) (b : Bool) : Iso H (pairHilbert H) where
  toFun u := PiLp.single 2 b u
  map_add' _ _ := PiLp.single_add 2 b
  map_smul' a u := by
    apply PiLp.ext
    intro i
    by_cases h : i = b <;> simp [h]
  norm_map' u := by
    change ‖PiLp.single (β := fun _ : Bool => H.E) 2 b u‖ = ‖u‖
    simp

@[simp] theorem side_apply (b i : Bool) (u : H.E) :
    side H b u i = if i = b then u else 0 := by
  classical
  change PiLp.single (β := fun _ : Bool => H.E) 2 b u i = _
  simp [PiLp.single_apply]

theorem pairMate_side (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E) (hJ : Function.Involutive J)
    (b : Bool) (u : H.E) : pairMate J hJ (side H b u) = side H (!b) (J u) := by
  apply PiLp.ext
  intro i
  change J (side H b u (!i)) = _
  cases b <;> cases i <;> simp

/-- The polar correction increases either transported off-diagonal bound
by at most twice its own error, uniformly over unitary motions. -/
theorem polar_cross_motion (L : Iso H K) (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E)
    (C : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E) (W : Iso (pairHilbert H) K) (U : Unitary K K)
    {e c : ℝ} (hErr : ‖W.toContinuousLinearMap - pairSynthesis L J C‖ ≤ e)
    (hCross : ∀ u v, ‖⟪L u, U (C (L v))⟫_ℂ‖ ≤ c * ‖u‖ * ‖v‖) (u v : H.E) :
    ‖⟪W (side H false u), U (W (side H true v))⟫_ℂ‖ ≤ (c + 2 * e) * ‖u‖ * ‖v‖ := by
  let V := pairSynthesis L J C
  let p := side H false u
  let q := side H true v
  have hp : V p = L u := by
    change pairSynthesis L J C (side H false u) = _
    rw [pairSynthesis_apply]; simp
  have hq : V q = C (L (J v)) := by
    change pairSynthesis L J C (side H true v) = _
    rw [pairSynthesis_apply, reflected_apply]; simp
  have hWp : ‖W p - V p‖ ≤ e * ‖u‖ := by
    simpa only [p, sub_apply, LinearIsometry.coe_toContinuousLinearMap, (side H false).norm_map] using (W.toContinuousLinearMap - V).le_of_opNorm_le hErr p
  have hWq : ‖W q - V q‖ ≤ e * ‖v‖ := by
    simpa only [q, sub_apply, LinearIsometry.coe_toContinuousLinearMap, (side H true).norm_map] using (W.toContinuousLinearMap - V).le_of_opNorm_le hErr q
  have hSum : ⟪W p, U (W q)⟫_ℂ =
      ⟪W p - V p, U (W q)⟫_ℂ + ⟪V p, U (W q - V q)⟫_ℂ + ⟪V p, U (V q)⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  change ‖⟪W p, U (W q)⟫_ℂ‖ ≤ _
  rw [hSum]
  have h₁ : ‖⟪W p - V p, U (W q)⟫_ℂ‖ ≤ e * ‖u‖ * ‖v‖ := by
    apply (norm_inner_le_norm _ _).trans
    rw [U.norm_map, W.norm_map, (side H true).norm_map]
    exact mul_le_mul_of_nonneg_right hWp (norm_nonneg _)
  have h₂ : ‖⟪V p, U (W q - V q)⟫_ℂ‖ ≤ e * ‖u‖ * ‖v‖ := by
    apply (norm_inner_le_norm _ _).trans
    rw [U.norm_map, hp, L.norm_map]
    exact (mul_le_mul_of_nonneg_left hWq (norm_nonneg _)).trans_eq (by ring)
  have h₃ : ‖⟪V p, U (V q)⟫_ℂ‖ ≤ c * ‖u‖ * ‖v‖ := by
    rw [hp, hq]
    simpa only [J.norm_map] using hCross u (J v)
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)).trans_eq (by ring)

end QG.Scalar.Binding.PressureFillingPairedPolar
