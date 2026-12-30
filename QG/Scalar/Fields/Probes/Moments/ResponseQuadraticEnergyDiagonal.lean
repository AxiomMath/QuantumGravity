import QG.Scalar.Fields.Probes.Moments.ResponseQuadraticEnergyInterpolation

/-! A scalar diagonal identity suffices for the first maximal energy graph. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel QG.Recognition QG.Spectral

private theorem linear_map_eq_zero_of_diagonal {H : Hilbert}
    (D : Submodule ℂ H.E) (hD : Dense (D : Set H.E)) (T : D →ₗ[ℂ] H.E)
    (hDiag : ∀ v : D, ⟪(v : H.E), T v⟫_ℂ = 0) : T = 0 := by
  ext v
  have hPair (u : D) : ⟪(u : H.E), T v⟫_ℂ = 0 := by
    let a := ⟪(u : H.E), T v⟫_ℂ
    let b := ⟪(v : H.E), T u⟫_ℂ
    have h₁ := hDiag (u + v)
    simp only [Submodule.coe_add, map_add, inner_add_left, inner_add_right,
      hDiag, add_zero, zero_add] at h₁
    have h₂ := hDiag (u + Complex.I • v)
    simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_I, hDiag,
      mul_zero, add_zero, zero_add] at h₂
    have h₁' : a + b = 0 := by simpa only [a, b, add_comm] using h₁
    have h₂' : Complex.I * a + (-Complex.I) * b = 0 := by
      simpa only [a, b, add_comm] using h₂
    change a = 0
    calc
      a = (a+b - Complex.I * (Complex.I * a + (-Complex.I) * b))/2 := by
        rw [mul_add, ← mul_assoc, Complex.I_mul_I, ← mul_assoc, mul_neg, Complex.I_mul_I]
        ring
      _ = 0 := by rw [h₁', h₂']; simp
  have hp : ∀ u ∈ (D : Set H.E), ⟪u, T v⟫_ℂ = 0 := fun u hu => hPair ⟨u, hu⟩
  have hc : IsClosed {u : H.E | ⟪u, T v⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hAll : ∀ u : H.E, ⟪u, T v⟫_ℂ = 0 :=
    fun u => closure_minimal hp hc (hD u)
  exact inner_self_eq_zero.mp (hAll (T v))

private def conjugatedFirst {H : Hilbert} (J : PartialOp H) (U : Unitary H H)
    (hU : ∀ v : J.domain, U (v : H.E) ∈ J.domain) : J.domain →ₗ[ℂ] H.E :=
  U.symm.toLinearMap.comp (J.toFun.comp ((U.toLinearMap.comp J.domain.subtype).codRestrict _ hU))

private theorem conjugatedFirst_graph {H : Hilbert} {J : PartialOp H} {U : Unitary H H}
    (hU : ∀ v : J.domain, U (v : H.E) ∈ J.domain) (v : J.domain) :
    Graph J (U (v : H.E)) (U (conjugatedFirst J U hU v)) := by
  refine ⟨hU v, ?_⟩
  change _ = U (U.symm (J ⟨U (v : H.E), hU v⟩))
  rw [LinearIsometryEquiv.apply_symm_apply]

/-- The real symmetric quadratic form can be evaluated by any exact row
    representation. A degree-two identity for that diagonal recovers the
    vector identity on the entire maximal shifted-energy graph. -/
theorem firstEnergyInterpolation_of_diagonal {H : Hilbert} (E : Spectrum H)
    (U : ℝ → Unitary H H) (h₀ : ∀ v : H.E, U 0 v = v)
    (hU : ∀ t : ℝ, ∀ v : (E.power 1).domain, U t (v : H.E) ∈ (E.power 1).domain)
    (hPoly : ∀ v : (E.power 1).domain, ∃ A B : ℂ, ∀ t : ℝ,
      ⟪U t (v : H.E), E.power 1 ⟨U t (v : H.E), hU t v⟩⟫_ℂ =
        ⟪(v : H.E), E.power 1 v⟫_ℂ + (t : ℂ) * A + ((t^2 : ℝ) : ℂ) * B)
    {s : ℝ} (hs : s ≠ 0) : FirstEnergyInterpolation E U s := by
  intro t v j a b hj ha hb
  let J := E.power 1
  let C (t : ℝ) := conjugatedFirst J (U t) (hU t)
  let r := t/s
  let d : ℂ := ((1-r^2 : ℝ) : ℂ)
  let e : ℂ := (((r^2+r)/2 : ℝ) : ℂ)
  let f : ℂ := (((r^2-r)/2 : ℝ) : ℂ)
  let T := C t - (d • C 0 + e • C s + f • C (-s))
  have hC (p : ℝ) (w : J.domain) :
      ⟪(w : H.E), C p w⟫_ℂ = ⟪U p (w : H.E), J ⟨U p (w : H.E), hU p w⟩⟫_ℂ := by
    rw [← (U p).inner_map_map]
    congr 1
    change (U p) ((U p).symm _) = _
    exact (U p).apply_symm_apply _
  have hT : T = 0 := by
    refine linear_map_eq_zero_of_diagonal J.domain (powerSelfAdjoint E 1).dense_domain T ?_
    intro w
    obtain ⟨A, B, h⟩ := hPoly w
    change ⟪(w : H.E), C t w - (d • C 0 w + e • C s w + f • C (-s) w)⟫_ℂ = 0
    simp only [inner_sub_right, inner_add_right, inner_smul_right, hC]
    change ∀ p : ℝ, ⟪U p (w : H.E), J ⟨U p (w : H.E), hU p w⟩⟫_ℂ =
      ⟪(w : H.E), J w⟫_ℂ + (p : ℂ) * A + ((p^2 : ℝ) : ℂ) * B at h
    rw [h t, h 0, h s, h (-s)]
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    dsimp only [d,e,f,r]
    push_cast
    field_simp
    ring
  let w : J.domain := ⟨v, hj.choose⟩
  have hJ : C 0 w = j := by
    have hg := conjugatedFirst_graph (hU 0) w
    rw [h₀, h₀] at hg
    exact graphUnique hg hj
  have hA : C s w = a :=
    (U s).injective (graphUnique (conjugatedFirst_graph (hU s) w) ha)
  have hB : C (-s) w = b :=
    (U (-s)).injective (graphUnique (conjugatedFirst_graph (hU (-s)) w) hb)
  have he := LinearMap.congr_fun hT w
  change C t w - (d • C 0 w + e • C s w + f • C (-s) w) = 0 at he
  rw [hJ, hA, hB] at he
  have hg := conjugatedFirst_graph (hU t) w
  change Graph J (U t v) (U t (C t w)) at hg
  rw [sub_eq_zero.mp he] at hg
  exact hg

end QG.Scalar.Fields
