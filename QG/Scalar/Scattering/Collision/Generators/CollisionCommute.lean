import QG.Scalar.Scattering.Collision.Generators.CollisionRemainder

/-! A bounded graph intertwiner commutes with every collision phase. -/

noncomputable section
open Filter
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Recognition

theorem collisionUnitary_graph {c : Constants} {x : Realized c} {a b : x.H.E}
    (hab : Graph x.K.operator a b) (t : ℝ) :
    Graph x.K.operator (collisionUnitary x t a) (collisionUnitary x t b) := by
  have h : Graph (x.K.mult freq) a b := hab
  change Graph (x.K.mult freq) (x.K.bounded (wave t) a) (x.K.bounded (wave t) b)
  rw [graphCuts x.K freqMeas] at h ⊢
  apply ((x.K.bounded (wave t)).continuous.tendsto b |>.comp h).congr
  intro n
  simp only [Function.comp_apply]
  rw [boundedMul x.K (waveBB t) (cutBB freqMeas n),
    boundedMul x.K (cutBB freqMeas n) (waveBB t), mul_comm]

theorem collision_commute_of_graph {c : Constants} {x : Realized c} (T : Op x.H)
    (h : ∀ v w, Graph x.K.operator v w → Graph x.K.operator (T v) (T w))
    (t : ℝ) (v : x.H.E) :
    T (collision x t v) = collision x t (T v) := by
  let U := collisionUnitary x
  have hzero (a : x.H.E) : U 0 a = a := by
    change x.K.bounded (wave 0) a = a
    rw [waveZero, boundedOne]
  have hdense : Dense (x.K.operator.domain : Set x.H.E) :=
    (x.K.real id measurable_id).dense_domain
  have he : (fun a => T (U t a)) = (fun a => U t (T a)) := by
    refine Continuous.ext_on hdense (T.continuous.comp (U t).continuous)
      ((U t).continuous.comp T.continuous) ?_
    intro a ha
    let b := x.K.operator ⟨a, ha⟩
    have hab : Graph x.K.operator a b := ⟨ha, rfl⟩
    have hTab := h a b hab
    let F (s : ℝ) := T (U s a) - U s (T a)
    let G (s : ℝ) := T (U s b) - U s (T b)
    have hF (s : ℝ) : HasDerivAt F (Complex.I • G s) s := by
      have hleft := ((T.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt s
        (collisionUnitary_deriv hab s)
      change HasDerivAt (fun r : ℝ => T (U r a)) (T (Complex.I • U s b)) s at hleft
      simpa only [F, G, Pi.sub_def, map_smul, smul_sub] using hleft.sub (collisionUnitary_deriv hTab s)
    have hsym (s : ℝ) : ⟪G s, F s⟫_ℂ = ⟪F s, G s⟫_ℂ := by
      obtain ⟨h₁, he₁⟩ := h _ _ (collisionUnitary_graph hab s)
      obtain ⟨h₂, he₂⟩ := collisionUnitary_graph hTab s
      let p : x.K.operator.domain := ⟨T (U s a), h₁⟩
      let q : x.K.operator.domain := ⟨U s (T a), h₂⟩
      have hpq : x.K.operator (p - q) = G s :=
        (x.K.operator.map_sub p q).trans (congrArg₂ (· - ·) he₁ he₂)
      have hdiff := realSymmetric x.K measurable_id (p - q) (p - q)
      change ⟪x.K.operator (p - q), F s⟫_ℂ = ⟪F s, x.K.operator (p - q)⟫_ℂ at hdiff
      rwa [hpq] at hdiff
    have hconstant (s : ℝ) : HasDerivAt (fun r => ⟪F r, F r⟫_ℂ) 0 s := by
      convert (hF s).inner ℂ (hF s) using 1
      simp only [inner_smul_right, inner_smul_left, Complex.conj_I, hsym, neg_mul, add_neg_cancel]
    have heq := is_const_of_deriv_eq_zero (fun s => (hconstant s).differentiableAt)
      (fun s => (hconstant s).deriv) t 0
    have hF0 : F 0 = 0 := by simp only [F, hzero, sub_self]
    rw [hF0, inner_zero_left] at heq
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp heq)
  exact congrFun he v

end QG.Scalar.Scattering
