import QG.Boson.PhaseGroup
import QG.Boson.PhaseMoment

/-! Identification from coherent matrix elements. This also handles a
conjugate-linear isometry without choosing an invariant ordered frame. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ComplexConjugate
namespace QG.Boson.WickForm
open ScalarModel Recognition

variable {H : Hilbert} (S : Sectors H) (b c : WhiteBasis) (P Q : WickForm)

theorem action_covariant (O : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace)
    (U : H.E → H.E) (T : ℝ → Unitary H H) (r : ℂ →L[ℝ] ℂ)
    (hs : Function.Surjective U) (hi : Isometry U) (ho : U S.vac = S.vac)
    (hm : ∀ u v, U (S.M u v) = S.M (O u) (U v))
    (hr : ∀ v w, ⟪U v,U w⟫_ℂ = r ⟪v,w⟫_ℂ)
    (ht : ∀ t v, T t (U v) = U (P.action S b t v))
    (hf : ∀ u, r (Complex.I * P.fourier u) = Complex.I * Q.fourier (O u))
    (t : ℝ) (v : H.E) :
    U (P.action S b t v) = Q.action S c t (U v) := by
  have hg (a b' : ℝ) (v : H.E) : T a (T b' v) = T (a+b') v := by
    obtain ⟨v,rfl⟩ := hs v
    rw [ht, ht, group, ht]
  have hcomm (a d : ℝ) (v : H.E) : T a (Q.action S c d v) = Q.action S c d (T a v) := by
    apply Q.commutes S c d (unitaryOp (T a)) _ v
    intro u w
    obtain ⟨z,rfl⟩ := O.surjective u
    obtain ⟨w,rfl⟩ := hs w
    change T a (S.M (O z) (U w)) = S.M (O z) (T a (U w))
    rw [← hm, ht, action_M, hm, ht]
  have he (u : realFrameSpace) : U (S.M u S.vac) = S.M (O u) S.vac := by rw [hm, ho]
  have hb (u : realFrameSpace) :
      ∃ C, ∀ a, ‖T a (S.M u S.vac) - S.M u S.vac‖ ≤ C * |a| := by
    obtain ⟨u,rfl⟩ := O.surjective u
    refine ⟨Real.sqrt (P.moment b), fun a => ?_⟩
    rw [← dist_eq_norm, ← he, ht, hi.dist_eq, dist_eq_norm]
    exact P.orbit_bound S b u a
  have hd (u w : realFrameSpace) :
      HasDerivAt (fun a => ⟪S.M w S.vac, T a (S.M u S.vac) -
        Q.action S c a (S.M u S.vac)⟫_ℂ) 0 0 := by
    obtain ⟨u,rfl⟩ := O.surjective u
    obtain ⟨w,rfl⟩ := O.surjective w
    have h := r.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (P.derivative S b u w)
    have hp : HasDerivAt (fun a => ⟪S.M (O w) S.vac,T a (S.M (O u) S.vac)⟫_ℂ)
        (Complex.I * Q.fourier (O u - O w)) 0 := by
      simp_rw [← he, ht, hr, ← map_sub, ← hf]
      exact h
    simp_rw [inner_sub_right]
    have hsub := hp.sub (Q.derivative S c (O u) (O w))
    rw [sub_self] at hsub
    exact hsub
  have hT := phase_unique S.M_total T (Q.action S c) hg (Q.group S c) hcomm hb
    (fun i => ⟨_, Q.orbit_bound S c i⟩) hd
  rw [← ht, hT]

theorem action_unitary (O : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace) (U : Unitary H H)
    (ho : U S.vac = S.vac) (hm : ∀ u v, U (S.M u v) = S.M (O u) (U v))
    (hf : ∀ u, P.fourier u = Q.fourier (O u)) (t : ℝ) (v : H.E) :
    U (P.action S b t v) = Q.action S c t (U v) := by
  refine P.action_covariant S b c Q O U (fun a => U.symm.trans ((P.action S b a).trans U))
    (ContinuousLinearMap.id ℝ ℂ) U.surjective U.isometry ho hm U.inner_map_map ?_ ?_ t v
  · intro a w
    simp
  intro u
  rw [hf]
  rfl

theorem action_independent (t : ℝ) (v : H.E) :
    P.action S b t v = P.action S c t v :=
  P.action_unitary S b c P (LinearIsometryEquiv.refl ℝ _) (LinearIsometryEquiv.refl ℂ _)
    rfl (fun _ _ => rfl) (fun _ => rfl) t v

end QG.Boson.WickForm
