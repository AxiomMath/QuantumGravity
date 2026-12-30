import QG.ScalarModel.Realization
import QG.Boson.Characteristics
import QG.Spectral.Core
import Mathlib.Analysis.Calculus.MeanValue

/-! A bounded intertwiner of the Stone graphs intertwines the unitary groups. -/

noncomputable section
open Filter
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Recognition QG.Spectral

variable {H : Hilbert} {S T : Spectrum H} {U V : ℝ → Unitary H H}

private theorem stone_zero (h : Stone S U) (v : H.E) : U 0 v = v := by
  rw [show U 0 v = S.bounded (wave 0) v from h.1 _ _, waveZero, boundedOne]

private theorem stone_add (h : Stone S U) (s t : ℝ) (v : H.E) :
    U s (U t v) = U (s+t) v := by
  have hU (r : ℝ) (w : H.E) : U r w = S.bounded (wave r) w := h.1 r w
  rw [hU, hU, hU, boundedMul S (waveBB _) (waveBB _), waveAdd]

private theorem stone_graph_orbit (h : Stone S U) {v w : H.E}
    (hw : Graph S.operator v w) (t : ℝ) : Graph S.operator (U t v) (U t w) := by
  have hU (r : ℝ) (z : H.E) : U r z = S.bounded (wave r) z := h.1 r z
  rw [hU, hU]
  exact boundedPreserves freqMeas (waveBB t) hw

private theorem stone_orbit_deriv (h : Stone S U) {v w : H.E}
    (hw : Graph S.operator v w) (t : ℝ) :
    HasDerivAt (fun s : ℝ => U s v) (Complex.I • U t w) t := by
  have hd := (h.2 _ _).mpr hw
  have hs := hd.scomp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  have hm := (((unitaryOp (U t)).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t hs
  simp only [one_smul] at hm
  change HasDerivAt (fun s : ℝ => U t (U (s - t) v)) (U t (Complex.I • w)) t at hm
  simpa only [stone_add h, map_smul,
    show ∀ s : ℝ, t + (s - t) = s from fun s => by ring] using hm

/-- A bounded map that intertwines the spectral generator graphs also intertwines
their groups, at every signed group time. -/
theorem stone_group_intertwines (hU : Stone S U) (hV : Stone T V) (P : Op H)
    (q : ℝ) (hP : ∀ v w, Graph S.operator v w → Graph T.operator (P v) (q • P w))
    (t : ℝ) (v : H.E) : P (U (q*t) v) = V t (P v) := by
  have hdense : Dense (S.operator.domain : Set H.E) := (S.real id measurable_id).dense_domain
  have he : (fun z => P (U (q*t) z)) = (fun z => V t (P z)) := by
    refine Continuous.ext_on hdense (P.continuous.comp (U (q*t)).continuous)
      ((V t).continuous.comp P.continuous) ?_
    intro a ha
    let b := S.operator ⟨a, ha⟩
    have hab : Graph S.operator a b := ⟨ha, rfl⟩
    have hp := hP _ _ hab
    let F (s : ℝ) := P (U (q*s) a) - V s (P a)
    let G (s : ℝ) := q • P (U (q*s) b) - V s (q • P b)
    have hF (s : ℝ) : HasDerivAt F (Complex.I • G s) s := by
      have h₁ := (stone_orbit_deriv hU hab (q*s)).scomp_of_eq s
        ((hasDerivAt_id' s).const_mul q) rfl
      have hl := ((P.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt s h₁
      simp only [mul_one] at hl
      change HasDerivAt (fun r : ℝ => P (U (q*r) a)) (P (q • (Complex.I • U (q*s) b))) s at hl
      simpa only [F, G, Pi.sub_def, map_smul, smul_sub, ← Complex.coe_smul,
        smul_comm (q : ℂ) Complex.I] using hl.sub (stone_orbit_deriv hV hp s)
    have hsym (s : ℝ) : ⟪G s, F s⟫_ℂ = ⟪F s, G s⟫_ℂ := by
      have hg := graphSub (hP _ _ (stone_graph_orbit hU hab (q*s))) (stone_graph_orbit hV hp s)
      change Graph T.operator (F s) (G s) at hg
      have h := realSymmetric T measurable_id ⟨F s, hg.choose⟩ ⟨F s, hg.choose⟩
      change ⟪T.operator ⟨F s, hg.choose⟩, F s⟫_ℂ = ⟪F s, T.operator ⟨F s, hg.choose⟩⟫_ℂ at h
      rwa [hg.choose_spec] at h
    have hz (s : ℝ) : HasDerivAt (fun r => ⟪F r, F r⟫_ℂ) 0 s := by
      convert (hF s).inner ℂ (hF s) using 1
      simp only [inner_smul_right, inner_smul_left, Complex.conj_I, hsym, neg_mul, add_neg_cancel]
    have heq := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
      (fun s => (hz s).deriv) t 0
    have hF0 : F 0 = 0 := by simp only [F, mul_zero, stone_zero hU, stone_zero hV, sub_self]
    rw [hF0, inner_zero_left] at heq
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp heq)
  exact congrFun he v

end QG.Scalar.Scattering
