import QG.Scalar.Measurements.NullFaces.Operators.FaceWeakLimit

/-! Uniform control of finite-coefficient compressions after normal pullback. -/

noncomputable section

open Filter QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Laboratory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private face_weak_ultralimit from QG.Scalar.Measurements.NullFaces.Operators.FaceWeakLimit

set_option autoImplicit false

/-- If each coefficient is eventually fixed for every observable, its
normal pullback is eventually approximated uniformly on the operator unit ball. -/
theorem stationNormalLimit {H K : Hilbert} {α : Type} (l : Filter α)
    (E : α → Channel H H)
    (h : ∀ u v : H.E, ∀ᶠ a in l, ∀ T : Op H,
      ⟪u, (E a).pull T v⟫_ℂ = ⟪u, T v⟫_ℂ)
    (F : Channel K H) (u v : K.E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in l, ∀ T : Op H, ‖T‖ ≤ 1 →
      ‖⟪u, (F.pull ((E a).pull T) - F.pull T) v⟫_ℂ‖ ≤ ε := by
  classical
  let bad (a : α) (T : Op H) :=
    ‖T‖ ≤ 1 ∧ ε < ‖⟪u, (F.pull ((E a).pull T) - F.pull T) v⟫_ℂ‖
  by_contra hEventually
  have hBad : ∃ᶠ a in l, ∃ T, bad a T := (not_eventually.mp hEventually).mono fun a ha => by
    push Not at ha
    exact ha
  let l' := l ⊓ 𝓟 {a | ∃ T, bad a T}
  let : l'.NeBot := frequently_iff_neBot.mp hBad
  let U := Ultrafilter.of l'
  have hUl : (U : Filter α) ≤ l := (Ultrafilter.of_le l').trans inf_le_left
  have hExists : ∀ᶠ a in (U : Filter α), ∃ T, bad a T := by
    apply Filter.Eventually.filter_mono (Ultrafilter.of_le l')
    exact eventually_inf_principal.mpr (.of_forall fun _ ha => ha)
  let T (a : α) : Op H := if ha : ∃ S, bad a S then ha.choose else 0
  have hBadT : ∀ᶠ a in (U : Filter α), bad a (T a) := hExists.mono fun a ha => by
    simpa only [T, dite_eq_left ha] using ha.choose_spec
  have hNorm := hBadT.mono fun _ ha => ha.1
  obtain ⟨A, _, hLimit⟩ := face_weak_ultralimit U T hNorm
  have hNormE : ∀ᶠ a in (U : Filter α), ‖(E a).pull (T a)‖ ≤ 1 :=
    hNorm.mono fun a ha => (pullNorm (E a).toOperation (T a)).trans ha
  have hLimitE (p q : H.E) :
      Tendsto (fun a => ⟪p, (E a).pull (T a) q⟫_ℂ) (U : Filter α) (𝓝 ⟪p, A q⟫_ℂ) := by
    apply (hLimit p q).congr'
    exact ((h p q).filter_mono hUl).mono fun a ha => (ha (T a)).symm
  have hGap : Tendsto (fun a => ‖⟪u, (F.pull ((E a).pull (T a)) - F.pull (T a)) v⟫_ℂ‖)
      (U : Filter α) (𝓝 0) := by
    have hPulled := face_normal_pull_weak_limit hLimitE hNormE F.toOperation u v
    have hOriginal := face_normal_pull_weak_limit hLimit hNorm F.toOperation u v
    simpa only [sub_apply, inner_sub_right, sub_self, norm_zero] using
      (hPulled.sub hOriginal).norm
  exact hε.not_ge (ge_of_tendsto hGap (hBadT.mono fun _ ha => ha.2.le))


end QG.Scalar.Measurements.Stations
