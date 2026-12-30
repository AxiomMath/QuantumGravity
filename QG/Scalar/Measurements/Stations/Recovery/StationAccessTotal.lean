import QG.Recognition.Total
import QG.Scalar.Measurements.NullFaces.Operators.FaceWeakLimit

/-! Pass from a total family of tests to any finite family of vectors. -/

noncomputable section

open Filter QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records
open scoped Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private face_weak_ultralimit from QG.Scalar.Measurements.NullFaces.Operators.FaceWeakLimit

set_option autoImplicit false

/-- Finite entry approximations on a total family give a single accessible
channel on any specified finite family, uniformly on the test unit ball. -/
theorem stationAccessTotal {H : Hilbert} {ι : Type} (v : ι → H.E) (hv : Total v)
    (M N : Algebra H)
    (h : ∀ s : Finset ι, ∀ ε > (0 : ℝ), ∃ F : Channel H H,
      Accessible M F.pull ∧ ∀ i ∈ s, ∀ j ∈ s, ∀ T ∈ N, ‖T‖ ≤ 1 →
        ‖⟪v i, (F.pull T - T) (v j)⟫_ℂ‖ ≤ ε)
    {κ : Type} [Finite κ] (u : κ → H.E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Channel H H, Accessible M F.pull ∧
      ∀ (i j : κ) (T : Op H), T ∈ N → ‖T‖ ≤ 1 →
        ‖⟪u i, (F.pull T - T) (u j)⟫_ℂ‖ ≤ δ := by
  classical
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hChoice (a : Finset ι × ℕ) := h a.1 (ε a.2) (by dsimp [ε]; positivity)
  choose F hAccess hEntry using hChoice
  let l : Filter (Finset ι × ℕ) := atTop
  have hSnd : Tendsto (fun a : Finset ι × ℕ => a.2) l atTop := by
    apply tendsto_atTop.2
    intro k
    exact (eventually_ge_atTop ((∅ : Finset ι), k)).mono fun _ ha => ha.2
  have hPrecision : Tendsto (fun a : Finset ι × ℕ => ε a.2) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hSnd
  have hGood (i j : κ) : ∀ᶠ a in l, ∀ T ∈ N, ‖T‖ ≤ 1 →
      ‖⟪u i, ((F a).pull T - T) (u j)⟫_ℂ‖ ≤ δ := by
    let x := u i
    let y := u j
    let bad (a : Finset ι × ℕ) (T : Op H) :=
      T ∈ N ∧ ‖T‖ ≤ 1 ∧ δ < ‖⟪x, ((F a).pull T - T) y⟫_ℂ‖
    by_contra hEventually
    have hBad : ∃ᶠ a in l, ∃ T, bad a T := (not_eventually.mp hEventually).mono fun a ha => by
      push Not at ha
      exact ha
    let l' := l ⊓ 𝓟 {a | ∃ T, bad a T}
    let : l'.NeBot := frequently_iff_neBot.mp hBad
    let U := Ultrafilter.of l'
    have hUl : (U : Filter (Finset ι × ℕ)) ≤ l := (Ultrafilter.of_le l').trans inf_le_left
    have hExists : ∀ᶠ a in (U : Filter (Finset ι × ℕ)), ∃ T, bad a T := by
      apply Filter.Eventually.filter_mono (Ultrafilter.of_le l')
      exact eventually_inf_principal.mpr (.of_forall fun _ ha => ha)
    let T (a : Finset ι × ℕ) : Op H := if ha : ∃ S, bad a S then ha.choose else 0
    have hBadT : ∀ᶠ a in (U : Filter (Finset ι × ℕ)), bad a (T a) :=
      hExists.mono fun a ha => by simpa only [T, dite_eq_left ha] using ha.choose_spec
    have hNorm := hBadT.mono fun _ ha => ha.2.1
    have hNormF := hNorm.mono fun a ha => (pullNorm (F a).toOperation (T a)).trans ha
    obtain ⟨A, _, hLimit⟩ := face_weak_ultralimit U T hNorm
    obtain ⟨B, _, hLimitF⟩ := face_weak_ultralimit U (fun a => (F a).pull (T a)) hNormF
    have hEq : B = A := by
      apply onTotal hv
      intro q
      apply eqByTotal hv
      intro p
      have hSmall : ∀ᶠ a in (U : Filter (Finset ι × ℕ)),
          ‖⟪v p, (F a).pull (T a) (v q)⟫_ℂ - ⟪v p, T a (v q)⟫_ℂ‖ ≤ ε a.2 := by
        have hIndices : ∀ᶠ a in l, ({p, q} : Finset ι) ⊆ a.1 :=
          (eventually_ge_atTop (({p, q} : Finset ι), (0 : ℕ))).mono fun _ ha => ha.1
        filter_upwards [hIndices.filter_mono hUl, hBadT] with a ha ht
        simpa only [sub_apply, inner_sub_right] using
          hEntry a p (ha (by simp)) q (ha (by simp)) (T a) ht.1 ht.2.1
      have hZero := le_of_tendsto_of_tendsto
        (((hLimitF (v p) (v q)).sub (hLimit (v p) (v q))).norm)
        (hPrecision.mono_left hUl) hSmall
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hZero)
    have hGap : Tendsto (fun a => ‖⟪x, ((F a).pull (T a) - T a) y⟫_ℂ‖)
        (U : Filter (Finset ι × ℕ)) (𝓝 0) := by
      simpa only [sub_apply, inner_sub_right, hEq, sub_self, norm_zero] using
        ((hLimitF x y).sub (hLimit x y)).norm
    exact hδ.not_ge (ge_of_tendsto hGap (hBadT.mono fun _ ha => ha.2.2.le))
  have hList := eventually_all.mpr fun i => eventually_all.mpr (hGood i)
  have : l.NeBot := atTop_neBot
  obtain ⟨a, ha⟩ := hList.exists
  exact ⟨F a, hAccess a, ha⟩

end QG.Scalar.Measurements.Stations
