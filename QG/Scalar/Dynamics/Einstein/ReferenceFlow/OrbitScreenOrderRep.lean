import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHigherJets
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitScreenOrderDerivative
import QG.Scalar.Laboratory.Newton.Flow.NewtonWeakJet
import QG.Scalar.Laboratory.Newton.Flow.NewtonVelocityAccuracy
import QG.Scalar.Geometry.Flow.CommutatorTerms

/-! Uniform second energy order from the weak tests of the Hessian. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson QG.Scalar.Laboratory Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Scalar.Geometry (lower_X xNorm_add_le)
open private translate_at_zero from QG.Scalar.Geometry.Dirichlet.SpatialGenerator
open private weakNorm weakNorm_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

private theorem screen_weak_add (u v : E) : weakNorm (u + v) ≤ weakNorm u + weakNorm v := by
  simp only [weakNorm, map_add]
  exact norm_add_le _ _

private theorem screen_word_weak {w : Amp} (hw : SmoothEnergy w) {n : ℕ} (a : Fin n → Axis) :
    weakNorm (newtonPoint (spatialWord a w)) = normAmp (spatialWord a w) := by
  have hX := (spatialWord_bound 2 a (hw (2 + n))).1
  rw [newton_point_eq hX, weakNorm_physical hX]

private theorem screen_translate_zero {w : Amp} (hw : SmoothEnergy w) :
    newtonTranslate 0 (newtonPoint w) = newtonPoint w := by
  rw [newton_point_eq (hw 2), newtonTranslate_apply]
  exact Subtype.ext (congrArg (coordinates 2) (translate_at_zero w))

private theorem screen_translate_word {w : Amp} (hw : SmoothEnergy w) {n : ℕ} (a : Fin n → Axis) :
    iteratedFDeriv ℝ n (fun b => newtonTranslate b (newtonPoint w)) 0 (axis ∘ a) =
      newtonPoint (spatialWord a w) := by
  have hX := (spatialWord_bound 2 a (hw (2 + n))).1
  simpa only [newton_point_eq (hw 2), newton_point_eq hX] using newton_translate_iteratedFDeriv hw a

private theorem screen_axes_one (a : Fin 1 → Axis) : axis ∘ a = ![axis (a 0)] := by
  funext i
  fin_cases i
  rfl

private theorem screen_axes_two (a : Fin 2 → Axis) : axis ∘ a = ![axis (a 0), axis (a 1)] := by
  funext i
  fin_cases i <;> rfl

private theorem screen_translate_one {w : Amp} (hw : SmoothEnergy w) (j : Axis) :
    iteratedFDeriv ℝ 1 (fun b => newtonTranslate b (newtonPoint w)) 0 ![axis j] =
      newtonPoint (spatialWord ![j] w) := by
  simpa only [screen_axes_one, Matrix.cons_val_zero] using screen_translate_word hw ![j]

private theorem screen_translate_two {w : Amp} (hw : SmoothEnergy w) (j k : Axis) :
    iteratedFDeriv ℝ 2 (fun b => newtonTranslate b (newtonPoint w)) 0 ![axis j, axis k] =
      newtonPoint (spatialWord ![j,k] w) := by
  simpa only [screen_axes_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
    screen_translate_word hw ![j,k]

/-- The physical representative of the linearized gradient has a uniform
second energy order, with the base directions measured in strong energy
and the final direction measured in the physical norm. -/
private theorem screen_linearization_order {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    {f : E → ℝ} {x y l : Amp} (hPair : NewtonKernelPair f)
    (hG : ContDiff ℝ ∞ (newtonGradient f)) (hInvariant : ∀ b z, f (newtonTranslate b z) = f z)
    (hy : SmoothEnergy y) (hyA : xNorm 6 y ≤ A) (hx : SmoothEnergy x) (hxA : xNorm 6 x ≤ A)
    (hl : SmoothEnergy l)
    (hRep : newtonPoint l = fderiv ℝ (newtonGradient f) (newtonPoint y) (newtonPoint x))
    (hSecond : ∀ v w, NewtonJets 2 (newtonPoint y) (fun z => fderiv ℝ (fderiv ℝ f) z v w)
      (C * weakNorm v * weakNorm w)) :
    xNorm 2 l ≤ 4 ^ 2 * (C * A + 3 * (C * A ^ 2) + C * A ^ 3) := by
  obtain ⟨P, Q, hJets⟩ := orbit_higher_kernel_jets hC hPair hG hSecond
  let G := newtonGradient f
  let Y (b : Space3) := newtonTranslate b (newtonPoint y)
  let V (b : Space3) := newtonTranslate b (newtonPoint x)
  let z := newtonPoint y
  have hY : ContDiff ℝ ∞ Y := by
    simpa only [Y, newton_point_eq (hy 2)] using newton_translate_contDiff hy
  have hV : ContDiff ℝ ∞ V := by
    simpa only [V, newton_point_eq (hx 2)] using newton_translate_contDiff hx
  have hOrbit : (fun b => newtonTranslate b (newtonPoint l)) = fun b => fderiv ℝ G (Y b) (V b) := by
    funext b
    rw [hRep]
    exact (newton_linearization_translate hPair hG hInvariant b (newtonPoint y) (newtonPoint x)).symm
  have hStrong {n : ℕ} (hn : n ≤ 2) (a : Fin n → Axis) :
      ‖newtonPoint (spatialWord a y)‖ ≤ A := by
    rw [newton_point_eq (spatialWord_bound 2 a (hy (2 + n))).1]
    exact (spatialWord_coordinates_le hy (show 2 + n ≤ 6 by omega) a).trans hyA
  have hWeak {n : ℕ} (hn : n ≤ 2) (a : Fin n → Axis) :
      weakNorm (newtonPoint (spatialWord a x)) ≤ A := by
    rw [screen_word_weak hx]
    exact (spatialWord_norm_le hx (show n ≤ 6 by omega) a).trans hxA
  have hWzero : weakNorm (newtonPoint x) ≤ A := hWeak (n := 0) (by decide) Fin.elim0
  have b₁ (v : E) (hv : weakNorm v ≤ A) : weakNorm (fderiv ℝ G z v) ≤ C*A := by
    have h := newton_weak_jet (M := A) (n := 1) hPair hJets (by decide) (by decide)
      (fun _ => v) 0 hA (fun j hj => (hj (Fin.eq_zero j)).elim)
    simp only [iteratedFDeriv_one_apply, Nat.sub_self, pow_zero, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left hv hC)
  have b₂ (u v : E) (hu : ‖u‖ ≤ A) (hv : weakNorm v ≤ A) :
      weakNorm (iteratedFDeriv ℝ 2 G z ![u,v]) ≤ C*A^2 := by
    have hOther : ∀ j : Fin 2, j ≠ 1 → ‖(![u,v] : Fin 2 → E) j‖ ≤ A := by
      intro j hj
      fin_cases j
      · exact hu
      · exact (hj rfl).elim
    have h := newton_weak_jet hPair hJets (by decide : 1 ≤ 2) (by decide)
      ![u,v] 1 hA hOther
    change _ ≤ C * A^1 * weakNorm v at h
    rw [pow_one] at h
    exact h.trans (by
      calc
        _ ≤ C*A*A := mul_le_mul_of_nonneg_left hv (by positivity)
        _ = _ := by ring)
  have b₃ (u v w : E) (hu : ‖u‖ ≤ A) (hv : ‖v‖ ≤ A) (hw : weakNorm w ≤ A) :
      weakNorm (iteratedFDeriv ℝ 3 G z ![u,v,w]) ≤ C*A^3 := by
    have hOther : ∀ j : Fin 3, j ≠ 2 → ‖(![u,v,w] : Fin 3 → E) j‖ ≤ A := by
      intro j hj
      fin_cases j
      · exact hu
      · exact hv
      · exact (hj rfl).elim
    have h := newton_weak_jet hPair hJets (by decide : 1 ≤ 3) (by decide)
      ![u,v,w] 2 hA hOther
    exact h.trans (by
      calc
        _ ≤ C*A^2*A := mul_le_mul_of_nonneg_left hw (by positivity)
        _ = _ := by ring)
  have hB₂ : 0 ≤ C * A^2 := by positivity
  have hB₃ : 0 ≤ C * A^3 := by positivity
  apply (xNorm_bound_of_spatialWord 2 (M := C*A + 3*(C*A^2) + C*A^3) ?_).2
  intro n hn a
  refine ⟨(spatialWord_bound 0 a (hl (0 + n))).1, ?_⟩
  rw [← screen_word_weak hl a]
  have hnCases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hnCases with rfl | rfl | rfl
  · rw [spatialWord_zero, hRep]
    exact (b₁ _ hWzero).trans (by linarith only [hB₂, hB₃])
  · rw [← screen_translate_word hl a, hOrbit, screen_axes_one, orbit_screen_joint_one hG hY hV]
    simp only [Y, V, screen_translate_zero hy, screen_translate_zero hx,
      screen_translate_one hy, screen_translate_one hx]
    have h := (screen_weak_add _ _).trans (add_le_add (b₁ _ (hWeak (by decide) ![a 0]))
      (b₂ _ _ (hStrong (by decide) ![a 0]) hWzero))
    exact h.trans (by linarith only [hB₂, hB₃])
  · rw [← screen_translate_word hl a, hOrbit, screen_axes_two, orbit_screen_joint_two hG hY hV]
    simp only [Y, V, screen_translate_zero hy, screen_translate_zero hx,
      screen_translate_one hy, screen_translate_one hx, screen_translate_two hy, screen_translate_two hx]
    have h₀ := b₁ _ (hWeak (by decide) ![a 0,a 1])
    have h₁ := b₂ _ _ (hStrong (by decide) ![a 0]) (hWeak (by decide) ![a 1])
    have h₂ := b₂ _ _ (hStrong (by decide) ![a 1]) (hWeak (by decide) ![a 0])
    have h₃ := b₂ _ _ (hStrong (by decide) ![a 0,a 1]) hWzero
    have h₄ := b₃ _ _ _ (hStrong (by decide) ![a 0]) (hStrong (by decide) ![a 1]) hWzero
    exact (screen_weak_add _ _).trans ((add_le_add
      ((screen_weak_add _ _).trans (add_le_add h₀ h₁))
      ((screen_weak_add _ _).trans (add_le_add h₂
        ((screen_weak_add _ _).trans (add_le_add h₃ h₄))))).trans (by nlinarith only []))

/-- A smooth representative of the identity plus Hessian action satisfies
a uniform second energy order bound. -/
theorem orbit_screen_order_rep {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∃ K ≥ (0 : ℝ), ∀ {f : E → ℝ} {x y z : Amp}, NewtonKernelPair f →
      ContDiff ℝ ∞ (newtonGradient f) → (∀ b w, f (newtonTranslate b w) = f w) →
      SmoothEnergy y → xNorm 6 y ≤ A → SmoothEnergy x → xNorm 6 x ≤ A → SmoothEnergy z →
      newtonPoint z = newtonPoint x + fderiv ℝ (newtonGradient f) (newtonPoint y) (newtonPoint x) →
      (∀ v w, NewtonJets 2 (newtonPoint y) (fun a => fderiv ℝ (fderiv ℝ f) a v w)
        (C * weakNorm v * weakNorm w)) →
      xNorm 2 z ≤ K := by
  let K := 4^2 * (C*A + 3*(C*A^2) + C*A^3) + A
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro f x y z hPair hG hInvariant hy hyA hx hxA hz hRep hSecond
  let l := z - x
  have hl : SmoothEnergy l := fun m => x_sub (hz m) (hx m)
  have hPoint : newtonPoint l = fderiv ℝ (newtonGradient f) (newtonPoint y) (newtonPoint x) := by
    rw [show l = z - x from rfl, newton_point_sub (hz 2) (hx 2), hRep, add_sub_cancel_left]
  have hOrder := screen_linearization_order hC hA hPair hG hInvariant hy hyA hx hxA hl hPoint hSecond
  have hxOrder : xNorm 2 x ≤ A := (lower_X (by decide) (hx 6)).2.trans hxA
  rw [← sub_add_cancel z x]
  exact (xNorm_add_le (hl 2) (hx 2)).trans (add_le_add hOrder hxOrder)

end QG.Scalar.Dynamics.Einstein
