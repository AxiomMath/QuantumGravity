import QG.Scalar.Measurements.Area.Modular.AreaFrameProfiles
import QG.Boson.AmpSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! Finite symplectic exhaustion for the original interval profiles. -/

noncomputable section

open MeasureTheory Set Filter QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Laboratory

private theorem finiteSymplectic_extension {E : Type*} [AddCommGroup E] [Module ℝ E]
    (σ : LinearMap.BilinForm ℝ E) (ha : σ.IsAlt) (hn : σ.Nondegenerate)
    (V : Submodule ℝ E) [Module.Finite ℝ V] (hV : (σ.restrict V).Nondegenerate) (x : E) :
    ∃ W : Submodule ℝ E, Module.Finite ℝ W ∧ V ≤ W ∧ x ∈ W ∧ (σ.restrict W).Nondegenerate := by
  classical
  let p (y : E) : V := ((σ.restrict V).toDual hV).symm ((σ y).domRestrict V)
  have hp (y z : E) (hz : z ∈ V) : σ (p y : E) z = σ y z :=
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := hV) (f := (σ y).domRestrict V) (v := ⟨z, hz⟩)
  have hres (y z : E) (hz : z ∈ V) : σ (y - p y) z = 0 := by
    rw [map_sub, LinearMap.sub_apply, hp y z hz, sub_self]
  by_cases hx : x ∈ V
  · exact ⟨V, inferInstance, le_rfl, hx, hV⟩
  let r : E := x - p x
  have hr : r ≠ 0 := fun h => hx (sub_eq_zero.mp h ▸ (p x).property)
  obtain ⟨y, hy⟩ : ∃ y, σ r y ≠ 0 := by
    by_contra! h
    exact hr (hn.1 r h)
  let s : E := y - p y
  have hrs : σ r s ≠ 0 := by
    change σ r (y - p y) ≠ 0
    rwa [map_sub, hres x _ (p y).property, sub_zero]
  have hsr : σ s r ≠ 0 := fun h => hrs (ha.isRefl _ _ h)
  let P : Submodule ℝ E := Submodule.span ℝ {r, s}
  have hPr : r ∈ P := Submodule.subset_span (by simp)
  have hPs : s ∈ P := Submodule.subset_span (by simp)
  have hPV (u : E) (hu : u ∈ P) (z : E) (hz : z ∈ V) : σ u z = 0 := by
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu
    rw [map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, hres x z hz, hres y z hz, smul_zero, smul_zero, add_zero]
  let W := V ⊔ P
  have hvw : V ≤ W := le_sup_left
  have hpw : P ≤ W := le_sup_right
  let : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite ℝ
    (by simpa only [Finset.coe_insert, Finset.coe_singleton] using
      (Finset.finite_toSet ({r, s} : Finset E)))
  refine ⟨W, inferInstanceAs (Module.Finite ℝ ↥(V ⊔ P)), hvw, ?_, ?_⟩
  · have h := W.add_mem (hvw (p x).property) (hpw hPr)
    simpa only [r, add_sub_cancel] using h
  · apply σ.nondegenerate_restrict_of_disjoint_orthogonal ha.isRefl
    rw [Submodule.disjoint_def]
    intro u hu huorth
    have hnull (z : E) (hz : z ∈ W) : σ u z = 0 :=
      ha.isRefl _ _ (LinearMap.BilinForm.mem_orthogonal_iff.mp huorth z hz)
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hu
    have hv0 : v = 0 := by
      have h : (⟨v, hv⟩ : V) = 0 := hV.1 _ fun z => by
        have h := hnull z (hvw z.property)
        rwa [map_add, LinearMap.add_apply, hPV w hw z z.property, add_zero] at h
      exact congrArg Subtype.val h
    subst v
    have hw0 (z : E) (hz : z ∈ P) : σ w z = 0 := by
      simpa only [zero_add] using hnull z (hpw hz)
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw
    have hpair (z : E) :
        σ (a • r + b • s) z = a * σ r z + b * σ s z := by
      rw [map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    have hA : a = 0 := by
      have h := hw0 s hPs
      rw [hpair, ha.self_eq_zero, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hrs
    have hB : b = 0 := by
      have h := hw0 r hPr
      rw [hpair, ha.self_eq_zero, mul_zero, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right hsr
    simp [hA, hB]

private theorem finiteSymplectic_sequence {E : Type*} [AddCommGroup E] [Module ℝ E]
    (σ : LinearMap.BilinForm ℝ E) (ha : σ.IsAlt) (hn : σ.Nondegenerate) (z : ℕ → E) :
    ∃ V : ℕ → Submodule ℝ E, Monotone V ∧
      (∀ n, Module.Finite ℝ (V n) ∧ (σ.restrict (V n)).Nondegenerate) ∧
      ∀ n, z n ∈ V (n + 1) := by
  classical
  let A := {V : Submodule ℝ E // Module.Finite ℝ V ∧ (σ.restrict V).Nondegenerate}
  let init : A := ⟨⊥, inferInstance, ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩⟩
  have hs (n : ℕ) (V : A) : ∃ W : A, V.val ≤ W.val ∧ z n ∈ W.val := by
    let := V.property.1
    obtain ⟨W, hfin, hle, hz, hnd⟩ := finiteSymplectic_extension σ ha hn V.val V.property.2 (z n)
    exact ⟨⟨W, hfin, hnd⟩, hle, hz⟩
  let step (n : ℕ) (V : A) : A := (hs n V).choose
  let seq : ℕ → A := Nat.rec init (fun n V => step n V)
  exact ⟨fun n => (seq n).val, monotone_nat_of_le_succ fun n => ((hs n (seq n)).choose_spec).1,
    fun n => (seq n).property, fun n => ((hs n (seq n)).choose_spec).2⟩

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : Band} {H : Harmonics} {S : Set Species}

private theorem inverseAmplitude (B : QG.Canonical.Null.FlatInverse e H I)
    (Y : intervalProfiles I S) : Amplitude (B.test Y) :=
  (B.finite Y Y.property.1).1

private theorem realSmulAmp (a : ℝ) (f : Amp) : a • f = (a : ℂ) • f := by
  funext k i
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]

/-- The original smooth profiles map real-linearly to one-particle amplitudes. -/
def intervalAmplitude (B : QG.Canonical.Null.FlatInverse e H I) :
    intervalProfiles I S →ₗ[ℝ] RealFrameAmbient := by
  let f (Y : intervalProfiles I S) := ampLp (B.test Y)
  have h (Y Z : intervalProfiles I S) (a : ℝ) : f (a • Y + Z) = a • f Y + f Z := by
    have he := B.realLinear Y Z Y.property.1 Z.property.1 a
    change B.test (a • Y.val + Z.val) =ᵐ[volume] a • B.test Y + B.test Z at he
    rw [realSmulAmp] at he
    have ha := amplitude_smul (a : ℂ) (inverseAmplitude B Y)
    have hz := inverseAmplitude B Z
    exact (ampLp_congr (inverseAmplitude B (a • Y + Z)) (amplitude_add ha hz) he).trans
      ((ampLp_add ha hz).trans (congrArg (fun u => u + f Z) (ampLp_smul _ (inverseAmplitude B Y))))
  have h0 : f 0 = 0 := by
    apply add_left_cancel (a := f 0)
    simpa only [zero_smul, zero_add, one_smul, add_zero] using (h 0 0 1).symm
  exact
    { toFun := f
      map_add' := fun Y Z => by simpa only [one_smul] using h Y Z 1
      map_smul' := fun a Y => by simpa only [add_zero, h0, RingHom.id_apply] using h Y 0 a }

/-- Imaginary physical pairing on the exact profile space. -/
def intervalForm (B : QG.Canonical.Null.FlatInverse e H I) :
    LinearMap.BilinForm ℝ (intervalProfiles I S) :=
  LinearMap.mk₂ ℝ (fun Y Z => (⟪intervalAmplitude B Y, intervalAmplitude B Z⟫_ℂ).im)
    (fun Y Z W => by rw [map_add, inner_add_left, Complex.add_im])
    (fun a Y Z => by
      rw [map_smul]
      change (⟪(a : ℂ) • intervalAmplitude B Y, intervalAmplitude B Z⟫_ℂ).im = _
      rw [inner_smul_left, Complex.conj_ofReal, Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, smul_eq_mul])
    (fun Y Z W => by rw [map_add, inner_add_right, Complex.add_im])
    (fun a Y Z => by
      rw [map_smul]
      change (⟪intervalAmplitude B Y, (a : ℂ) • intervalAmplitude B Z⟫_ℂ).im = _
      rw [inner_smul_right, Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, smul_eq_mul])

theorem intervalForm_apply (B : QG.Canonical.Null.FlatInverse e H I) (Y Z : intervalProfiles I S) :
    intervalForm B Y Z = (pairAmp (B.test Y) (B.test Z)).im :=
  congrArg Complex.im (ampLp_inner (inverseAmplitude B Y) (inverseAmplitude B Z))

theorem intervalForm_alt (B : QG.Canonical.Null.FlatInverse e H I) : (intervalForm (S := S) B).IsAlt :=
  fun Y => inner_self_im (𝕜 := ℂ) (intervalAmplitude B Y)

theorem intervalForm_nondegenerate (B : QG.Canonical.Null.FlatInverse e H I) :
    (intervalForm (S := S) B).Nondegenerate := by
  have hLeft (Y : intervalProfiles I S) (hY : ∀ Z, intervalForm B Y Z = 0) : Y = 0 := by
    by_contra h
    have hne : Y.val ≠ 0 := fun he => h (Subtype.ext he)
    obtain ⟨Z, hZ, hp⟩ := intervalProfile_exists_pair_pos B Y.property hne
    exact hp.ne' ((intervalForm_apply B Y ⟨Z, hZ⟩).symm.trans (hY ⟨Z, hZ⟩))
  exact ⟨hLeft, fun Y hY => hLeft Y fun Z => (intervalForm_alt B).isRefl _ _ (hY Z)⟩

/-- Every list of physical interval profiles is contained in an increasing sequence of
finite nondegenerate subspaces of the original profile space. -/
theorem intervalProfiles_finite_exhaustion (B : QG.Canonical.Null.FlatInverse e H I)
    (z : ℕ → intervalProfiles I S) :
    ∃ V : ℕ → Submodule ℝ (intervalProfiles I S), Monotone V ∧
      (∀ n, Module.Finite ℝ (V n) ∧ ((intervalForm B).restrict (V n)).Nondegenerate) ∧
      ∀ n, z n ∈ V (n + 1) :=
  finiteSymplectic_sequence (intervalForm B) (intervalForm_alt B) (intervalForm_nondegenerate B) z

end QG.Scalar.Laboratory
