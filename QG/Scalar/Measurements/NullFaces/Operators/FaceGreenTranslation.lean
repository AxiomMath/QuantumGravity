import QG.ScalarModel.Causal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Homeomorph.Lemmas

/-! Exact time translations of the complete-source and causal Green predicates. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory
open ScalarModel

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Time translation in the original Cartesian spacetime coordinates. -/
def faceTimeTranslate (a : ℝ) : Four ≃ₜ Four :=
  Homeomorph.addRight (a, 0)

@[simp] theorem faceTimeTranslate_fst (a : ℝ) (p : Four) :
    (faceTimeTranslate a p).1 = p.1 + a := rfl

@[simp] theorem faceTimeTranslate_snd (a : ℝ) (p : Four) :
    (faceTimeTranslate a p).2 = p.2 := by simp [faceTimeTranslate]

private theorem faceTimeTranslate_smooth (a : ℝ) (n : ℕ∞ω) :
    ContDiff ℝ n (faceTimeTranslate a) :=
  contDiff_id.add contDiff_const

/-- Pull back both components by the same time translation. -/
def faceTranslateSource (a : ℝ) (J : Source) : Source :=
  (J.1 ∘ faceTimeTranslate a, J.2 ∘ faceTimeTranslate a)

private theorem d4_translate (a : ℝ) (f : Function4) (i : Index) (p : Four) :
    d4 (fun q => f (faceTimeTranslate a q)) i p = d4 f i (faceTimeTranslate a p) := by
  change fderiv ℝ (fun q : Four => f (q + (a, 0))) p (unit4 i) = _
  rw [fderiv_comp_add_right]
  rfl

private theorem connection_translate (a : ℝ) (g : Metric4) (p : Four) (i j k : Index) :
    connection (g ∘ faceTimeTranslate a) p i j k = connection g (faceTimeTranslate a p) i j k := by
  simp only [connection, Function.comp_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [d4_translate a (fun q => g q b k), d4_translate a (fun q => g q b j),
    d4_translate a (fun q => g q j k)]

private theorem riemann_translate (a : ℝ) (g : Metric4) (p : Four) (i j k l : Index) :
    riemann (g ∘ faceTimeTranslate a) p i j k l = riemann g (faceTimeTranslate a p) i j k l := by
  unfold riemann
  simp only [connection_translate]
  rw [d4_translate a (fun q => connection g q i l j),
    d4_translate a (fun q => connection g q i k j)]

/-- Time translations intertwine the full nonlinear field equation, hence
also its linearization along any translated variation. -/
theorem faceFieldEq_translate (c : Constants) (a : ℝ) (g : Metric4) (φ : Function4) (p : Four) :
    fieldEq c (g ∘ faceTimeTranslate a) (φ ∘ faceTimeTranslate a) p =
      fieldEq c g φ (faceTimeTranslate a p) := by
  have hd (j : Index) :
      d4 (φ ∘ faceTimeTranslate a) j = fun q => d4 φ j (faceTimeTranslate a q) :=
    funext (d4_translate a φ j)
  simp only [ScalarModel.fieldEq, raise, ein, stress, ricci, riemann_translate, box, connection_translate, hd,
    Function.comp_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [d4_translate a (d4 φ j)]

private theorem tsupport_faceTranslate {E : Type*} [Zero E] (f : Four → E) (a : ℝ) :
    tsupport (f ∘ faceTimeTranslate a) = faceTimeTranslate a ⁻¹' tsupport f := by
  change closure (faceTimeTranslate a ⁻¹' Function.support f) =
    faceTimeTranslate a ⁻¹' closure (Function.support f)
  exact ((faceTimeTranslate a).preimage_closure _).symm

theorem faceLocus_translate (a : ℝ) (J : Source) :
    locus (faceTranslateSource a J) = faceTimeTranslate a ⁻¹' locus J := by
  simp only [locus, faceTranslateSource, tsupport_faceTranslate, Set.preimage_union]

/-- A translated complete source preserves its compactness, smoothness,
symmetry, source times and exact Ward equation. -/
theorem faceCompleteSource_translate {g : Metric4} {φ : Function4} {I : Set ℝ} {J : Source}
    (hJ : CompleteSource g φ I J) (a : ℝ) :
    CompleteSource (g ∘ faceTimeTranslate a) (φ ∘ faceTimeTranslate a)
      ((fun t : ℝ => t + a) ⁻¹' I) (faceTranslateSource a J) := by
  have hcompact {E : Type} [Zero E] {f : Four → E} (h : HasCompactSupport f) :
      HasCompactSupport (f ∘ faceTimeTranslate a) := by
    change IsCompact (tsupport (f ∘ faceTimeTranslate a))
    rw [tsupport_faceTranslate]
    exact (faceTimeTranslate a).isCompact_preimage.mpr h
  refine ⟨⟨hcompact hJ.1.1, fun n => (hJ.1.2.1 n).comp (faceTimeTranslate_smooth a n),
    fun p => hJ.1.2.2 _⟩, hcompact hJ.2.1,
    fun n => (hJ.2.2.1 n).comp (faceTimeTranslate_smooth a n), ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [faceLocus_translate] at hp
    exact hJ.2.2.2.1 ⟨faceTimeTranslate a p, hp, rfl⟩
  · intro p hp j
    have h := hJ.2.2.2.2 (faceTimeTranslate a p) hp j
    simp only [faceTranslateSource, Function.comp_apply, connection_translate]
    have hd (i : Index) :
        d4 (fun q => J.1 (faceTimeTranslate a q) i j) i p =
          d4 (fun q => J.1 q i j) i (faceTimeTranslate a p) :=
      d4_translate a (fun q => J.1 q i j) i p
    have hφ (i : Index) : d4 (φ ∘ faceTimeTranslate a) i p = d4 φ i (faceTimeTranslate a p) :=
      d4_translate a φ i p
    simp only [hd, hφ]
    exact h

private theorem causalPiece_translate {g : Metric4} {I : Set ℝ} {p q : Four} (a : ℝ)
    (h : causalPiece g I p q) :
    causalPiece (g ∘ faceTimeTranslate a) ((fun t : ℝ => t + a) ⁻¹' I)
      ((faceTimeTranslate a).symm p) ((faceTimeTranslate a).symm q) := by
  obtain ⟨f, h₀, h₁, hf, hc⟩ := h
  let F : ℝ → Four := fun t => -(a, 0) + f t
  have hF (t : ℝ) : faceTimeTranslate a (F t) = f t := by
    change -(a, (0 : Space3)) + f t + (a, 0) = f t
    abel
  refine ⟨F, (faceTimeTranslate a).injective (by rw [hF, h₀, Homeomorph.apply_symm_apply]),
    (faceTimeTranslate a).injective (by rw [hF, h₁, Homeomorph.apply_symm_apply]),
    contDiff_const.add hf, ?_⟩
  intro t ht
  obtain ⟨hdate, htime, hcone⟩ := hc t ht
  have hdate' : (F t).1 + a ∈ I := by rw [← faceTimeTranslate_fst, hF]; exact hdate
  have hderiv : deriv F t = deriv f t := deriv_const_add _
  exact ⟨hdate', hderiv ▸ htime, by simpa only [Function.comp_apply, hderiv, hF] using hcone⟩

/-- The certified reach of an oriented causal path is preserved, including
every intermediate date in the translated slab. -/
theorem faceReaches_translate {g : Metric4} {I : Set ℝ} {p q : Four}
    (a : ℝ) (h : Reaches g I p q) :
    Reaches (g ∘ faceTimeTranslate a) ((fun t : ℝ => t + a) ⁻¹' I)
      ((faceTimeTranslate a).symm p) ((faceTimeTranslate a).symm q) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hpq ih => exact ih.tail (causalPiece_translate a hpq)

/-- Pulling a Green solution back translates exactly the source, all
metric and scalar jets, and the oriented causal support. -/
theorem faceGreen_translate {c : Constants} {g : Metric4} {φ : Function4} {I : Set ℝ}
    {J v : Source} {forward : Bool} (h : Green c g φ I J v forward) (a : ℝ) :
    Green c (g ∘ faceTimeTranslate a) (φ ∘ faceTimeTranslate a)
      ((fun t : ℝ => t + a) ⁻¹' I) (faceTranslateSource a J) (faceTranslateSource a v) forward := by
  refine ⟨fun n => ⟨(h.1 n).1.comp (faceTimeTranslate_smooth a n).contDiffOn (fun _ hq => hq),
    (h.1 n).2.comp (faceTimeTranslate_smooth a n).contDiffOn (fun _ hq => hq)⟩, ?_⟩
  intro p hp
  obtain ⟨hs, hEq, hR⟩ := h.2 (faceTimeTranslate a p) hp
  refine ⟨hs, ?_, ?_⟩
  · convert hEq using 1
    · funext t
      exact faceFieldEq_translate c a (g + t • v.1) (φ + t • v.2) p
    · rfl
  · intro hv
    obtain ⟨q, hq, hreach⟩ := hR hv
    refine ⟨(faceTimeTranslate a).symm q, ?_, ?_⟩
    · rw [faceLocus_translate]
      simpa only [Set.mem_preimage, Homeomorph.apply_symm_apply] using hq
    · cases forward <;> simpa only [Bool.false_eq_true, ↓reduceIte, Homeomorph.symm_apply_apply]
        using faceReaches_translate a hreach

end QG.Scalar.Laboratory
