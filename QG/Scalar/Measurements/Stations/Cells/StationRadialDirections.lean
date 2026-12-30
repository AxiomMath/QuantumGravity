import QG.Scalar.Geometry.Flow.JointCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Joint smoothness and the transverse derivative from time and oblique slices. -/

open Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The time and oblique derivatives give a full derivative on an open patch. -/
theorem stationRadialDirections {O : Set (ℝ × ℝ)} (ho : IsOpen O) (c : ℝ)
    {Y T S : ℝ × ℝ → ℝ} {n : ℕ}
    (ht : ContDiffOn ℝ (↑n : WithTop ℕ∞) T O)
    (hs : ContDiffOn ℝ (↑n : WithTop ℕ∞) S O)
    (hT : ∀ p ∈ O, HasDerivAt (fun t => Y (t,p.2)) (T p) p.1)
    (hS : ∀ p ∈ O, HasDerivAt (fun x => Y (p.1+c*(x-p.2),x)) (S p) p.2) :
    ContDiffOn ℝ (↑(n+1) : WithTop ℕ∞) Y O ∧
    ∀ p ∈ O, HasDerivAt (fun x => Y (p.1,x)) (S p - c*T p) p.2 := by
  let shear (p : ℝ × ℝ) := (p.1+c*p.2,p.2)
  let unshear (p : ℝ × ℝ) := (p.1-c*p.2,p.2)
  let U := shear ⁻¹' O
  have hshear (m : WithTop ℕ∞) : ContDiff ℝ m shear := by
    dsimp only [shear]
    fun_prop
  have hunshear (m : WithTop ℕ∞) : ContDiff ℝ m unshear := by
    dsimp only [unshear]
    fun_prop
  have hinv (p : ℝ × ℝ) : shear (unshear p) = p := by
    ext <;> simp [shear, unshear]
  have hU : IsOpen U := ho.preimage (hshear 0).continuous
  have hmap : MapsTo shear U O := fun _ hp => hp
  have hcomp : ContDiffOn ℝ (↑(n+1) : WithTop ℕ∞) (Y ∘ shear) U := by
    refine QG.Scalar.Geometry.Dirichlet.contDiffOn_prod_of_directions hU ?_ ?_
    · intro w
      refine ⟨fun p => w • T (shear p),
        (ht.comp (hshear _).contDiffOn hmap).const_smul w, ?_⟩
      intro p hp
      have hline : HasDerivAt (fun h : ℝ => p.1 + h • w + c*p.2) w 0 := by
        simpa only [smul_eq_mul, one_mul] using
          (((hasDerivAt_id' (0 : ℝ)).mul_const w).const_add p.1).add_const (c*p.2)
      exact (hT (shear p) (hmap hp)).scomp_of_eq 0 hline (by simp [shear])
    · refine ⟨S ∘ shear, hs.comp (hshear _).contDiffOn hmap, ?_⟩
      intro p hp
      have hline : (fun x => (Y ∘ shear) (p.1,x)) =
          fun x => Y ((shear p).1+c*(x-(shear p).2),x) := by
        funext x
        have he : p.1+c*x = p.1+c*p.2+c*(x-p.2) := by ring
        change Y (p.1+c*x,x) = Y (p.1+c*p.2+c*(x-p.2),x)
        rw [he]
      rw [hline]
      exact hS (shear p) (hmap hp)
  have hmap' : MapsTo unshear O U := by
    intro p hp
    change shear (unshear p) ∈ O
    rwa [hinv]
  have hY : ContDiffOn ℝ (↑(n+1) : WithTop ℕ∞) Y O :=
    (hcomp.comp (hunshear _).contDiffOn hmap').congr fun p _ =>
      (congrArg Y (hinv p)).symm
  refine ⟨hY, ?_⟩
  intro p hp
  let A := fderiv ℝ Y p
  have hA : HasFDerivAt Y A p :=
    (((hY p hp).contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have htime : HasDerivAt (fun t : ℝ => (t,p.2)) ((1,0) : ℝ × ℝ) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hoblique : HasDerivAt (fun x : ℝ => (p.1+c*(x-p.2),x)) ((c,1) : ℝ × ℝ) p.2 := by
    have hfirst : HasDerivAt (fun x : ℝ => p.1+c*(x-p.2)) c p.2 := by
      simpa only [mul_one] using
        (((hasDerivAt_id' p.2).sub_const p.2).const_mul c).const_add p.1
    exact hfirst.prodMk (hasDerivAt_id' p.2)
  have hTA : A (1,0) = T p :=
    (hA.comp_hasDerivAt p.1 htime).unique (hT p hp)
  have hSA : A (c,1) = S p :=
    (hA.comp_hasDerivAt_of_eq p.2 hoblique (by simp)).unique (hS p hp)
  have hsplit : (c,1) = c • ((1,0) : ℝ × ℝ) + (0,1) := by
    ext <;> simp [smul_eq_mul]
  have hR : A (0,1) = S p - c*T p := by
    rw [← hSA, hsplit, map_add, map_smul, hTA, smul_eq_mul]
    ring
  have hradial := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  simpa only [Function.comp_def, hR] using hA.comp_hasDerivAt p.2 hradial


end QG.Scalar.Measurements.Stations
