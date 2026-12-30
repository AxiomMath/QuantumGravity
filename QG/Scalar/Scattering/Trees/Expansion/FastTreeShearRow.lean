import QG.Scalar.Scattering.Trees.Expansion.FastTreeShearPort
import QG.Scalar.Scattering.Trees.Expansion.FastTreeWhiteLaw
import QG.Scalar.Fields.Operators.Plane
import QG.Scalar.Fields.Returns.Laws.RareFilterGraph
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection

/-! The cut white shear acting from one incident sector to two ordered daughters. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Boson Boson.TensorTests Fields
open private pairProduct pairProduct_mem from QG.Scalar.Fields.Operators.Plane
open private pairMomenta_preserving from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private screenCoordinate_symmetric from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection
open private tensorScreen_finset_sum from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScreen

def fastTreeShearRow (c : Constants) (cut : ShearCut) (v : Sector 1)
    (k : Shell 2) (b : Spins 2) : ℂ :=
  (Real.sqrt 2 : ℂ) * ∑ d : Component,
    ((cut.weight (planeTriple (k 0, k 1)) : ℂ) * fastTreeShear c (b 0) (b 1) d (k 0, k 1)) *
      v (fun _ => k 0 + k 1) (fun _ => d)

private theorem fastTreeShear_term_mem (c : Constants) (A : Shear c)
    (x y d : Component) {g : Space3 → ℂ} (hg : MemLp g 2 volume) :
    MemLp (fun k : Shell 2 =>
      ((A.cut.weight (planeTriple (k 0, k 1)) : ℂ) * fastTreeShear c x y d (k 0, k 1)) *
        g (k 0 + k 1)) 2 volume := by
  let h (p : Space3) := g (-p)
  let K (z : Space3 × Space3) :=
    (A.cut.weight (planeTriple z) : ℂ) * fastTreeShear c x y d z
  have hh : MemLp h 2 volume :=
    hg.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hw : Measurable (fun z => A.cut.weight (planeTriple z)) := by
    simpa only [rareShearFilter, inv_one, one_smul] using
      (show Measurable (fun z => rareShearFilter A.cut 1 z) from rareShearFilter_measurable A.cut 1)
  have hK : Measurable K := hw.complex_ofReal.mul (fastTreeShear_measurable c x y d)
  obtain ⟨B, _, hB⟩ := fastTreeShear_shell c A
  have hprod := (pairProduct_mem (i := 0) (j := 2) (by decide)
    (shellMajorant_mem A.cut.first) hh.norm).const_mul B
  have hmem : MemLp (fun z => K z * h (planeTriple z 2)) 2 volume := by
    refine hprod.mono' (hK.aestronglyMeasurable.mul
      (hh.aestronglyMeasurable.comp_quasiMeasurePreserving (plane_leg_quasiMeasurePreserving 2))) ?_
    refine ae_of_all _ fun z => ?_
    change ‖K z * h (planeTriple z 2)‖ ≤ B * (shellMajorant A.cut.first z.1 * ‖h (planeTriple z 2)‖)
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hB x y d z) (norm_nonneg _)
  have he (z : Space3 × Space3) : h (planeTriple z 2) = g (z.1 + z.2) := by
    change g (-(-z.1 - z.2)) = _
    rw [show -(-z.1 - z.2) = z.1 + z.2 by abel]
  simp_rw [he] at hmem
  exact hmem.comp_measurePreserving pairMomenta_preserving

private theorem fastTreeShear_screen_left (c : Constants) (y d : Component) (z : Space3 × Space3) :
    Screen z.1 (fun x => fastTreeShear c x y d z) := by
  let C : ℂ := 6 / ((c.hbar : ℂ) * Real.sqrt 2)
  let F (s : Spins 3) : Fibre :=
    (fastTreeWhite c s z * screenCoordinate y z.2 (s 1) *
      screenCoordinate d (z.1 + z.2) (s 2)) • screenCoordinate (s 0) z.1
  have h := screen_smul C (tensorScreen_finset_sum z.1 Finset.univ F fun s _ =>
    screen_smul _ (screenCoordinate_screen (s 0) z.1))
  convert h using 1
  funext x
  simp only [fastTreeShear, C, F, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  apply congrArg (fun t : ℂ => C * t)
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [screenCoordinate_symmetric x (s 0)]
  ring

private theorem fastTreeShear_screen_right (c : Constants) (x d : Component) (z : Space3 × Space3) :
    Screen z.2 (fun y => fastTreeShear c x y d z) := by
  let C : ℂ := 6 / ((c.hbar : ℂ) * Real.sqrt 2)
  let F (s : Spins 3) : Fibre :=
    (fastTreeWhite c s z * screenCoordinate x z.1 (s 0) *
      screenCoordinate d (z.1 + z.2) (s 2)) • screenCoordinate (s 1) z.2
  have h := screen_smul C (tensorScreen_finset_sum z.2 Finset.univ F fun s _ =>
    screen_smul _ (screenCoordinate_screen (s 1) z.2))
  convert h using 1
  funext y
  simp only [fastTreeShear, C, F, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  apply congrArg (fun t : ℂ => C * t)
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [screenCoordinate_symmetric y (s 1)]
  ring

/-- A one-particle wave gives an ordered square-integrable row with both daughter screens. -/
theorem fastTreeShear_ordered {H : Hilbert} (S : Sectors H) (c : Constants) (A : Shear c)
    (v : H.E) : Ordered (fastTreeShearRow c A.cut (S.wave 1 v)) := by
  refine ⟨fun b => ?_, ae_of_all _ fun k b j => ?_⟩
  · let g (d : Component) (p : Space3) := S.wave 1 v (fun _ => p) (fun _ => d)
    have hOne := (volume_preserving_funUnique (Fin 1) Space3).symm
      (MeasurableEquiv.funUnique (Fin 1) Space3)
    have hg (d : Component) : MemLp (g d) 2 volume :=
      ((S.valid 1 v).1 (fun _ => d)).comp_measurePreserving hOne
    exact (memLp_finsetSum Finset.univ fun d _ =>
      fastTreeShear_term_mem c A (b 0) (b 1) d (hg d)).const_mul (Real.sqrt 2 : ℂ)
  · let z : Space3 × Space3 := (k 0, k 1)
    let w : ℂ := A.cut.weight (planeTriple z)
    let f (d : Component) := S.wave 1 v (fun _ => k 0 + k 1) (fun _ => d)
    have hScreen (p : Space3) (F : Component → Fibre) (hF : ∀ d, Screen p (F d)) :
        Screen p (fun a => (Real.sqrt 2 : ℂ) * ∑ d : Component, w * F d a * f d) := by
      let G (d : Component) : Fibre := (w * f d) • F d
      have h := screen_smul (Real.sqrt 2 : ℂ)
        (tensorScreen_finset_sum p Finset.univ G fun d _ => screen_smul _ (hF d))
      convert h using 1
      funext a
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, G]
      apply congrArg (fun t : ℂ => (Real.sqrt 2 : ℂ) * t)
      exact Finset.sum_congr rfl fun d _ => by ring
    have hne : (0 : Fin 2) ≠ 1 := by decide
    fin_cases j
    · change Screen (k 0) (fun x => fastTreeShearRow c A.cut (S.wave 1 v) k (Function.update b 0 x))
      simpa only [fastTreeShearRow, Function.update_self, Function.update_of_ne hne.symm, z, w, f]
        using hScreen (k 0) (fun d x => fastTreeShear c x (b 1) d z)
          (fun d => fastTreeShear_screen_left c (b 1) d z)
    · change Screen (k 1) (fun y => fastTreeShearRow c A.cut (S.wave 1 v) k (Function.update b 1 y))
      simpa only [fastTreeShearRow, Function.update_self, Function.update_of_ne hne, z, w, f]
        using hScreen (k 1) (fun d y => fastTreeShear c (b 0) y d z)
          (fun d => fastTreeShear_screen_right c (b 0) d z)

end QG.Scalar.Scattering
