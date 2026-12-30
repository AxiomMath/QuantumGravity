import QG.Scalar.Geometry.Flow.ScaleOrbit
import QG.Scalar.Geometry.Dirichlet.SpatialWordRegularity

/-! Recovery of all weighted orders from a jointly smooth translation orbit. -/

noncomputable section
open Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel Canonical.BH.RegularFlow Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2300000

private theorem orbit_section_iterated {F : ScalarModel.Four → Phase} {I : Set ℝ} (hI : IsOpen I)
    (hF : ContDiffOn ℝ ∞ F (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) (n : ℕ) :
    iteratedFDeriv ℝ n (fun x : Space3 => F (t,x)) 0 =
      (iteratedFDeriv ℝ n F (t,0)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ Space3) := by
  let a : ScalarModel.Four := (t,0)
  let R := ContinuousLinearMap.inr ℝ ℝ Space3
  let U := I ×ˢ (univ : Set Space3)
  let S := (fun q : ScalarModel.Four => a + q) ⁻¹' U
  let A := fun q : ScalarModel.Four => a + q
  have hU : IsOpen U := hI.prod isOpen_univ
  have ha : a ∈ U := ⟨ht,mem_univ _⟩
  have hA : ContDiff ℝ ∞ A := contDiff_const.add contDiff_id
  have hS : IsOpen S := hU.preimage hA.continuous
  have hmap : MapsTo R univ S := by
    intro x _
    change (a + R x) ∈ U
    simpa only [a, R, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
      (show (t,x) ∈ U from ⟨ht,mem_univ _⟩)
  have hFA : ContDiffOn ℝ ∞ (F ∘ A) S := hF.comp hA.contDiffOn (fun _ h => h)
  have he : (fun x : Space3 => F (t,x)) = ((F ∘ A) ∘ R) := by
    funext x
    simp [A,a,R]
  have hpre : R ⁻¹' S = univ := eq_univ_of_forall (fun x => hmap (mem_univ x))
  have hR0 : R 0 ∈ S := hmap (mem_univ _)
  have horbit := R.iteratedFDerivWithin_comp_right hFA hS.uniqueDiffOn
    (by rw [hpre]; exact uniqueDiffOn_univ) hR0 (by simp : (n : ℕ∞ω) ≤ ∞)
  rw [hpre] at horbit
  rw [he, ← iteratedFDerivWithin_univ, horbit]
  have hAt : ContDiffAt ℝ (n : ℕ∞ω) (F ∘ A) (R 0) :=
    ((hFA _ hR0).contDiffAt (hS.mem_nhds hR0)).of_le (by simp)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hS.uniqueDiffOn hAt hR0]
  rw [show F ∘ A = (fun q : ScalarModel.Four => F (a + q)) from rfl, iteratedFDeriv_comp_add_left]
  simp [R,a]

/-- Joint parameter and translation smoothness of the base weighted orbit
upgrades a family to the full weighted energy scale. -/
theorem sliceRegularity_of_joint_translate {I : Set ℝ} {f : ℝ → Amp}
    (hI : IsOpen I) (hf : ∀ t ∈ I, X 2 (f t))
    (hF : ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => coordinates 2 (DS.translate p.2 (f p.1)))
      (I ×ˢ univ)) :
    (∀ t ∈ I, SmoothEnergy (f t)) ∧ ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ f) I := by
  let F (p : ScalarModel.Four) := coordinates 2 (DS.translate p.2 (f p.1))
  let U := I ×ˢ (univ : Set Space3)
  have hU : IsOpen U := hI.prod isOpen_univ
  have hs (t : ℝ) (ht : t ∈ I) : ∀ l : ℕ,
      ContDiff ℝ l (fun x : Space3 => coordinates 2 (DS.translate x (f t))) := by
    intro l
    let mk (x : Space3) : ScalarModel.Four := (t,x)
    have hmap : MapsTo mk univ U := fun _ _ => ⟨ht,mem_univ _⟩
    have hmk : ContDiff ℝ ∞ mk := contDiff_const.prodMk contDiff_id
    have hc : ContDiffOn ℝ ∞ (F ∘ mk) univ := hF.comp hmk.contDiffOn hmap
    exact (contDiffOn_univ.mp hc).of_le (by simp)
  have hword (t : ℝ) (ht : t ∈ I) (n : ℕ) (a : Fin n → Axis) :=
    spatialWord_of_contDiff (hf t ht) (hs t ht) a
  have hS (t : ℝ) (ht : t ∈ I) : SmoothEnergy (f t) :=
    smoothEnergy_of_spatialWord (fun n a => (hword t ht n a).1)
  refine ⟨hS, fun m => contDiffOn_coordinates_of_spatialWord hS ?_ m⟩
  intro n a
  have hD : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ n F) U := by
    intro p hp
    exact (((hF p hp).contDiffAt (hU.mem_nhds hp)).iteratedFDeriv_right (by simp)).contDiffWithinAt
  let v (i : Fin n) : ScalarModel.Four := (0,axis (a i))
  have hc : ContDiffOn ℝ ∞ (fun t => iteratedFDeriv ℝ n F (t,0) v) I :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ScalarModel.Four) Phase v).contDiff.comp_contDiffOn
      (hD.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ ht => ⟨ht, mem_univ _⟩)))
  apply hc.congr
  intro t ht
  rw [← (hword t ht n a).2, orbit_section_iterated hI hF ht]
  rfl

end QG.Scalar.Fields
