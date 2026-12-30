import QG.Scalar.Fields.Slices.SliceSourcedLoad
import QG.Scalar.Fields.Slices.SliceSourcedPairing
import QG.Scalar.Geometry.Flow.JointFields

/-! Jointly smooth physical auxiliary fields for the compact Euler source
on the same stationary chart as the reduced tangent. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2200000

private local instance auxiliaryNormed : NormedAddCommGroup (Auxiliary 2) := inferInstance
private local instance auxiliarySpace : NormedSpace ℝ (Auxiliary 2) := inferInstance

/-- The actual auxiliary Hessian equation has a smooth correction on
one source-independent subball. Its canonical fields are jointly smooth
in spacetime and vanish outside the temporal projection of the Euler
source. The same correction works for every free tangent. -/
theorem stationarySlice_smooth_euler_correction {c : Constants} (B : StationaryEnergy c) :
    ∃ r > 0, r ≤ B.radius ∧ ∀ {y : ℝ → Amp} {I : Set ℝ}, IsOpen I →
      Canonical.RegularSlices.SmoothFields B.lift y I →
      (∀ t ∈ I, inBall r (y t) ∧ SmoothEnergy (y t)) →
      (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) →
      ∀ {g : Metric4} {φ : Function4} {J : Source}, CompleteSource g φ I J →
      ∃ a : ℝ → Auxiliary 2, ContDiffOn ℝ ∞ a I ∧
        ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => auxShift p.2 (a p.1)) (I ×ˢ univ) ∧
        (∀ i : AuxiliarySlot, ContDiffOn ℝ ∞
          (fun p : ScalarModel.Four => auxiliarySlot (realizeAux (a p.1)) i p.2) (I ×ˢ univ)) ∧
        (∀ t ∉ Prod.fst '' locus J, a t = 0) ∧
        ∀ t ∈ I,
          let q := coordinates 2 (y t)
          let p : FieldInput := (q,B.w q)
          let ρ := fun r => massElement (liftMetric c (y t) (B.lift (y t)) r)
          ∀ (hm : ∀ i j, Integrable (sliceWeight J t ρ i j))
            (hs : Integrable (sliceScalarWeight J t ρ)) (u : Auxiliary 2),
            fderiv ℝ (fderiv ℝ B.A) p (0,a t) (0,u) =
              strongSliceLoad B J t ρ hm hs q (0,u) := by
  obtain ⟨r,hr,hrB,A,hA,hShift,hInv⟩ := stationarySlice_aux_adjoint_smooth_family B
  refine ⟨r,hr,hrB,?_⟩
  intro y I hI hfields hy hq g φ J hJ
  have hyB (t : ℝ) (ht : t ∈ I) : inBall B.radius (y t) ∧ SmoothEnergy (y t) :=
    ⟨⟨(hy t ht).1.1,(hy t ht).1.2.trans_le hrB⟩,(hy t ht).2⟩
  obtain ⟨S,hS,hSshift,hSzero,hSload⟩ := physicalSlice_elliptic_load_orbit B hI hfields hyB hJ
  let a (t : ℝ) := A (coordinates 2 (y t)) (flatInverse c 2 (S (t,0)))
  let D : Set ScalarModel.Four := I ×ˢ univ
  let q (p : ScalarModel.Four) := coordinates 2 (DS.translate (-p.2) (y p.1))
  let R (p : ScalarModel.Four) := S (p.1,-p.2)
  let U (p : ScalarModel.Four) := A (q p) (flatInverse c 2 (R p))
  have hqball {v : Amp} (hv : inBall r v) : coordinates 2 v ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (coordinates_norm_le_xNorm hv.1).trans_lt hv.2
  let flip (p : ScalarModel.Four) : ScalarModel.Four := (p.1,-p.2)
  have hFlip : ContDiff ℝ ∞ flip := contDiff_fst.prodMk contDiff_snd.neg
  have hFlipMap : MapsTo flip D D := fun _ hp => ⟨hp.1, mem_univ _⟩
  let translated (p : ScalarModel.Four) := coordinates 2 (DS.translate p.2 (y p.1))
  have hTranslated : ContDiffOn ℝ ∞ translated D :=
    contDiffOn_joint_translate (fun t ht => (hy t ht).2) hq 2
  have hq' : ContDiffOn ℝ ∞ q D := by
    change ContDiffOn ℝ ∞ (translated ∘ flip) D
    exact hTranslated.comp hFlip.contDiffOn hFlipMap
  have hqmap : MapsTo q D (Metric.ball 0 r) := by
    intro p hp
    apply hqball
    exact ⟨X_translate (hy p.1 hp.1).1.1 _, by
      rw [xNorm_translate]
      exact (hy p.1 hp.1).1.2⟩
  have hR : ContDiffOn ℝ ∞ R D :=
    (hS.comp hFlip).contDiffOn
  have hInverseInput : ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => flatInverse c 2 (R p)) D := by
    change ContDiffOn ℝ ∞ ((⇑(flatInverse c 2)) ∘ R) D
    exact (flatInverse c 2).contDiff.comp_contDiffOn hR
  have hU : ContDiffOn ℝ ∞ U D := (hA.comp hq' hqmap).clm_apply hInverseInput
  have hOrbit (p : ScalarModel.Four) (hp : p.1 ∈ I) : U p = auxShift p.2 (a p.1) :=
    hShift (hy p.1 hp).1 (hy p.1 hp).2 p.2 (S (p.1,0)) (R p)
      (fun u => hSshift p.1 (-p.2) u)
  refine ⟨a,?_,?_,?_,?_,?_⟩
  · let start (t : ℝ) : ScalarModel.Four := (t,0)
    have hStart : ContDiff ℝ ∞ start := contDiff_id.prodMk contDiff_const
    have hInput : ContDiffOn ℝ ∞ (fun t : ℝ => flatInverse c 2 (S (t,0))) I := by
      change ContDiffOn ℝ ∞ ((⇑(flatInverse c 2)) ∘ (S ∘ start)) I
      exact ((flatInverse c 2).contDiff.comp (hS.comp hStart)).contDiffOn
    exact (hA.comp (hq 2) (fun t ht => hqball (hy t ht).1)).clm_apply hInput
  · exact hU.congr (fun p hp => (hOrbit p hp.1).symm)
  · intro i
    let ev := scalarValue (0 : Space3) ∘L slot i
    apply (ev.contDiff.comp_contDiffOn hU).congr
    intro p hp
    change auxiliarySlot (realizeAux (a p.1)) i p.2 = ev (U p)
    rw [hOrbit p hp.1]
    change auxiliarySlot (realizeAux (a p.1)) i p.2 = scalarValue 0 (slot i (auxShift p.2 (a p.1)))
    calc
      _ = auxiliarySlot (realizeAux (auxShift p.2 (a p.1))) i 0 := by
        simpa only [zero_add] using (auxiliarySlot_realizeAux_shift p.2 0 (a p.1) i).symm
      _ = _ := congrFun (auxiliarySlot_realizeAux _ i) 0
  · intro t ht
    change A (coordinates 2 (y t)) (flatInverse c 2 (S (t,0))) = 0
    rw [hSzero t ht, map_zero, map_zero]
  · intro t ht q₀ p ρ hm hs u
    let L := strongSliceLoad B J t ρ hm hs q₀
    have h := hInv (hy t ht).1 (hy t ht).2 L (S (t,0)) (hSload t ht hm hs) u
    have hp : p ∈ Metric.ball (0 : FieldInput) (2 * B.radius) := by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
      have hy' := (hyB t ht).1
      exact (max_le ((coordinates_norm_le_xNorm hy'.1).trans
        (le_add_of_nonneg_right (norm_nonneg _)))
        (le_add_of_nonneg_left (xNorm_nonneg 2 (y t)))).trans_lt (B.graph_in_action (y t) hy')
    have hD : ContDiffAt ℝ 2 B.A p := (B.action_analytic p hp).contDiffAt
    rw [(hD.isSymmSndFDerivAt (by simp)).eq (0,a t) (0,u)]
    exact h

end QG.Scalar.Fields
