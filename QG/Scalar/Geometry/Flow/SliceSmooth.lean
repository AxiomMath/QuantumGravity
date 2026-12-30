import QG.Scalar.Geometry.Flow.JointFields
import QG.Scalar.Geometry.Flow.SolvedSmooth
import QG.Scalar.Geometry.Dirichlet.TranslationLaw
import QG.Canonical.RegularSlices

/-! Smooth spacetime reconstruction of the free and auxiliary fields on
the interior of a canonical solved trajectory. -/

noncomputable section
open Set
open scoped ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

/-- A canonical solved path has jointly smooth position, velocity,
conformal, longitudinal, lapse, and shift fields on its interior slab. -/
theorem solves_smooth_fields {s T : ℝ} {y : Amp} {f : ℝ → Amp}
    (hr : s ≤ G.radius) (hf : solves s G.grad y f T) :
    QG.Canonical.RegularSlices.SmoothFields B.lift f (Set.Ioo (-T) T) := by
  let I := Set.Ioo (-T) T
  have hs (t : ℝ) (ht : t ∈ I) : SmoothEnergy (f t) := (hf.2 t (Ioo_subset_Icc_self ht)).2.1
  have hb (t : ℝ) (ht : t ∈ I) : inBall B.radius (f t) := by
    have htB := (hf.2 t (Ioo_subset_Icc_self ht)).1
    exact ⟨htB.1, htB.2.trans_le (hr.trans G.subset)⟩
  have hcoords (m : ℕ) : ContDiffOn ℝ ∞ (coordinates m ∘ f) I := G.solves_smooth hr hf m
  let z₀ (p : Four) := coordinates 2 (DS.translate p.2 (f p.1))
  let flip (p : Four) : Four := (p.1, -p.2)
  let slab : Set Four := I ×ˢ univ
  let z := z₀ ∘ flip
  have htranslate : ContDiffOn ℝ ∞ z₀ slab :=
    contDiffOn_joint_translate (I := I) (f := f) hs hcoords 2
  have hflip : ContDiff ℝ ∞ flip := contDiff_fst.prodMk contDiff_snd.neg
  have hflipOn : ContDiffOn ℝ ∞ flip slab := hflip.contDiffOn
  have hflipMap : MapsTo flip slab slab := fun p hp => ⟨hp.1, mem_univ _⟩
  have hz : ContDiffOn ℝ ∞ z slab := htranslate.comp hflipOn hflipMap
  have hzdomain : MapsTo z slab (Metric.ball 0 B.radius) := by
    intro p hp
    change coordinates 2 (DS.translate (-p.2) (f p.1)) ∈ Metric.ball (0 : Phase) B.radius
    rw [Metric.mem_ball, dist_zero_right]
    exact (coordinates_norm_le_xNorm (X_translate (hb p.1 hp.1).1 _)).trans_lt
      (by rw [xNorm_translate]; exact (hb p.1 hp.1).2)
  have hgraph : ContDiffOn ℝ ∞ B.w (Metric.ball 0 B.radius) :=
    B.graph_analytic.contDiffOn Metric.isOpen_ball.uniqueDiffOn
  have hw : ContDiffOn ℝ ∞ (B.w ∘ z) slab := hgraph.comp hz hzdomain
  have haux (i : AuxiliarySlot) :
      ContDiffOn ℝ ∞ (fun p : Four => auxiliarySlot (B.lift (f p.1)) i p.2) slab := by
    let eval : Auxiliary 2 →L[ℝ] ℝ := scalarValue 0 ∘L slot i
    have heval : ContDiffOn ℝ ∞ (fun p : Four => eval (B.w (z p))) slab :=
      eval.contDiff.comp_contDiffOn hw
    apply heval.congr
    intro p hp
    change auxiliarySlot (realizeAux (B.w (coordinates 2 (f p.1)))) i p.2 =
      eval (B.w (coordinates 2 (DS.translate (-p.2) (f p.1))))
    have he (a : Auxiliary 2) : eval a = auxiliarySlot (realizeAux a) i 0 := by
      rw [auxiliarySlot_realizeAux]
      rfl
    rw [he, B.graph_translate (hb p.1 hp.1) p.2, auxiliarySlot_realizeAux_shift, zero_add]
  constructor
  · intro i
    exact position_contDiffOn_of_coordinates (I := I) (f := f) hs hcoords i
  · intro i
    exact velocity_contDiffOn_of_coordinates (I := I) (f := f) hs hcoords i
  · simpa only [auxiliarySlot] using haux (false, none)
  · intro i
    simpa only [auxiliarySlot] using haux (false, some i)
  · simpa only [auxiliarySlot] using haux (true, none)
  · intro i
    simpa only [auxiliarySlot] using haux (true, some i)

end PhaseGradient

end QG.Scalar.Geometry.Dirichlet
