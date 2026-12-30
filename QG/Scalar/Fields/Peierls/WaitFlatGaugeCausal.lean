import QG.Scalar.Fields.Peierls.WaitFlatGaugeDefect
import QG.Scalar.Fields.Peierls.WaitFlatGaugeActualInverse

/-! Apply the actual matched-wait inverse to the potential tests of the
retarded-minus-advanced variation. -/

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

/-- Spatial metric component of the retarded-minus-advanced variation. -/
def causalDifferenceSpatialMetric (r a : Source) (p : Four) : Mat3 :=
  Matrix.of fun i j => r.1 p i.succ j.succ - a.1 p i.succ j.succ

/-- The smooth compactly carried Green variations supply the metric
part of the defect and the local spatial carrier of the entire load.
The only momentum input is the smooth trace of the Legendre variation
and its vanishing on zero germs of the metric direction. -/
theorem exists_causalDifferenceGaugeLoad {c : Constants} {r a J : Source}
    {g : Metric4} {φ : Function4} {I : Set ℝ}
    (hI : IsOpen I)
    (hr : Green c g φ I J r true) (ha : Green c g φ I J a false)
    (hrC : ∀ t ∈ I, ∃ U ∈ 𝓝 t, ∃ R : ℝ, ∀ p : Four,
      p.1 ∈ U → R < ‖p.2‖ → r.1 =ᶠ[𝓝 p] 0)
    (haC : ∀ t ∈ I, ∃ U ∈ 𝓝 t, ∃ R : ℝ, ∀ p : Four,
      p.1 ∈ U → R < ‖p.2‖ → a.1 =ᶠ[𝓝 p] 0)
    {trP : Function4} (hP : ContDiffOn ℝ ∞ trP (I ×ˢ univ))
    (hP0 : ∀ p : Four, r.1 =ᶠ[𝓝 p] a.1 → trP p = 0) :
    ∃ L : ℝ → Auxiliary 2 →L[ℝ] ℝ, ContDiffOn ℝ ∞ L I ∧
      ContDiffOn ℝ ∞ (fun p : ScalarModel.Four =>
        (L p.1).comp (auxShift (-p.2)).toContinuousLinearMap) (I ×ˢ univ) ∧
      ∀ t ∈ I, ∀ b : TestAux, L t (includeAux 2 b) =
        ∑ k : AuxiliarySlot, ∫ s, flatGaugeDefectCoefficient
          (causalDifferenceSpatialMetric r a) trP k (t,s) * testSlot k (ellipticAux b) s := by
  have hS := hI.prod (isOpen_univ : IsOpen (univ : Set Space3))
  have hEntry {u : Metric4} (hu : ContDiffOn ℝ ∞ u (I ×ˢ univ)) (i j : Index) :
      ContDiffOn ℝ ∞ (fun p => u p i j) (I ×ˢ univ) := by
    intro p hp
    exact ((QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mp
      (hu.contDiffAt (hS.mem_nhds hp))) i j).contDiffWithinAt
  have hR : ContDiffOn ℝ ∞ r.1 (I ×ˢ univ) := contDiffOn_infty.mpr fun n =>
    ((hr.1 n).1).mono (fun _ h => h.1)
  have hA : ContDiffOn ℝ ∞ a.1 (I ×ˢ univ) := contDiffOn_infty.mpr fun n =>
    ((ha.1 n).1).mono (fun _ h => h.1)
  apply exists_flatGaugeDefectLoad hI (fun i j => (hEntry hR i.succ j.succ).sub
    (hEntry hA i.succ j.succ)) hP
  intro t ht
  obtain ⟨U,hU,R,hR⟩ := hrC t ht
  obtain ⟨V,hV,A,hA⟩ := haC t ht
  refine ⟨U ∩ V,inter_mem hU hV,Metric.closedBall 0 (max R A),isCompact_closedBall _ _,?_⟩
  intro s z hs hz
  have hfar : max R A < ‖z‖ := by
    exact lt_of_not_ge (fun h => hz (by simpa only [Metric.mem_closedBall,dist_zero_right] using h))
  have hEq := (hR (s,z) hs.1 ((le_max_left _ _).trans_lt hfar)).trans
    (hA (s,z) hs.2 ((le_max_right _ _).trans_lt hfar)).symm
  refine ⟨hEq.mono (fun p hp => ?_), hP0 (s,z) hEq⟩
  ext i j
  change r.1 p i.succ j.succ - a.1 p i.succ j.succ = 0
  rw [hp,sub_self]

/-- Compact carrier on every closed interior strip supplies the local
carrier in the dual-load construction for either sign of the wait. -/
theorem greenMetric_locallyCarried_of_strips {d : History} {i : ℕ} {v : Source}
    (hv : ∀ {a b : ℝ}, Icc a b ⊆ interior d i →
      ∃ R : ℝ, ∀ p : Four, p.1 ∈ Icc a b → R < ‖p.2‖ → (v.1 =ᶠ[𝓝 p] 0) ∧ (v.2 =ᶠ[𝓝 p] 0)) :
    ∀ t ∈ interior d i, ∃ U ∈ 𝓝 t, ∃ R : ℝ, ∀ p : Four,
      p.1 ∈ U → R < ‖p.2‖ → v.1 =ᶠ[𝓝 p] 0 := by
  intro t ht
  obtain ⟨a,ha,hat⟩ := exists_between ht.1
  obtain ⟨b,htb,hb⟩ := exists_between ht.2
  have h : Icc a b ⊆ interior d i := fun q hq => ⟨ha.trans_le hq.1,hq.2.trans_lt hb⟩
  obtain ⟨R,hR⟩ := hv h
  exact ⟨Icc a b,Icc_mem_nhds hat htb,R,fun p hp hpR => (hR p hp hpR).1⟩

/-- Use the two actual Green fields of a complete source and the same
stationary branch for the exact weak potential correction. The remaining
trace input belongs to the Legendre variation of these selected fields. -/
theorem EinsteinFlow.wait_causalDifference_potentialCorrection {c : Constants} (F : EinsteinFlow c) :
    ∃ r > 0, r ≤ F.base.radius ∧ ∃ ρ > 0, ρ ≤ F.size ∧
      ∀ {x : Realized c} (e : Canonical.Background x),
        e.radius ≤ r → e.flow = F.flow → e.lift = F.base.lift →
        e.small ≤ ρ → e.time ≤ F.time →
        ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
        let I := interior d i
        let g := Canonical.waitMetric e d i
        let φ := Canonical.waitScalar e d i
        let y := Canonical.segment e d i
        ∀ J, CompleteSource g φ I J →
          ∃ ret adv, Green c g φ I J ret true ∧ Green c g φ I J adv false ∧
            WaitSpatialCarrier d i ret ∧ WaitSpatialCarrier d i adv ∧
            ∀ trP : Function4, ContDiffOn ℝ ∞ trP (I ×ˢ univ) →
              (∀ p : Four, ret.1 =ᶠ[𝓝 p] adv.1 → trP p = 0) →
              ∃ u : ℝ → Potential 2, ContDiffOn ℝ ∞ u I ∧
                ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
                  (I ×ˢ univ) ∧
                ∀ t ∈ I, ∀ b : TestAux, b.2 = 0 →
                  HasDerivAt (fun s : ℝ => weakVariation c (y t)
                    (realizeAux (F.base.w (coordinates 2 (y t)) + s • ((0,u t) : Auxiliary 2)))
                    (testAux (ellipticAux b)))
                    (∑ k : AuxiliarySlot, ∫ z, flatGaugeDefectCoefficient
                      (causalDifferenceSpatialMetric ret adv) trP k (t,z) *
                      testSlot k (ellipticAux b) z) 0 := by
  obtain ⟨r,hr,hrB,hInv⟩ := EinsteinFlow.wait_flatGaugeInverse F
  obtain ⟨ρ,hρ,hρF,hgeom⟩ := EinsteinFlow.waitMetric_nearFlatADM F
  refine ⟨r,hr,hrB,ρ,hρ,hρF,?_⟩
  intro x e her hf hl hs ht d i hd hi I g φ y J hJ
  have hGeom {a b : ℝ} (h : Icc a b ⊆ I) :
      ∃ L, NearFlatADMStrip g (waitSpatialMetric e d i) (waitLapse e d i)
        (waitShift e d i) (Icc a b) L :=
    hgeom e hf hl hs ht hd hi h
  obtain ⟨ret,hret,hretC⟩ := wait_exists_compactlyCarriedGreen e hd hi @hGeom J hJ true
  obtain ⟨adv,hadv,hadvC⟩ := wait_exists_compactlyCarriedGreen e hd hi @hGeom J hJ false
  refine ⟨ret,adv,hret,hadv,hretC,hadvC,?_⟩
  intro trP hP hP0
  obtain ⟨L,hL,hOrbit,hLrep⟩ := exists_causalDifferenceGaugeLoad isOpen_Ioo hret hadv
    (greenMetric_locallyCarried_of_strips hretC) (greenMetric_locallyCarried_of_strips hadvC) hP hP0
  obtain ⟨u,hu,_,huOrbit,hU⟩ := hInv e her hf hl (hs.trans hρF) ht hd hi L hL
  refine ⟨u,hu,huOrbit hOrbit,fun t ht b hb => ?_⟩
  rw [← hLrep t ht b]
  exact hU t ht b hb

end QG.Scalar.Fields
