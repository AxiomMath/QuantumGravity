import QG.Scalar.Geometry.Spacetime.HarmonicADM
import QG.Scalar.Geometry.Spacetime.HarmonicPatchData
import QG.Scalar.Geometry.Spacetime.HarmonicLocalCoordinates
import QG.Scalar.Geometry.Spacetime.HarmonicDevelopments

/-! Prescribed harmonic coordinates on a smooth local spacelike restart slice. -/

noncomputable section

open Filter Matrix Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open ScalarModel Canonical.CommonDevelopment Gauge

/-- A harmonic chart with the original spatial coordinates on the restart
slice and the future unit normal as its inverse time column. -/
structure RestartHarmonicChart (g : Metric4) (S : Set Four) (r : Space3)
    (C : OpenPartialHomeomorph Four Four) : Prop where
  center : (0,r) ∈ C.source
  source : C.source ⊆ S
  smooth : ∀ n : ℕ, ContDiffOn ℝ n C C.source ∧ ContDiffOn ℝ n C.symm C.target
  wave : ∀ q ∈ C.source, ∀ i, box g (coordinate i ∘ C) q = 0
  forward : ∀ w, (0,w) ∈ C.source → C (0,w) = (0,w)
  inverse_normal : ∀ w, (0,w) ∈ C.source →
    fderiv ℝ C.symm (0,w) (1,0) =
      admUnitNormal (ADM.blockLapse (g (0,w))) (WithLp.toLp 2 (shiftOf (g (0,w))))
  normalized : ∀ w, (0,w) ∈ C.source →
    (spatialBlock (g (0,w))).PosDef ∧
    pullMetric C.symm g (0,w) = assemble (spatialBlock (g (0,w))) 1 0

theorem exists_restartHarmonicChart {g : Metric4} {S : Set Four} (hS : IsOpen S)
    {r : Space3} (hr : (0,r) ∈ S)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hSymm : ∀ q ∈ S, (g q).IsSymm)
    (hPos : (spatialBlock (g (0,r))).PosDef)
    (hLapse : 0 < ADM.blockLapseSq (g (0,r))) :
    ∃ C, RestartHarmonicChart g S r C := by
  let h (q : Four) := spatialBlock (g q)
  let N (q : Four) := ADM.blockLapse (g q)
  let V (q : Four) := shiftOf (g q)
  obtain ⟨U,hU,hrU,hUS,hADM⟩ := ADM.exists_ADM_patch hS hr
    (contDiffOn_metric_of_entries hS hG) hSymm hPos hLapse
  obtain ⟨hData,_,hN,hV⟩ := hADM h N V rfl rfl rfl
  have hh (i j : Axis) : ContDiffOn ℝ ∞ (fun q => h q i j) U := (hG i.succ j.succ).mono hUS
  obtain ⟨ρ,hρ,X,hXU,_,hX,hWave,hSlice,hNormal⟩ :=
    exists_localHarmonicFunctions hU isOpen_univ hrU (mem_univ r) h N V id hh hN hV
      (fun q hq => (hData q hq).1) (fun q hq => (hData q hq).2.1) contDiff_id.contDiffOn
  let W := Ioo (-ρ) ρ ×ˢ ball r ρ
  have hW : IsOpen W := isOpen_Ioo.prod isOpen_ball
  have hrW : (0,r) ∈ W := ⟨⟨neg_lt_zero.mpr hρ,hρ⟩,mem_ball_self hρ⟩
  simp only [zero_sub, zero_add] at hXU hX hWave
  let I := ContinuousLinearEquiv.refl ℝ Space3
  have hId (w : Space3) : HasFDerivAt id (I : Space3 →L[ℝ] Space3) w := hasFDerivAt_id w
  obtain ⟨C,hrC,hCW,hCX,hC,_,_⟩ := exists_smooth_ADM_coordinate_chart hW isOpen_ball
    (mem_ball_self hρ) hrW (fun i n => (hX i).of_le (by simp)) I (hId r) hSlice
    (hData _ hrU).2.1 (WithLp.toLp 2 (V (0,r))) (hNormal r (mem_ball_self hρ))
  have hForward (w : Space3) (hw : w ∈ ball r ρ) : C (0,w) = (0,w) := by
    rw [hCX]
    exact hSlice w hw
  have hInv (w : Space3) (hw : (0,w) ∈ C.source) :
      ∃ hn : 0 < N (0,w), HasFDerivAt C.symm
        ((admSliceJacobian (N (0,w)) hn (WithLp.toLp 2 (V (0,w))) I).symm : Four →L[ℝ] Four) (0,w) := by
    have hwU := hXU (hCW hw)
    have hPoint := hForward w (hCW hw).2
    have hwT := hPoint ▸ C.map_source hw
    have hn := (hData _ hwU).2.1
    have hXdiff (i : Index) : DifferentiableAt ℝ (X i) (0,w) :=
      ((hX i).contDiffAt (hW.mem_nhds (hCW hw))).differentiableAt (by simp)
    have hDiff := hasFDerivAt_ADM_coordinateMap isOpen_ball (hCW hw).2
      (((hC 1).1.contDiffAt (C.open_source.mem_nhds hw)).differentiableAt one_ne_zero)
      I (hId w) hForward hn (WithLp.toLp 2 (V (0,w)))
      (hCX.symm ▸ coordinateMap_fderiv_normal hXdiff (hNormal w (hCW hw).2))
    exact ⟨hn,hasFDerivAt_inverse_ADM_coordinate hw hPoint
      (((hC 1).2.contDiffAt (C.open_target.mem_nhds hwT)).differentiableAt one_ne_zero)
      hn (WithLp.toLp 2 (V (0,w))) I hDiff⟩
  refine ⟨C,hrC,hCW.trans (hXU.trans hUS),hC,?_,fun w hw => hForward w (hCW hw).2,?_,?_⟩
  · intro q hq i
    have hgerm : (fun p => assemble (h p) (N p) (V p)) =ᶠ[𝓝 q] g :=
      (show ∀ᶠ p in 𝓝 q, p ∈ U from hU.mem_nhds (hXU (hCW hq))).mono
        fun p hp => (hData p hp).2.2.symm
    rw [← box_eq_of_germ hgerm (EventuallyEq.refl _ _), hCX]
    have he : coordinate i ∘ coordinateMap X = X i := funext fun p => by
      simpa only [Function.comp_apply, coordinate_apply] using coordinateMap_at4 X p i
    rw [he]
    exact hWave i q (hCW hq)
  · intro w hw
    obtain ⟨hn,hD⟩ := hInv w hw
    rw [hD.fderiv]
    exact admSliceJacobian_symm_time hn _ _
  · intro w hw
    have ⟨hp,_,hg⟩ := hData _ (hXU (hCW hw))
    obtain ⟨hn,hD⟩ := hInv w hw
    have hY := (hForward w (hCW hw).2) ▸ C.left_inv hw
    refine ⟨hp, ?_⟩
    have hpull := pullMetric_of_ADM_coordinate hY (Matrix.isHermitian_iff_isSymm.mp hp.1)
      hn (WithLp.toLp 2 (V (0,w))) I hg hD
    have he : (Matrix.of fun i j => tensorPair (h (0,w)) (I.symm (axis i)) (I.symm (axis j))) =
        h (0,w) := by
      ext i j
      simp [I, tensorPair, axis, PiLp.single_apply, mul_ite]
    rw [he] at hpull
    exact hpull

end QG.Scalar.Geometry
