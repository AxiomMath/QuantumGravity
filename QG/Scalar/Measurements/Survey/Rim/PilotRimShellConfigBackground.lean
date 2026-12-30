import QG.Scalar.Measurements.Survey.Rim.PilotRimShellSeed
import QG.Scalar.Measurements.Survey.Rim.SeedInteriorJets
import QG.Scalar.Fields.Peierls.WaitChartFamily

/-! Joint spatial regularity of the actual stationary auxiliary fields. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Fields QG.Scalar.Laboratory.PilotGrazingNewtonMargin
open Set Metric Matrix
open scoped ContDiff BoundedContinuousFunction

open private translated_family_coordinates from QG.Scalar.Fields.Peierls.WaitChartFamily
open private seed_energy_smoothFamily from QG.Scalar.Measurements.Survey.Rim.SeedInteriorJets

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

/-- The stationary graph furnishes jointly smooth readings of each
auxiliary scalar slot and of the free position and velocity. -/
theorem rimShell_stationary_family_readings {c : Constants} (B : StationaryEnergy c)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {O : Set E} {y : E → Amp}
    (hy : ∀ t ∈ O, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    (hC : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) O) :
    (∀ i, ContDiffOn ℝ ∞ (fun p : E × Space3 =>
      auxiliarySlot (B.lift (y p.1)) i p.2) (O ×ˢ univ)) ∧
    (∀ i, ContDiffOn ℝ ∞ (fun p : E × Space3 => position (y p.1) i p.2) (O ×ˢ univ)) ∧
    (∀ i, ContDiffOn ℝ ∞ (fun p : E × Space3 => velocity (y p.1) i p.2) (O ×ˢ univ)) := by
  let q (p : E × Space3) := coordinates 2 (DS.translate (-p.2) (y p.1))
  have hq : ContDiffOn ℝ ∞ q (O ×ˢ univ) :=
    translated_family_coordinates (fun t ht => (hy t ht).2) hC 2
  have hqB : MapsTo q (O ×ˢ univ) (ball 0 B.radius) := by
    intro p hp
    apply reading_coordinates_ball B
    exact ⟨X_translate (hy p.1 hp.1).1.1 _, by rw [xNorm_translate]; exact (hy p.1 hp.1).1.2⟩
  have hW : ContDiffOn ℝ ∞ B.w (ball 0 B.radius) :=
    fun z hz => (B.graph_analytic z hz).contDiffAt.contDiffWithinAt
  have hw := hW.comp hq hqB
  refine ⟨?_,?_,?_⟩
  · intro i
    let ev := (scalarValue 0).comp (slot i)
    apply (ev.contDiff.comp_contDiffOn hw).congr
    intro p hp
    change auxiliarySlot (realizeAux (B.w (coordinates 2 (y p.1)))) i p.2 =
      ev (B.w (q p))
    rw [show B.w (q p) = auxShift p.2 (B.w (coordinates 2 (y p.1))) from
      B.graph_translate (hy p.1 hp.1).1 p.2]
    change _ = scalarValue 0 (slot i (auxShift p.2 (B.w (coordinates 2 (y p.1)))))
    rw [auxiliarySlot_realizeAux,slot_shift,scalarValue_shift,zero_add]
    rfl
  · intro i
    apply ((positionEvaluation 2 i 0).contDiff.comp_contDiffOn hq).congr
    intro p hp
    change position (y p.1) i p.2 =
      positionEvaluation 2 i 0 (coordinates 2 (DS.translate (-p.2) (y p.1)))
    rw [positionEvaluation_eq le_rfl (X_translate (hy p.1 hp.1).1.1 _),
      position_translate_neg,zero_add]
  · intro i
    apply ((velocityEvaluation 2 i 0).contDiff.comp_contDiffOn hq).congr
    intro p hp
    change velocity (y p.1) i p.2 =
      velocityEvaluation 2 i 0 (coordinates 2 (DS.translate (-p.2) (y p.1)))
    rw [velocityEvaluation_eq le_rfl (X_translate (hy p.1 hp.1).1.1 _),
      velocity_translate_neg,zero_add]

/-- Single-slot spatial differentiation preserves joint smoothness on
the open parameter domain times all of space. -/
theorem rimShell_joint_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set E} (hO : IsOpen O) {f : E × Space3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (O ×ˢ univ)) (j : Axis) :
    ContDiffOn ℝ ∞ (fun p : E × Space3 => partialD (fun x => f (p.1,x)) j p.2)
      (O ×ˢ univ) := by
  let v : E × Space3 := (0,axis j)
  have hOpen := hO.prod (isOpen_univ : IsOpen (univ : Set Space3))
  have hD : ContDiffOn ℝ ∞ (fun p => fderiv ℝ f p v) (O ×ˢ univ) :=
    (hf.fderiv_of_isOpen hOpen (by simp)).clm_apply contDiffOn_const
  apply hD.congr
  intro p hp
  let I : Space3 →L[ℝ] E × Space3 := ContinuousLinearMap.inr ℝ E Space3
  have hI : HasFDerivAt (fun x : Space3 => (p.1,x)) I p.2 :=
    by simpa [I, ContinuousLinearMap.inr] using I.hasFDerivAt.const_add (p.1,0)
  have hDiff := (hf.contDiffAt (hOpen.mem_nhds hp)).differentiableAt (by simp)
  have h := hDiff.hasFDerivAt.comp (g := f) p.2 hI
  exact DFunLike.congr_fun h.fderiv (axis j)

private def rimShell_backgroundWeight (c : Constants) (y : Amp) (a : Aux) (x : Space3) : ℝ :=
  (1+a.2.1 x) / (Real.sqrt (spatialMetric c y a x 0 0))^3

/-- The first background rates and two spatial derivatives of the
configuration weight are uniformly bounded on a compact set of parameters
and spatial points. The value set is compact with positive determinant. -/
theorem rimShell_stationary_family_background {c : Constants} (B : StationaryEnergy c)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {O U : Set E} {y : E → Amp}
    (hO : IsOpen O) (hU : IsCompact U) (hUO : U ⊆ O)
    (hy : ∀ t ∈ O, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    (hC : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) O) {F : Set Space3} (hF : IsCompact F) :
    ∃ (S : Set ValueCoordinates) (M W : ℝ), IsCompact S ∧ 0 ≤ M ∧ 0 ≤ W ∧
      (∀ z ∈ S, 0 < (DensityValues.ofCoords z).metric.det) ∧
      ∀ t ∈ U, let a := B.lift (y t)
        ContDiff ℝ 3 (rimShell_backgroundWeight c (y t) a) ∧
        ∀ x ∈ F, (baseDensityValues c (y t) a x).coords ∈ S ∧
          ‖(baseDensityRates c (y t) a x).entry‖ ≤ M ∧
          ∀ j k, ‖partialD (partialD (rimShell_backgroundWeight c (y t) a) j) k x‖ ≤ W := by
  obtain ⟨ha,hq,hv⟩ := rimShell_stationary_family_readings B hy hC
  let P := E × Space3
  let O' := O ×ˢ (univ : Set Space3)
  let T := U ×ˢ F
  have hT : IsCompact T := hU.prod hF
  have hTO : T ⊆ O' := fun _ ht => ⟨hUO ht.1,mem_univ _⟩
  let a (p : P) := B.lift (y p.1)
  let H (p : P) := baseDensityValues c (y p.1) (a p) p.2
  let G (p : P) := baseDensityRates c (y p.1) (a p) p.2
  let w (p : P) := rimShell_backgroundWeight c (y p.1) (a p) p.2
  have hMetric (i j : Axis) : ContDiffOn ℝ ∞ (fun p => (H p).metric i j) O' :=
    ((contDiffOn_const.add (ha (false,none))).mul contDiffOn_const).add
      (contDiffOn_const.mul (hq (tt i j)))
  have hMom (i j : Axis) : ContDiffOn ℝ ∞ (fun p => (G p).momentum i j) O' := by
    let h (k l : Axis) := rimShell_joint_partial hO (ha (false,some l)) k
    have hEq (p : P) : (G p).momentum i j = spatialMomentum c (y p.1) (a p) p.2 i j := by
      change (Energy.data (y p.1)).momentum c (Energy.potentials (a p)) p.2 i j = _
      rw [Energy.momentum_data]
    simp_rw [hEq]
    exact (((hv (tt i j)).div_const c.kappa |>.add (h j i)).add (h i j)).sub
      ((contDiffOn_const (c := 2/3 * kr i j)).mul
        (ContDiffOn.sum (s := Finset.univ) fun k _ => h k k))
  have hPos (p : P) (hp : p ∈ O') : (H p).metric.PosDef :=
    ((B.constrained _ (hy p.1 hp.1).1 (hy p.1 hp.1).2).1.margins p.2).1
  have hH : ContinuousOn (fun p => (H p).coords) O' :=
    (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => (hMetric i j).continuousOn).prodMk
      ((ha (true,none)).continuousOn.prodMk (continuousOn_pi.mpr fun j => (ha (true,some j)).continuousOn))
  have hG : ContinuousOn (fun p => (G p).entry) O' := by
    apply continuousOn_pi.mpr
    rintro (⟨k,i,j⟩ | ⟨i,j⟩ | _ | i | i | ⟨i,j⟩)
    · exact (rimShell_joint_partial hO (hMetric i j) k).continuousOn
    · exact (hMom i j).continuousOn
    · exact (hv sc).continuousOn
    · exact (rimShell_joint_partial hO (hq sc) i).continuousOn
    · exact (rimShell_joint_partial hO (ha (true,none)) i).continuousOn
    · exact (rimShell_joint_partial hO (ha (true,some j)) i).continuousOn
  have hW : ContDiffOn ℝ ∞ w O' :=
    (contDiffOn_const.add (ha (true,none))).div
      (((hMetric 0 0).sqrt fun p hp => (hPos p hp).diag_pos.ne').pow 3)
      (fun p hp => pow_ne_zero _ (Real.sqrt_ne_zero'.mpr (hPos p hp).diag_pos))
  have hW₂ (j k : Axis) : ContinuousOn
      (fun p : P => partialD (partialD (fun x => w (p.1,x)) j) k p.2) O' :=
    (rimShell_joint_partial hO (rimShell_joint_partial hO hW j) k).continuousOn
  classical
  obtain ⟨M,hM⟩ := hT.exists_bound_of_continuousOn (hG.mono hTO)
  have hWbound (i : Axis × Axis) : ∃ C ≥ (0:ℝ), ∀ p ∈ T,
      ‖partialD (partialD (fun x => w (p.1,x)) i.1) i.2 p.2‖ ≤ C := by
    obtain ⟨C,hC⟩ := hT.exists_bound_of_continuousOn ((hW₂ i.1 i.2).mono hTO)
    exact ⟨max 0 C,le_max_left _ _,fun p hp => (hC p hp).trans (le_max_right _ _)⟩
  choose C hC hBound using hWbound
  refine ⟨(fun p => (H p).coords) '' T,max 0 M,∑ i, C i,
    hT.image_of_continuousOn (hH.mono hTO),le_max_left _ _,
    Finset.sum_nonneg fun i _ => hC i,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (hPos p (hTO hp)).det_pos
  · intro t ht
    dsimp only
    constructor
    · rw [← contDiffOn_univ]
      apply (hW.of_le (by simp : (3 : WithTop ℕ∞) ≤ ∞)).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn
      exact fun _ _ => ⟨hUO ht,mem_univ _⟩
    · intro x hx
      exact ⟨⟨(t,x),⟨ht,hx⟩,rfl⟩,(hM (t,x) ⟨ht,hx⟩).trans (le_max_right _ _),
        fun j k => (hBound (j,k) (t,x) ⟨ht,hx⟩).trans
          (Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ (j,k)))⟩

end QG.Scalar.Measurements.Stations
