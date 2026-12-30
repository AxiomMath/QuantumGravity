import QG.Scalar.Measurements.Survey.Rim.PilotRimShellCompact
import QG.Scalar.Measurements.Survey.Rim.PilotRimShellMomentumAction

/-! The configuration blocks of the actual action Hessian on compact TT tests. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical QG.Canonical.BH.RegularFlow
open Filter Matrix MeasureTheory Set Metric
open scoped Topology

open private graph_action_analyticAt realizeAux_line from QG.Scalar.Geometry.Dirichlet.ReducedSlope
open private fieldValues_continuous fieldValues_close rateEntry_near_flat ratePair_integrable
  from QG.Scalar.Geometry.Dirichlet.FieldFinite
open private partialD_affine from QG.Scalar.Geometry.Dirichlet.PerturbAffine

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2800000

private def configurationValue (c : Constants) (q : TT) (x : Space3) : DensityValues :=
  ⟨c.kappa • tensorAt q x, 0, 0⟩

private def configurationRate (c : Constants) (q : TT) (x : Space3) : DensityRates :=
  ⟨fun k i j => c.kappa * partialD (q.val i j) k x, 0, 0, 0, 0, 0⟩

private theorem configuration_affine (c : Constants) {y : Amp} (hy : X 2 y)
    (q : TT) (a : Aux) (s : ℝ) (x : Space3)
    (hm : ∀ i j, DifferentiableAt ℝ (fun x => (baseDensityValues c y a x).metric i j) x) :
    let v := energyData c ((q,0),(0,0))
    baseDensityValues c (y+s • v) a x =
      (baseDensityValues c y a x).shiftBy (configurationValue c q x) s ∧
    baseDensityRates c (y+s • v) a x =
      (baseDensityRates c y a x).shiftBy (configurationRate c q x) s := by
  intro v
  let z := Energy.data (y+s • v)
  let z₀ := Energy.data y
  have hz : z = { z₀ with q := fun i j => z₀.q i j + s • (q.val i j : Function3) } := by
    change Energy.data (y+s • energyData c ((q,0),(0,0))) = _
    rw [freeData_affine hy]
    simp [z₀, fields]
  have he (i j : Axis) :
      (fun x => z.metric c (Energy.potentials a) x i j) =
      (fun x => (baseDensityValues c y a x).metric i j) + s • (c.kappa • ⇑(q.val i j)) := by
    funext x
    rw [hz]
    simp only [baseDensityValues, densityValues, Fields.metric, Matrix.of_apply, z₀, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · change densityValues c z (Energy.potentials a) (Energy.multipliers a) x = _
    unfold densityValues DensityValues.shiftBy
    congr 1
    · ext i j
      rw [congrFun (he i j) x]
      simp only [configurationValue,tensorAt,Matrix.add_apply,Matrix.smul_apply,Matrix.of_apply,
        Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    · simp [configurationValue, baseDensityValues, densityValues]
    · simp [configurationValue, baseDensityValues, densityValues]
  · change densityRates c z (Energy.potentials a) (Energy.multipliers a) x = _
    unfold densityRates DensityRates.shiftBy
    congr 1
    · funext k i j
      rw [entryD, he, partialD_affine (hm i j) ((SchwartzMap.differentiableAt _).const_smul _) s k]
      rw [show partialD (c.kappa • ⇑(q.val i j)) k x = c.kappa * partialD (q.val i j) k x
        from congrFun (partialD_scale _ _ _) x]
      rfl
    · simp [hz, z₀, configurationRate, baseDensityRates, densityRates, Fields.momentum]
    · simp [hz, z₀, configurationRate, baseDensityRates, densityRates]
    · simp [hz, z₀, configurationRate, baseDensityRates, densityRates]
    · simp [configurationRate, baseDensityRates, densityRates]
    · simp [configurationRate, baseDensityRates, densityRates]

private theorem values_shift_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H J : E → DensityValues} {t : E → ℝ} {p : E} {n : WithTop ℕ∞}
    (hH : DensityValuesSmoothAt H n p) (hJ : DensityValuesSmoothAt J n p)
    (ht : ContDiffAt ℝ n t p) :
    DensityValuesSmoothAt (fun x => (H x).shiftBy (J x) (t x)) n p := by
  constructor
  · intro i j
    exact (hH.metric i j).add (ht.mul (hJ.metric i j))
  · exact hH.lapse.add (ht.mul hJ.lapse)
  · intro i
    exact (hH.shift i).add (ht.mul (hJ.shift i))

private theorem rates_shift_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D R : E → DensityRates} {t : E → ℝ} {p : E} {n : WithTop ℕ∞}
    (hD : DensityRatesSmoothAt D n p) (hR : DensityRatesSmoothAt R n p)
    (ht : ContDiffAt ℝ n t p) :
    DensityRatesSmoothAt (fun x => (D x).shiftBy (R x) (t x)) n p := by
  constructor
  · intro k i j
    exact (hD.metric k i j).add (ht.mul (hR.metric k i j))
  · intro i j
    exact (hD.momentum i j).add (ht.mul (hR.momentum i j))
  · exact hD.scalarMomentum.add (ht.mul hR.scalarMomentum)
  · intro i
    exact (hD.scalarGrad i).add (ht.mul (hR.scalarGrad i))
  · intro i
    exact (hD.lapse i).add (ht.mul (hR.lapse i))
  · intro i j
    exact (hD.shift i j).add (ht.mul (hR.shift i j))

private def configurationPlane (c : Constants) (y : Amp) (a : Aux) (q : TT) (b : Aux)
    (t u : ℝ) (x : Space3) : ℝ :=
  let H := ((baseDensityValues c y a x).shiftBy (densityValuesDirection b x) t).shiftBy
    (configurationValue c q x) u
  let D := ((baseDensityRates c y a x).shiftBy (densityRatesDirection b x) t).shiftBy
    (configurationRate c q x) u
  densityRatePair c H D D

private def configurationMetric (c : Constants) (y : Amp) (a : Aux) (q : TT) (b : Aux)
    (t u : ℝ) (x : Space3) : DensityValues :=
  ((baseDensityValues c y a x).shiftBy (densityValuesDirection b x) t).shiftBy
    (configurationValue c q x) u

private theorem configurationPlane_smooth {c : Constants} {y : Amp} {a β : Aux} {q : TT}
    (hs : SmoothEnergy y) (hStat : Energy.Stationary c y 0 a) (hβ₀ : QG.ScalarModel.variation β)
    {z₀ : (ℝ × ℝ) × Space3} {u : (ℝ × ℝ) × Space3 → ℝ}
    (hu : ContDiffAt ℝ 2 u z₀)
    (hDet : 0 < (configurationMetric c y a q β z₀.1.1 (u z₀) z₀.2).metric.det) :
    ContDiffAt ℝ 2 (fun z => configurationPlane c y a q β z.1.1 (u z) z.2) z₀ := by
  obtain ⟨hm₃,hP₃⟩ := component_smooth hs hStat 3
  have hA (f : Function3) (hf : f ∈ auxFields a) (m : ℕ) : ContDiff ℝ m f :=
    (hStat.regular f hf).1 m
  have hβ (f : Function3) (hf : f ∈ auxFields β) (m : ℕ) : ContDiff ℝ m f := (hβ₀ f hf).2 m
  have hT : ContDiffAt ℝ 2 (fun z : (ℝ × ℝ) × Space3 => z.1.1) z₀ :=
    contDiffAt_fst.comp z₀ contDiffAt_fst
  have hSp {g : Function3} (hg : ContDiff ℝ 2 g) :
      ContDiffAt ℝ 2 (fun z : (ℝ × ℝ) × Space3 => g z.2) z₀ :=
    hg.contDiffAt.comp z₀ contDiffAt_snd
  have hH₀ : DensityValuesSmoothAt (fun z : (ℝ × ℝ) × Space3 => baseDensityValues c y a z.2) 2 z₀ :=
    ⟨fun i j => hSp ((hm₃ i j).of_le (by norm_num)),
      hSp (hA _ (auxiliarySlot_mem a (true,none)) 2),
      fun i => hSp (hA _ (auxiliarySlot_mem a (true,some i)) 2)⟩
  have hD₀ : DensityRatesSmoothAt (fun z : (ℝ × ℝ) × Space3 => baseDensityRates c y a z.2) 2 z₀ :=
    ⟨fun k i j => hSp (partialD_smooth (hm₃ i j) k),
      fun i j => hSp ((hP₃ i j).of_le (by norm_num)),
      hSp (velocity_smooth_order hs sc 2),
      fun i => hSp (partialD_smooth (position_smooth_order hs sc 3) i),
      fun i => hSp (partialD_smooth (hA _ (auxiliarySlot_mem a (true,none)) 3) i),
      fun i j => hSp (partialD_smooth (hA _ (auxiliarySlot_mem a (true,some j)) 3) i)⟩
  have hHβ : DensityValuesSmoothAt (fun z : (ℝ × ℝ) × Space3 => densityValuesDirection β z.2) 2 z₀ :=
    ⟨fun i j => hSp ((hβ _ (auxiliarySlot_mem β (false,none)) 2).mul contDiff_const),
      hSp (hβ _ (auxiliarySlot_mem β (true,none)) 2),
      fun i => hSp (hβ _ (auxiliarySlot_mem β (true,some i)) 2)⟩
  have hLong (i j : Axis) : ContDiff ℝ 2 (longitudinal β.1.2 i j) := by
    let h (k l : Axis) := partialD_smooth (m := 2) (hβ _ (auxiliarySlot_mem β (false,some l)) 3) k
    exact ((h i j).add (h j i)).sub (contDiff_const.mul (ContDiff.sum fun k _ => h k k))
  have hDβ : DensityRatesSmoothAt (fun z : (ℝ × ℝ) × Space3 => densityRatesDirection β z.2) 2 z₀ :=
    ⟨fun k i j => hSp ((partialD_smooth (hβ _ (auxiliarySlot_mem β (false,none)) 3) k).mul contDiff_const),
      fun i j => hSp (hLong i j), contDiffAt_const, fun _ => contDiffAt_const,
      fun i => hSp (partialD_smooth (hβ _ (auxiliarySlot_mem β (true,none)) 3) i),
      fun i j => hSp (partialD_smooth (hβ _ (auxiliarySlot_mem β (true,some j)) 3) i)⟩
  have hHq : DensityValuesSmoothAt (fun z : (ℝ × ℝ) × Space3 => configurationValue c q z.2) 2 z₀ :=
    ⟨fun i j => hSp (contDiff_const.mul ((q.val i j).smooth 2)),
      contDiffAt_const,fun _ => contDiffAt_const⟩
  have hDq : DensityRatesSmoothAt (fun z : (ℝ × ℝ) × Space3 => configurationRate c q z.2) 2 z₀ :=
    ⟨fun k i j => hSp (contDiff_const.mul (partialD_smooth ((q.val i j).smooth 3) k)),
      fun _ _ => contDiffAt_const, contDiffAt_const, fun _ => contDiffAt_const,
      fun _ => contDiffAt_const, fun _ _ => contDiffAt_const⟩
  have he := rates_shift_smooth (rates_shift_smooth hD₀ hDβ hT) hDq hu
  exact densityRatePair_smooth c (values_shift_smooth (values_shift_smooth hH₀ hHβ hT) hHq hu)
    he he hDet

private theorem configurationDifference_smooth {c : Constants} {y : Amp} {a β : Aux} {q : TT}
    (hs : SmoothEnergy y) (hStat : Energy.Stationary c y 0 a) (hβ : QG.ScalarModel.variation β)
    (l t s : ℝ) (x : Space3)
    (hDet₁ : 0 < (configurationMetric c y a q β t (l*t+s) x).metric.det)
    (hDet₂ : 0 < (configurationMetric c y a q β t (l*t) x).metric.det) :
    ContDiffAt ℝ 2 (fun z : (ℝ × ℝ) × Space3 =>
      configurationPlane c y a q β z.1.1 (l*z.1.1+z.1.2) z.2 -
      configurationPlane c y a q β z.1.1 (l*z.1.1) z.2) ((t,s),x) := by
  have hT : ContDiffAt ℝ 2 (fun z : (ℝ × ℝ) × Space3 => z.1.1) ((t,s),x) :=
    contDiffAt_fst.comp ((t,s),x) contDiffAt_fst
  have hS : ContDiffAt ℝ 2 (fun z : (ℝ × ℝ) × Space3 => z.1.2) ((t,s),x) :=
    contDiffAt_snd.comp ((t,s),x) contDiffAt_fst
  have h₀ : ContDiffAt ℝ 2 (fun z : (ℝ × ℝ) × Space3 => l*z.1.1) ((t,s),x) :=
    contDiffAt_const.mul hT
  refine ContDiffAt.sub ?_ ?_
  · exact @configurationPlane_smooth c y a β q hs hStat hβ ((t,s),x)
      (fun z => l*z.1.1+z.1.2) (h₀.add hS) hDet₁
  · exact @configurationPlane_smooth c y a β q hs hStat hβ ((t,s),x)
      (fun z => l*z.1.1) h₀ hDet₂

/-- The compact configuration increment of the first-order ADM density
gives the mixed configuration and auxiliary block or the fixed-auxiliary
configuration diagonal of the action. -/
theorem StationaryEnergy.rimShell_configurationAction {c : Constants} :
    ∃ r > (0 : ℝ), ∀ (B : StationaryEnergy c) {y : Amp}
      (_hy : inBall B.radius y) (_hs : SmoothEnergy y) (q : TT)
      {K : Set Space3} (_hK : IsCompact K) (_hq : ∀ i j, tsupport (q.val i j : Function3) ⊆ K)
      (b : TestAux) (_hb : compactAux b) (l : ℝ),
      xNorm 2 y + ‖B.w (coordinates 2 y)‖ < r →
      let p := coordinates 2 y
      let v := coordinates 2 (energyData c ((q,0),(0,0)))
      let F := configurationPlane c y (B.lift y) q (testAux b)
      let G := fun z : (ℝ × ℝ) × Space3 =>
        F z.1.1 (l*z.1.1+z.1.2) z.2 - F z.1.1 (l*z.1.1) z.2
      fderiv ℝ (fderiv ℝ B.A) (p,B.w p) (l • v,includeAux 2 b) (v,0) =
        ∫ x, fderiv ℝ (fderiv ℝ G) ((0,0),x) ((1,0),0) ((0,1),0) := by
  obtain ⟨C,hC,hClose⟩ := fieldValues_close c
  obtain ⟨δ,hδ,L,hCoeff⟩ := rateEntry_near_flat c
  refine ⟨δ/C,div_pos hδ hC,?_⟩
  intro B y hy hs q K hK hq b hb l hsize p v F G
  let a := B.lift y
  let β := testAux b
  let U := includeAux 2 b
  let w := B.w p
  let V := energyData c ((q,0),(0,0))
  let H := configurationMetric c y a q β
  let D (t u : ℝ) (x : Space3) :=
    ((baseDensityRates c y a x).shiftBy (densityRatesDirection β x) t).shiftBy
      (configurationRate c q x) u
  have hStat := (B.constrained y hy hs).1
  have hA (f : Function3) (hf : f ∈ auxFields a) (m : ℕ) : ContDiff ℝ m f := (hStat.regular f hf).1 m
  have hβ (f : Function3) (hf : f ∈ auxFields β) (m : ℕ) : ContDiff ℝ m f := (hb f hf).2 m
  have hV : SmoothEnergy V := CarrierLabels.smoothLabels c _
  have hY (u : ℝ) : SmoothEnergy (y+u • V) := fun m => x_add (hs m) (x_smul u (hV m))
  have hReal (t : ℝ) : realizeAux (w+t • U) = a+t • β := by
    rw [realizeAux_line,realizeAux_test]
    rfl
  obtain ⟨hm₃,_⟩ := component_smooth hs hStat 3
  have hMetric (t : ℝ) (x : Space3) (i j : Axis) :
      DifferentiableAt ℝ (fun z => (baseDensityValues c y (a+t • β) z).metric i j) x := by
    have he (z : Space3) : (baseDensityValues c y (a+t • β) z).metric i j =
        (baseDensityValues c y a z).metric i j + t * (β.1.1 z * kr i j) :=
      congrArg (fun J : DensityValues => J.metric i j) (densityValues_affine c (Energy.data y) a β t z)
    simp_rw [he]
    exact ((hm₃ i j).differentiable (by norm_num) x).add
      ((((hβ _ (auxiliarySlot_mem β (false,none)) 1).differentiable_one x).mul_const _).const_mul _)
  have hVal (t u : ℝ) (x : Space3) :
      baseDensityValues c (y+u • V) (a+t • β) x = H t u x := by
    rw [(configuration_affine c hy.1 q (a+t • β) u x (hMetric t x)).1]
    exact congrArg (fun J => J.shiftBy (configurationValue c q x) u)
      (densityValues_affine c (Energy.data y) a β t x)
  have hRate (t u : ℝ) (x : Space3) :
      baseDensityRates c (y+u • V) (a+t • β) x = D t u x := by
    rw [(configuration_affine c hy.1 q (a+t • β) u x (hMetric t x)).2]
    exact congrArg (fun J => J.shiftBy (configurationRate c q x) u)
      (densityRates_affine c (Energy.data y) a β t x
        (fun f hf => (hA f hf 1).differentiable_one x)
        (fun f hf => (hβ f hf 1).differentiable_one x)
        (fun i j => (hm₃ i j).differentiable (by norm_num) x))
  let R := min (δ/C) (2*B.radius)
  let f : ℝ × ℝ → ℝ := fun z => xNorm 2 y + |z.1| * xNorm 2 V + ‖w+z.2 • U‖
  have hfC : Continuous f := by dsimp only [f]; fun_prop
  have hf₀ : f (0,0) < R := by simpa [f,R] using lt_min hsize (B.graph_in_action y hy)
  let Fsize : ℝ × ℝ → ℝ := fun z => max (f (l*z.1+z.2,z.1)) (f (l*z.1,z.1))
  have hFS : Continuous Fsize := by dsimp only [Fsize]; fun_prop
  have hFS₀ : Fsize 0 < R := by simpa [Fsize] using hf₀
  obtain ⟨d,hd,hdBall⟩ := Metric.mem_nhds_iff.mp
    (hFS.continuousAt.eventually (gt_mem_nhds hFS₀))
  have hSmall (t s : ℝ) (ht : |t| < d) (hss : |s| < d) :
      xNorm 2 (y+(l*t+s) • V) + ‖w+t • U‖ < R ∧
      xNorm 2 (y+(l*t) • V) + ‖w+t • U‖ < R := by
    have hts : (t,s) ∈ ball (0 : ℝ × ℝ) d := by
      simpa only [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,sup_lt_iff] using
        And.intro ht hss
    have h₁ := max_lt_iff.mp (show Fsize (t,s) < R from hdBall hts)
    have hall (u : ℝ) : xNorm 2 (y+u • V) + ‖w+t • U‖ ≤ f (u,t) := by
      have hh := xNorm_add_le hy.1 (x_smul u (hV 2))
      rw [xNorm_smul u (hV 2)] at hh
      exact add_le_add hh le_rfl
    exact ⟨(hall _).trans_lt h₁.1,(hall _).trans_lt h₁.2⟩
  have hRep (t u : ℝ) (x : Space3) :
      fieldValues c (coordinates 2 (y+u • V),w+t • U) x = H t u x := by
    rw [fieldValues_eq_baseDensityValues c (hY u),hReal,hVal]
  have hRange {t u : ℝ} (hsmall : xNorm 2 (y+u • V) + ‖w+t • U‖ < R) (x : Space3) :
      0 < (H t u x).metric.det ∧ ∀ i j, ‖rateEntry c (H t u x) i j‖ ≤ L := by
    have hClose' := hClose (y+u • V) (w+t • U) (hY u 2) x
    rw [hRep] at hClose'
    have hδ' : ‖(H t u x).coords - ((fun i j => kr i j),0,0)‖ < δ := by
      refine hClose'.trans_lt ?_
      rw [mul_comm]
      exact (lt_div_iff₀ hC).mp (hsmall.trans_le (min_le_left _ _))
    have hh : DensityValues.ofCoords (H t u x).coords = H t u x := by cases H t u x; rfl
    simpa only [hh] using hCoeff (H t u x).coords hδ'
  have hOff (t s : ℝ) (x : Space3) (hx : x ∉ K) : G ((t,s),x) = 0 := by
    have hq₀ (i j : Axis) : q.val i j x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hq i j h))
    have hqD (k i j : Axis) : partialD (q.val i j) k x = 0 := by
      rw [partialD, fderiv_of_notMem_tsupport ℝ (fun h => hx (hq i j h)), _root_.zero_apply]
    have hHq (u : ℝ) (J : DensityValues) : J.shiftBy (configurationValue c q x) u = J := by
      cases J
      have hv : c.kappa • tensorAt q x = 0 := by ext i j; simp [tensorAt,hq₀]
      simp [configurationValue,DensityValues.shiftBy,hv]
    have hDq (u : ℝ) (J : DensityRates) : J.shiftBy (configurationRate c q x) u = J := by
      cases J
      simp [configurationRate,DensityRates.shiftBy,hqD]
    simp only [G,F,configurationPlane,hHq,hDq,sub_self]
  have hSmooth (t s : ℝ) (ht : |t| < d) (hss : |s| < d) (x : Space3) :
      ContDiffAt ℝ 2 G ((t,s),x) := by
    have hDet₁ : 0 < (H t (l*t+s) x).metric.det :=
      (hRange (t := t) (u := l*t+s) (hSmall t s ht hss).1 x).1
    have hDet₂ : 0 < (H t (l*t) x).metric.det :=
      (hRange (t := t) (u := l*t) (hSmall t s ht hss).2 x).1
    exact configurationDifference_smooth (c := c) (a := a) (β := β) (q := q)
      hs hStat hb l t s x hDet₁ hDet₂
  have hInt {t u : ℝ} (hu : xNorm 2 (y+u • V) + ‖w+t • U‖ < R) : Integrable (F t u) := by
    have hc : Continuous (fun x => (H t u x).coords) := by
      simp_rw [← hRep t u]
      exact fieldValues_continuous c _
    have hL (i : RateIndex) : MemLp (fun x => (D t u x).entry i) 2 volume := by
      simp_rw [← hRate, ← hReal]
      exact (memLp_congr_ae (fieldRate_ae c (hY u) (w+t • U) i)).mp (Lp.memLp _)
    exact ratePair_integrable c hc (fun x => (hRange (t := t) (u := u) hu x).1)
      (fun x => (hRange (t := t) (u := u) hu x).2) hL hL
  have hLine (t s : ℝ) :
      ((p,w) : FieldInput)+t • ((l • v,U) : FieldInput)+s • ((v,0) : FieldInput) =
        (coordinates 2 (y+(l*t+s) • V),w+t • U) := by
    ext : 1
    · rw [coordinates_add hy.1 (x_smul (l*t+s) (hV 2)), coordinates_smul _ (hV 2)]
      simp [p,v,V,add_smul,smul_smul,mul_comm,add_assoc]
    · simp
  have hIntegral (t s : ℝ) (ht : |t| < d) (hss : |s| < d) :
      B.A (((p,w) : FieldInput)+t • ((l • v,U) : FieldInput)+s • ((v,0) : FieldInput)) =
        B.A (((p,w) : FieldInput)+t • ((l • v,U) : FieldInput)) + ∫ x, G ((t,s),x) := by
    have hLine₀ : ((p,w) : FieldInput)+t • ((l • v,U) : FieldInput) =
        (coordinates 2 (y+(l*t) • V),w+t • U) := by simpa using hLine t 0
    obtain ⟨h₁,h₂⟩ := hSmall t s ht hss
    rw [hLine,hLine₀,B.action_integral _ _ (hY _) (h₁.trans_le (min_le_right ..)),
      B.action_integral _ _ (hY _) (h₂.trans_le (min_le_right ..)),hReal]
    simp_rw [hVal,hRate]
    change (∫ x,F t (l*t+s) x) = (∫ x,F t (l*t) x) +
      ∫ x, F t (l*t+s) x - F t (l*t) x
    rw [integral_sub (hInt (t := t) (u := l*t+s) h₁) (hInt (t := t) (u := l*t) h₂)]
    ring
  exact rimShell_compactHessian (graph_action_analyticAt B hy) hK hOff hd hSmooth hIntegral


end QG.Scalar.Geometry.Dirichlet
