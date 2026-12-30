import QG.Scalar.Measurements.Survey.Rim.PilotRimShellCompact
import QG.Scalar.Measurements.Survey.Rim.PilotRimShellMomentumMixed

/-! Recover the mixed momentum coefficient from the actual stationary action. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical QG.Canonical.BH.RegularFlow
open Matrix Filter Set MeasureTheory Metric
open scoped Topology

open private momentumRates quadraticRate from QG.Scalar.Geometry.Dirichlet.TensorMomentum
open private conformal_momentum_density from QG.Scalar.Measurements.Survey.Rim.PilotRimShellMomentum
open private momentum_cross_conformal symmetricShiftRate from
  QG.Scalar.Measurements.Survey.Rim.PilotRimShellMomentumMixed
open private graph_action_analyticAt realizeAux_line from QG.Scalar.Geometry.Dirichlet.ReducedSlope
open private fieldValues_continuous fieldValues_close rateEntry_near_flat ratePair_integrable from QG.Scalar.Geometry.Dirichlet.FieldFinite

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 3200000

private theorem momentum_free_affine (c : Constants) {y : Amp} (hy : X 2 y)
    (q : TT) (b : Aux) (s : ℝ) (x : Space3) :
    let v := energyData c ((0,0),(q,0))
    let M := c.kappa⁻¹ • tensorAt q x
    baseDensityValues c (y+s • v) b x = baseDensityValues c y b x ∧
    baseDensityRates c (y+s • v) b x = (baseDensityRates c y b x).shiftBy (momentumRates M) s := by
  intro v M
  let z := Energy.data (y+s • v)
  have hz : z = { Energy.data y with p := fun i j => (Energy.data y).p i j + s • (q.val i j : Function3) } := by
    change Energy.data (y+s • energyData c ((0,0),(q,0))) = _
    rw [freeData_affine hy]
    simp [fields]
  have hm : z.metric c (Energy.potentials b) = (Energy.data y).metric c (Energy.potentials b) := by
    rw [hz]
    rfl
  have hp : z.momentum c (Energy.potentials b) x =
      (Energy.data y).momentum c (Energy.potentials b) x + s • M := by
    ext i j
    rw [hz]
    simp only [Fields.momentum,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      M,tensorAt,Pi.add_apply,Pi.smul_apply]
    ring
  constructor
  · change densityValues c z _ _ _ = _
    simp only [baseDensityValues,densityValues,hm]
  · change densityRates c z _ _ _ = _
    simp only [baseDensityRates,densityRates,DensityRates.shiftBy,momentumRates,hm,hp]
    rw [hz]
    simp

/-- On the literal conformal slice with zero background momentum and shift,
the mixed action Hessian in the TT momentum and auxiliary directions is
the spatial pairing with the two weighted vector derivatives. -/
theorem StationaryEnergy.rimShell_momentumMixedAction {c : Constants} :
    ∃ r > (0 : ℝ), ∀ (B : StationaryEnergy c) {y : Amp}
      (_hy : inBall B.radius y) (_hs : SmoothEnergy y) (q : TT)
      {K : Set Space3} (_hK : IsCompact K) (_hq : ∀ i j, tsupport (q.val i j : Function3) ⊆ K)
      (ψ : Function3) (_hψ : ∀ x, 0 < ψ x) (_hψS : ContDiff ℝ 2 ψ),
      xNorm 2 y + ‖B.w (coordinates 2 y)‖ < r →
      (∀ x, spatialMetric c y (B.lift y) x = ψ x ^ 4 • (1 : Mat3)) →
      spatialMomentum c y (B.lift y) = 0 → (B.lift y).2.2 = 0 →
      ∀ b : TestAux, compactAux b →
      let p := coordinates 2 y
      let v := coordinates 2 (energyData c ((0,0),(q,0)))
      let M := fun x => c.kappa⁻¹ • tensorAt q x
      let E := fun x => densityRatesDirection (testAux b) x
      fderiv ℝ (fderiv ℝ B.A) (p,B.w p) (v,0) (0,includeAux 2 b) =
        ∫ x, (1+(B.lift y).2.1 x) * (2*c.gamma*ψ x^2) * dot3 (E x).momentum (M x) +
          ψ x^4 * dot3 (symmetricShiftRate (E x)) (M x) := by
  obtain ⟨C,hC,hClose⟩ := fieldValues_close c
  obtain ⟨δ,hδ,L,hCoeff⟩ := rateEntry_near_flat c
  refine ⟨δ/C,div_pos hδ hC,?_⟩
  intro B y hy hs q K hK hq ψ hψ hψS hsize hmetric hMomentum hShift b hb p v M E
  let a := B.lift y
  let w := B.w p
  let U := includeAux 2 b
  let V := energyData c ((0,0),(q,0))
  let β := testAux b
  let μ (t : ℝ) (x : Space3) := ψ x^4+t*β.1.1 x
  let n (t : ℝ) (x : Space3) := 1+a.2.1 x+t*β.2.1 x
  let h (x : Space3) := baseDensityValues c y a x
  let d (x : Space3) := baseDensityRates c y a x
  let P (t : ℝ) (x : Space3) := n t x * (2*c.gamma*Real.sqrt (μ t x)) *
    dot3 (E x).momentum (M x) + μ t x * dot3 (symmetricShiftRate (E x)) (M x)
  let Q (t : ℝ) (x : Space3) := n t x * Real.sqrt (μ t x) *
    (∑ i, ∑ j, q.val i j x * q.val i j x) / 2
  let G (z : (ℝ × ℝ) × Space3) :=
    z.1.2 * (z.1.1 * P z.1.1 z.2) + z.1.2^2 * Q z.1.1 z.2
  have ha := (B.constrained y hy hs).1
  have hA (f : Function3) (hf : f ∈ auxFields a) (m : ℕ) : ContDiff ℝ m f := (ha.regular f hf).1 m
  have hV : SmoothEnergy V := CarrierLabels.smoothLabels c _
  have hY (s : ℝ) : SmoothEnergy (y+s • V) := fun m => x_add (hs m) (x_smul s (hV m))
  have hf (t : ℝ) : realizeAux (w+t • U) = a+t • β := by
    rw [realizeAux_line,realizeAux_test]
    rfl
  have hall (t s : ℝ) :
      xNorm 2 (y+s • V) + ‖w+t • U‖ ≤ xNorm 2 y + |s| * xNorm 2 V + ‖w+t • U‖ := by
    have hh := xNorm_add_le hy.1 (x_smul s (hV 2))
    rw [xNorm_smul s (hV 2)] at hh
    exact add_le_add hh le_rfl
  let R := min (δ/C) (2*B.radius)
  let f : ℝ × ℝ → ℝ := fun z => xNorm 2 y + |z.2| * xNorm 2 V + ‖w+z.1 • U‖
  have hfC : Continuous f := by dsimp only [f]; fun_prop
  have hf₀ : f 0 < R := by simpa [f,R] using lt_min hsize (B.graph_in_action y hy)
  obtain ⟨s₀,hs₀,hsBall⟩ := Metric.mem_nhds_iff.mp (hfC.continuousAt.eventually (gt_mem_nhds hf₀))
  have hSmall (t s : ℝ) (ht : |t| < s₀) (hs' : |s| < s₀) :
      xNorm 2 (y+s • V) + ‖w+t • U‖ < R := by
    have hts : (t,s) ∈ ball (0 : ℝ × ℝ) s₀ := by
      simpa only [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,sup_lt_iff] using And.intro ht hs'
    exact (hall t s).trans_lt (show f (t,s) < R from hsBall hts)
  have hSmall₀ (t : ℝ) (ht : |t| < s₀) : xNorm 2 y + ‖w+t • U‖ < R := by
    simpa using hSmall t 0 ht (by simpa using hs₀)
  have hRange (z : Amp) (p' : Auxiliary 2) (hz : SmoothEnergy z)
      (hp : xNorm 2 z + ‖p'‖ < R) (x : Space3) :
      0 < (baseDensityValues c z (realizeAux p') x).metric.det ∧
        ∀ i j, ‖rateEntry c (baseDensityValues c z (realizeAux p') x) i j‖ ≤ L := by
    let H := baseDensityValues c z (realizeAux p') x
    have hClose' : ‖H.coords - ((fun i j => kr i j),0,0)‖ < δ := by
      rw [show H = fieldValues c (coordinates 2 z,p') x from (fieldValues_eq_baseDensityValues c hz p' x).symm]
      exact (hClose z p' (hz 2) x).trans_lt (by
        rw [mul_comm]
        exact (lt_div_iff₀ hC).mp (hp.trans_le (min_le_left _ _)))
    have hRead : DensityValues.ofCoords H.coords = H := by cases H; rfl
    simpa only [hRead] using hCoeff H.coords hClose'
  have hBaseInt (t : ℝ) (ht : |t| < s₀) :
      Integrable (fun x => densityRatePair c (baseDensityValues c y (a+t • β) x)
        (baseDensityRates c y (a+t • β) x) (baseDensityRates c y (a+t • β) x)) := by
    rw [← hf]
    have hL₂ (i : RateIndex) : MemLp (fun x => (baseDensityRates c y (realizeAux (w+t • U)) x).entry i) 2 volume :=
      (memLp_congr_ae (fieldRate_ae c hs (w+t • U) i)).mp (Lp.memLp _)
    have hCont : Continuous (fun x => (baseDensityValues c y (realizeAux (w+t • U)) x).coords) := by
      simp_rw [← fieldValues_eq_baseDensityValues c hs (w+t • U)]
      exact fieldValues_continuous c _
    exact ratePair_integrable c hCont (fun x => (hRange y _ hs (hSmall₀ t ht) x).1)
      (fun x => (hRange y _ hs (hSmall₀ t ht) x).2) hL₂ hL₂
  have hH (t : ℝ) (x : Space3) :
      baseDensityValues c y (a+t • β) x = (h x).shiftBy (densityValuesDirection β x) t :=
    densityValues_affine c (Energy.data y) a β t x
  have hD (t : ℝ) (x : Space3) :
      baseDensityRates c y (a+t • β) x = (d x).shiftBy (E x) t := by
    apply densityRates_affine c (Energy.data y) a β t x
    · exact fun _ he => (hA _ he 1).differentiable_one x
    · exact fun _ he => ((hb _ he).2 1).differentiable_one x
    · exact fun i j => ((Energy.regularPoint_of_stationary ha hs).metric i j).differentiable (by norm_num) x
  have hHm (x : Space3) : (h x).metric = ψ x ^ 4 • (1 : Mat3) := by
    change (Energy.data y).metric c (Energy.potentials a) x = _
    rw [Energy.metric_data]
    exact hmetric x
  have hMetr (t : ℝ) (x : Space3) :
      ((h x).shiftBy (densityValuesDirection β x) t).metric = μ t x • (1 : Mat3) := by
    ext i j
    simp only [DensityValues.shiftBy,hHm,densityValuesDirection,Matrix.add_apply,Matrix.smul_apply,
      Matrix.of_apply,smul_eq_mul,Matrix.one_apply,kr,μ]
    split <;> ring
  have hμ (t : ℝ) (ht : |t| < s₀) (x : Space3) : 0 < μ t x := by
    have hh := (hRange y _ hs (hSmall₀ t ht) x).1
    rw [hf,hH,hMetr,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin] at hh
    exact (Odd.pow_pos_iff (by decide : Odd (3 : ℕ))).mp hh
  have hP₀ (x : Space3) : (d x).momentum = 0 := by
    change (Energy.data y).momentum c (Energy.potentials a) x = 0
    rw [Energy.momentum_data,hMomentum,Pi.zero_apply]
  have hShift₀ (x : Space3) : (d x).shiftGrad = 0 := by
    funext i j
    change partialD (a.2.2 j) i x = 0
    rw [show a.2.2 = 0 from hShift,Pi.zero_apply,partialD_zero,Pi.zero_apply]
  have hG₀ (x : Space3) (k i j : Axis) :
      (d x).metricGrad k i j = partialD (fun x => ψ x^4) k x * kr i j := by
    change entryD ((Energy.data y).metric c (Energy.potentials a)) k i j x = _
    have hEq : (fun z => (Energy.data y).metric c (Energy.potentials a) z i j) =
        fun z => ψ z ^ 4 * kr i j := by
      funext z
      change (h z).metric i j = _
      simp [hHm, Matrix.one_apply, kr]
    rw [entryD,hEq,partialD]
    simpa only [_root_.smul_apply,smul_eq_mul,partialD,mul_comm] using
      congrArg (fun F : Space3 →L[ℝ] ℝ => F (axis k))
        ((((hψS.pow 4).differentiable (by norm_num) x).hasFDerivAt.mul_const (kr i j)).fderiv)
  have hN (t : ℝ) (x : Space3) : 1+((h x).shiftBy (densityValuesDirection β x) t).lapseCorrection = n t x := by
    change 1+((a.2.1 x)+t*β.2.1 x) = n t x
    exact (add_assoc _ _ _).symm
  have hL (t : ℝ) (ht : |t| < s₀) (x : Space3) :
      let H := (h x).shiftBy (densityValuesDirection β x) t
      let D := (d x).shiftBy (E x) t
      densityRatePair c H D (momentumRates (M x)) + densityRatePair c H (momentumRates (M x)) D =
        t*P t x := by
    intro H D
    have hTrace : (M x).trace = 0 := by simp [M,tensorAt_trace]
    have hg (k i j : Axis) :
        D.metricGrad k i j = (partialD (fun x => ψ x^4) k x+t*partialD β.1.1 k x)*kr i j := by
      simp only [D,DensityRates.shiftBy,hG₀,E,densityRatesDirection]
      ring
    have hp : D.momentum = t • (E x).momentum := by simp [D,DensityRates.shiftBy,hP₀]
    have hv : symmetricShiftRate D = t • symmetricShiftRate (E x) := by
      ext i j
      simp only [D,symmetricShiftRate,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
        DensityRates.shiftBy,hShift₀,Pi.zero_apply,zero_add]
      ring
    rw [momentum_cross_conformal c H D (M x) hTrace (hμ t ht x) (hMetr t x) hg,hp,hv,
      dot3_scale,dot3_scale]
    rw [show 1+H.lapseCorrection = n t x from hN t x]
    dsimp only [P]
    ring
  have hQ (t : ℝ) (ht : |t| < s₀) (x : Space3) :
      densityRatePair c ((h x).shiftBy (densityValuesDirection β x) t) (momentumRates (M x)) (momentumRates (M x)) = Q t x := by
    let φ := Real.sqrt (Real.sqrt (μ t x))
    have hφ : 0 < φ := Real.sqrt_pos.2 (Real.sqrt_pos.2 (hμ t ht x))
    have hφ₂ : φ^2 = Real.sqrt (μ t x) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hφ₄ : φ^4 = μ t x := by
      rw [show φ^4 = (φ^2)^2 by ring,hφ₂,Real.sq_sqrt (hμ t ht x).le]
    have hh := conformal_momentum_density c ((h x).shiftBy (densityValuesDirection β x) t) q x hφ (by rw [hφ₄]; exact hMetr t x)
    dsimp only at hh
    rw [hφ₂,hN] at hh
    change 2 * densityRatePair c _ (momentumRates (M x)) (momentumRates (M x)) = _ at hh
    dsimp only [Q]
    linarith only [hh]
  have hOff (t s : ℝ) (x : Space3) (hx : x ∉ K) : G ((t,s),x) = 0 := by
    have hq₀ (i j : Axis) : q.val i j x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hq i j h))
    simp [G,P,Q,M,tensorAt,dot3,hq₀]
  have hSmooth (t s : ℝ) (ht : |t| < s₀) (_ : |s| < s₀) (x : Space3) :
      ContDiffAt ℝ 2 G ((t,s),x) := by
    have hβ (f : Function3) (hf : f ∈ auxFields β) (m : ℕ) : ContDiff ℝ m f :=
      (hb f hf).2 m
    have hScalar : ContDiff ℝ 2 β.1.1 := hβ _ (auxiliarySlot_mem β (false,none)) 2
    have hLapse : ContDiff ℝ 2 β.2.1 := hβ _ (auxiliarySlot_mem β (true,none)) 2
    have hBaseLapse : ContDiff ℝ 2 a.2.1 := hA _ (auxiliarySlot_mem a (true,none)) 2
    have hW (i j : Axis) : ContDiff ℝ 2 (partialD (β.1.2 j) i) :=
      partialD_smooth (m := 2) (hβ _ (auxiliarySlot_mem β (false,some j)) 3) i
    have hS (i j : Axis) : ContDiff ℝ 2 (partialD (β.2.2 j) i) :=
      partialD_smooth (m := 2) (hβ _ (auxiliarySlot_mem β (true,some j)) 3) i
    have hqS (i j : Axis) : ContDiff ℝ 2 (q.val i j : Function3) := (q.val i j).smooth 2
    let z₀ : (ℝ × ℝ) × Space3 := ((t,s),x)
    have hT : ContDiffAt ℝ 2 (fun z : (ℝ × ℝ) × Space3 => z.1.1) z₀ :=
      contDiffAt_fst.comp z₀ contDiffAt_fst
    have hFree : ContDiffAt ℝ 2 (fun z : (ℝ × ℝ) × Space3 => z.1.2) z₀ :=
      contDiffAt_snd.comp z₀ contDiffAt_fst
    have hSpatial {f : Function3} (hf : ContDiff ℝ 2 f) :
        ContDiffAt ℝ 2 (fun z : (ℝ × ℝ) × Space3 => f z.2) z₀ :=
      hf.contDiffAt.comp z₀ contDiffAt_snd
    have hμS : ContDiffAt ℝ 2 (fun z : (ℝ × ℝ) × Space3 => μ z.1.1 z.2) z₀ :=
      (hSpatial (hψS.pow 4)).add (hT.mul (hSpatial hScalar))
    have hRoot := hμS.sqrt (hμ t ht x).ne'
    have hNS : ContDiffAt ℝ 2 (fun z : (ℝ × ℝ) × Space3 => n z.1.1 z.2) z₀ :=
      (contDiffAt_const.add (hSpatial hBaseLapse)).add (hT.mul (hSpatial hLapse))
    have hPI (i j : Axis) : ContDiff ℝ 2 (fun x => (E x).momentum i j) := by
      simp only [E,densityRatesDirection,Matrix.of_apply,longitudinal,divergence]
      exact ((hW i j).add (hW j i)).sub (contDiff_const.mul (ContDiff.sum fun k _ => hW k k))
    have hSI (i j : Axis) : ContDiff ℝ 2 (fun x => symmetricShiftRate (E x) i j) :=
      (hS i j).add (hS j i)
    have hMI (i j : Axis) : ContDiff ℝ 2 (fun x => M x i j) :=
      (hqS i j).const_smul c.kappa⁻¹
    have hDot₁ : ContDiffAt ℝ 2 (fun z : (ℝ × ℝ) × Space3 => dot3 (E z.2).momentum (M z.2)) z₀ := by
      simp only [dot3]
      exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (hSpatial (hPI i j)).mul (hSpatial (hMI i j))
    have hDot₂ : ContDiffAt ℝ 2 (fun z : (ℝ × ℝ) × Space3 => dot3 (symmetricShiftRate (E z.2)) (M z.2)) z₀ := by
      simp only [dot3]
      exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (hSpatial (hSI i j)).mul (hSpatial (hMI i j))
    have hPS : ContDiffAt ℝ 2 (fun z : (ℝ × ℝ) × Space3 => P z.1.1 z.2) z₀ :=
      ((hNS.mul (contDiffAt_const.mul hRoot)).mul hDot₁).add (hμS.mul hDot₂)
    have hSq : ContDiff ℝ 2 (fun x => ∑ i, ∑ j, q.val i j x * q.val i j x) :=
      ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hqS i j).mul (hqS i j)
    have hQS : ContDiffAt ℝ 2 (fun z : (ℝ × ℝ) × Space3 => Q z.1.1 z.2) z₀ :=
      ((hNS.mul hRoot).mul (hSpatial hSq)).div_const 2
    exact (hFree.mul (hT.mul hPS)).add ((hFree.pow 2).mul hQS)
  have hIntegral (t s : ℝ) (ht : |t| < s₀) (hss : |s| < s₀) :
      B.A (((p,w) : FieldInput)+t • ((0,U) : FieldInput)+s • ((v,0) : FieldInput)) =
        B.A (((p,w) : FieldInput)+t • ((0,U) : FieldInput)) + ∫ x, G ((t,s),x) := by
    have hp : ((p,w) : FieldInput)+t • ((0,U) : FieldInput)+s • ((v,0) : FieldInput) =
        (coordinates 2 (y+s • V),w+t • U) := by
      ext : 1
      · rw [coordinates_add hy.1 (x_smul s (hV 2)),coordinates_smul s (hV 2)]
        simp [p,v,V]
      · simp
    have hp₀ : ((p,w) : FieldInput)+t • ((0,U) : FieldInput) = (coordinates 2 y,w+t • U) := by
      simp [p]
    rw [hp,hp₀,B.action_integral _ _ (hY s) ((hSmall t s ht hss).trans_le (min_le_right ..)),
      B.action_integral _ _ hs ((hSmall₀ t ht).trans_le (min_le_right ..)),hf]
    have hi : Integrable (fun x => G ((t,s),x)) := by
      have hc : Continuous (fun x => G ((t,s),x)) := continuous_iff_continuousAt.mpr fun x =>
        (hSmooth t s ht hss x).continuousAt.comp
          (show ContinuousAt (fun x : Space3 => ((t,s),x)) x from continuous_const.prodMk continuous_id |>.continuousAt)
      exact hc.integrable_of_hasCompactSupport
        (hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx => by_contra (fun h => hx (hOff t s x h))) hK.isClosed))
    rw [← integral_add (hBaseInt t ht) hi]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    obtain ⟨hVal,hRate⟩ := momentum_free_affine c hy.1 q (a+t • β) s x
    change baseDensityValues c (y+s • V) (a+t • β) x = _ at hVal
    change baseDensityRates c (y+s • V) (a+t • β) x =
      (baseDensityRates c y (a+t • β) x).shiftBy (momentumRates (M x)) s at hRate
    dsimp only []
    rw [hVal,hRate,quadraticRate,hH,hD,hL t ht,hQ t ht]
    dsimp only [G]
    ring
  have hess := rimShell_compactHessian (graph_action_analyticAt B hy) hK hOff hs₀ hSmooth hIntegral
  have hsym := ((graph_action_analyticAt B hy).contDiffAt : ContDiffAt ℝ 2 B.A (p,w))
    |>.isSymmSndFDerivAt (by norm_num) (v,0) (0,U)
  change fderiv ℝ (fderiv ℝ B.A) (p,w) (v,0) (0,U) = _
  rw [hsym,hess]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have h0 : |(0 : ℝ)| < s₀ := by simpa using hs₀
  have hS (t : ℝ) (ht : |t| < s₀) :
      fderiv ℝ G ((t,0),x) ((0,1),0) = t * P t x := by
    have hD := (((hasDerivAt_id' (0 : ℝ)).mul_const (t*P t x)).add
      (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (Q t x)))
    have hLine : HasDerivAt (fun s : ℝ => (((t,s),x) : (ℝ × ℝ) × Space3)) ((0,1),0) 0 :=
      ((hasDerivAt_const 0 t).prodMk (hasDerivAt_id' 0)).prodMk (hasDerivAt_const 0 x)
    have hInner := ((hSmooth t 0 ht h0 x).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hLine
    change HasDerivAt (fun s : ℝ => s*(t*P t x)+s^2*Q t x) _ 0 at hInner
    norm_num [Pi.add_apply,Pi.pow_apply] at hD
    exact hInner.unique hD
  have hLine : HasDerivAt (fun t : ℝ => (((t,0),x) : (ℝ × ℝ) × Space3)) ((1,0),0) 0 :=
    ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 0)).prodMk (hasDerivAt_const 0 x)
  have hFD := ((hSmooth 0 0 h0 h0 x).fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hDD := (ContinuousLinearMap.apply ℝ ℝ (((0,1),0) : (ℝ × ℝ) × Space3)).hasFDerivAt.comp_hasDerivAt 0
    (hFD.hasFDerivAt.comp_hasDerivAt 0 hLine)
  have hGerm : (fun t => fderiv ℝ G ((t,0),x) ((0,1),0)) =ᶠ[𝓝 0] fun t => t*P t x := by
    have hN := ((continuous_abs : Continuous (fun t : ℝ => |t|)).continuousAt (x := 0)).eventually (gt_mem_nhds h0)
    exact hN.mono fun t ht => hS t ht
  have hN₀ := ((continuous_abs : Continuous (fun t : ℝ => |t|)).continuousAt (x := 0)).eventually (gt_mem_nhds h0)
  have hPoint := rimShell_momentumMixedDensity c (h x) (d x) q x β (hψ x) (hHm x) (hP₀ x)
    (hShift₀ x) (hG₀ x)
  have hPD := hPoint.congr_of_eventuallyEq (hN₀.mono fun t ht => (hL t ht x).symm)
  exact (hDD.congr_of_eventuallyEq hGerm.symm).unique hPD


end QG.Scalar.Geometry.Dirichlet
