import QG.Canonical.Carrier
import QG.Canonical.EnergyLabels
import QG.Boson.LabelBounds

/-! Phase traces at both uses. Construct a single label and its smooth energy datum before
reading any component. -/

noncomputable section
open MeasureTheory
namespace QG.Canonical.CarrierLabels
open ScalarModel Boson Canonical
open Boson.Labels (sliceComponent)

theorem phaseBound (c : Constants) (m : ℕ) (k : Space3) :
    bracket k ^ m * Real.sqrt (c.hbar * ‖k‖) ≤ Real.sqrt c.hbar * labelWeight (m+1) k := by
  have hb : bracket k ≤ 1 + ‖k‖ := by
    unfold bracket
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [norm_nonneg k]
  have hn : Real.sqrt ‖k‖ ≤ 1 + ‖k‖ := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [norm_nonneg k]
  have hpow : bracket k ^ m ≤ (1 + ‖k‖) ^ m :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hb _
  have hextra : (1 : ℝ) ≤ 1 + ‖k‖ ^ (-3 / 4 : ℝ) := by
    exact le_add_of_nonneg_right (by positivity)
  unfold labelWeight
  rw [Real.sqrt_mul c.quantum.le, pow_succ, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact (mul_le_mul hpow hn (Real.sqrt_nonneg _) (by positivity)).trans
    (le_mul_of_one_le_right (by positivity) hextra)

theorem smoothLabels (c : Constants) (z : Label) : SmoothEnergy (energyData c z) := by
  have h := amplitude_valid c.quantum z
  intro m
  constructor
  · intro i
    have hu := ((weighted_amplitude_valid (m+1) c.quantum z).1 i).norm.const_mul
      (Real.sqrt c.hbar)
    refine hu.mono' ?_ (ae_of_all _ fun k => ?_)
    · have hb : Continuous (fun k : Space3 => bracket k ^ m) := by
        unfold bracket
        fun_prop
      have hs : Continuous (fun k : Space3 => Real.sqrt (c.hbar * ‖k‖)) := by fun_prop
      exact hb.aestronglyMeasurable.smul
        (hs.aestronglyMeasurable.smul (h.1 i).aestronglyMeasurable)
    · simp only [energyData, toEnergy, xWeight, weightedAmp, weightAmp, Pi.smul_apply,
        norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (show 0 ≤ bracket k ^ m from pow_nonneg (Real.sqrt_nonneg _) _),
        abs_of_nonneg (show 0 ≤ labelWeight (m+1) k from by
          unfold labelWeight
          positivity)]
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (phaseBound c m k) (norm_nonneg _)
  · filter_upwards [h.2] with k hk
    simpa only [Complex.coe_smul, energyData, toEnergy, xWeight, weightedAmp] using
      screen_smul (bracket k ^ m : ℝ)
        (screen_smul (Real.sqrt (c.hbar * ‖k‖) : ℝ) hk)

theorem phaseSlice {Q : ℝ} {F : Component → Periodic}
    (reg : ∀ i, SmoothPeriodic (F i)) (ttCond : DTT Q F)
    (h : ∀ i, Rapid (F i)) (t : ℝ) :
    ∃ z : Slice, ∀ i, (sliceComponent i z : Function3) = alongCarrier Q t (F i) := by
  choose v hv using fun i => (h i).trace (reg i) Q t
  have ht := physicalTT reg ttCond t
  let q : TensorTest := fun i j => v (tt i j)
  have hq : q ∈ transverseTraceless := by
    apply Submodule.subset_span
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      apply DFunLike.ext
      intro x
      exact congrFun ((hv (tt i j)).trans ((ht.1 i j).trans (hv (tt j i)).symm)) x
    · intro x
      simpa only [q, hv, Finset.sum_apply, Pi.zero_apply] using congrFun ht.2.1 x
    · intro j x
      simpa only [q, hv, Finset.sum_apply, Pi.zero_apply] using congrFun (ht.2.2 j) x
  refine ⟨(⟨q,hq⟩, v sc), ?_⟩
  rintro (⟨i,j⟩ | ⟨⟩)
  · exact hv (tt i j)
  · exact hv sc

theorem readLabel (c : Constants) (z : Label) (i : Component) :
    position (energyData c z) i = sliceComponent i z.1 ∧
    velocity (energyData c z) i = sliceComponent i z.2 := by
  have h := Energy.data_energyData c z
  rcases i with ⟨i,j⟩ | ⟨⟩
  · exact ⟨congrArg (fun d => d.q i j) h, congrArg (fun d => d.p i j) h⟩
  · exact ⟨congrArg Geometry.Fields.phi h, congrArg Geometry.Fields.pi h⟩

variable {Q S B δ : ℝ} {u v : CarrierData}

theorem tracedEnergy (c : Constants) (h : CarrierDecay u)
    (hq : DTT Q u.q) (hp : DTT Q u.p) (t : ℝ) :
    ∃ z : Label, SmoothEnergy (energyData c z) ∧ ∀ i,
      position (energyData c z) i = alongCarrier Q t (u.q i) ∧
      velocity (energyData c z) i = alongCarrier Q t (u.p i) := by
  obtain ⟨zq,hzq⟩ := phaseSlice (fun i => (u.regular i).1) hq (fun i => (h i).1) t
  obtain ⟨zp,hzp⟩ := phaseSlice (fun i => (u.regular i).2) hp (fun i => (h i).2) t
  let z : Label := (zq, zp)
  exact ⟨z, smoothLabels c z, fun i =>
    ⟨(readLabel c z i).1.trans (hzq i), (readLabel c z i).2.trans (hzp i)⟩⟩

theorem carrierEnergy (c : Constants) (h : CarrierInput S Q B u) (t : ℝ) :
    ∃ z : Label, SmoothEnergy (energyData c z) ∧ ∀ i,
      position (energyData c z) i = alongCarrier Q t (u.q i) ∧
      velocity (energyData c z) i = alongCarrier Q t (u.p i) :=
  tracedEnergy c h.2 h.1.2.2.1 h.1.2.2.2.1 t

theorem lowEnergy (c : Constants) (h : RestartInput S δ v) :
    ∃ z : Label, SmoothEnergy (energyData c z) ∧ ∀ i t,
      position (energyData c z) i = v.q i t ∧ velocity (energyData c z) i = v.p i t := by
  obtain ⟨z,hz,hread⟩ := tracedEnergy c h.2 h.1.1 h.1.2.1 0
  refine ⟨z,hz,fun i t => ?_⟩
  have hzero := hread i
  unfold alongCarrier at hzero
  simp only [zero_mul, add_zero] at hzero
  obtain ⟨hq,hp⟩ := h.1.2.2.1 i t
  exact ⟨hzero.1.trans hq.symm, hzero.2.trans hp.symm⟩

theorem initialDensity {c : Constants} {A : ℝ → Aux} {Z : ℝ → Development}
    (h : Canonical.solvesCarrier c Q u A Z) (t : ℝ) (x : Space3) :
    (Z t).2 (-1,x) = alongCarrier Q t (u.q sc) x ∧
    scalarPi (Z t) (-1,x) = alongCarrier Q t (u.p sc) x := by
  obtain ⟨y,_,hdata,hs,hd⟩ := h t
  obtain ⟨hg,hq,hπ,_⟩ := hd x
  refine ⟨hq.trans (congrFun (hdata sc).1 x), ?_⟩
  obtain ⟨hh,hn,_⟩ := hs.margins x
  unfold scalarPi
  rw [hπ, add_sub_cancel_right, hg, liftMetric, Energy.lapseOf_assemble _ _ _ hh hn,
    Energy.spatialBlock_assemble, (hdata sc).2]
  field_simp [hn.ne', (Real.sqrt_pos.mpr hh.det_pos).ne']

theorem restartFields {c : Constants} {t : ℝ} {Z Z' : ℝ → Development}
    (h : Canonical.CarrierEstimates c S Q B δ t u v Z Z') :
    ∃ z : Label, SmoothEnergy (energyData c z) ∧ ∃ A' : ℝ → Aux,
      (∀ θ, Reopened c v (Z θ) (Z' θ) t (A' θ)) ∧
      ∀ θ x, let y := energyData c z
             let w := (t,x)
             (Z' θ).2 w - (Z θ).2 w = position y sc x ∧
             scalarPi (Z' θ) w - scalarPi (Z θ) w = velocity y sc x ∧
             ∀ i j, (Z' θ).1 w i.succ j.succ - (Z θ).1 w i.succ j.succ =
               spatialMetric c y (A' θ) x i j - kr i j ∧
               densitized c (Z' θ).1 w i j - densitized c (Z θ).1 w i j =
                 spatialMomentum c y (A' θ) x i j := by
  obtain ⟨_,hv,_,A',_,_,_,hwait⟩ := h
  obtain ⟨z,hz,he⟩ := lowEnergy c hv
  refine ⟨z,hz,A',fun θ => (hwait θ).2.1,fun θ x => ?_⟩
  obtain ⟨_,_,hφ,hp,_,_,ht⟩ := (hwait θ).2.1 x
  refine ⟨hφ.trans (congrFun (he sc 0).1.symm x), hp.trans (congrFun (he sc 0).2.symm x),
    fun i j => ?_⟩
  obtain ⟨hm,hπ⟩ := ht i j
  constructor
  · rw [hm, spatialMetric, Matrix.of_apply, (he (tt i j) 0).1]
    ring
  · rw [hπ, spatialMomentum, Matrix.of_apply, (he (tt i j) 0).2]
    ring

/-- At `sp:III:stress`, check the proper-time rate before restricting the spatial centres.
Both bounds include the opening, on the respective one-sided metrics. -/
def clockBounds (Z : Development) (I : Set ℝ) (ε : ℝ) : Prop :=
  ∀ p : Four, p.1 ∈ I →
    let rate := (Real.sqrt (-Z.1 p 0 0))⁻¹
    Z.1 p 0 0 < 0 ∧ 0 < rate ∧ 1 / Real.sqrt (1 + ε) ≤ rate ∧ rate ≤ 1 / Real.sqrt (1 - ε)

theorem bothClocks {c : Constants} {t : ℝ} {Z Z' : ℝ → Development}
    (h : Canonical.CarrierEstimates c S Q B δ t u v Z Z') (θ : ℝ) :
    clockBounds (Z θ) (Set.Icc (-2) 5) (S ^ (-1+δ)) ∧
      clockBounds (Z' θ) (Set.Icc t 5) (S ^ (-1+δ)) := by
  obtain ⟨_, _, _, _, _, _, _, waits⟩ := h
  obtain ⟨first, _, second, _, small⟩ := waits θ
  exact ⟨fun _ hp => ⟨first.vertical hp small, first.clockRate hp small⟩,
    fun _ hp => ⟨second.vertical hp small, second.clockRate hp small⟩⟩

end QG.Canonical.CarrierLabels
