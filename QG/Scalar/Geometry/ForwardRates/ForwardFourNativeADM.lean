import QG.Scalar.Geometry.ForwardRates.ForwardFourTensorMomentumADM
import QG.Scalar.Geometry.ForwardRates.ForwardFourDeterminant

/-! The native projected ADM velocity on the completed order-four ball. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

private abbrev SpatialL2 := Lp ℝ 2 (volume : Measure Space3)
private abbrev Word3 := Σ n : Fin 4, Fin n.val → Axis

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- The ordered physical readout for the completed order-four chart. -/
abbrev PhaseFourNativeADMRows (F : RadialEnergySlot 3 → SpatialL2) (y : Amp) (a : Aux) : Prop :=
  NativeADMRows F y a

/-- Spatial Lebesgue L² control of the ordered tensor rows before applying
the TT screen. -/
def PhaseFourNativeTensorBound (C : ℝ) (y : Amp) (a : Aux) : Prop :=
  ∀ l : Word3, ∀ p q,
    (let f x := tensorMomentumADMWord y a (List.ofFn l.2) x p q
     MemLp f 2 volume ∧ lpNorm f 2 volume ≤ C) ∧
    ∀ k,
      let f x := tensorMetricADMWord y a k (List.ofFn l.2) x p q
      MemLp f 2 volume ∧ lpNorm f 2 volume ≤ C

private theorem physical_norm_of_uniform_rep {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {U : Set X} {S : ι → Set X} {f : ι → X → Function3}
    (h : HasUniformLpRepresentative n U S 2 f) :
    ∃ C ≥ (0 : ℝ), ∀ i x, x ∈ U → x ∈ S i →
      MemLp (f i x) 2 volume ∧ lpNorm (f i x) 2 volume ≤ C := by
  obtain ⟨F,hF,hRead⟩ := h
  obtain ⟨C,hC,hBounds⟩ := hF.bounds
  refine ⟨C,hC,fun i x hx hs => ⟨(Lp.memLp (F i x)).ae_eq (hRead i x hs), ?_⟩⟩
  have hBound := hBounds i x hx 0 (Nat.zero_le _)
  rw [norm_iteratedFDerivWithin_zero,Lp.norm_def,eLpNorm_congr_ae (hRead i x hs),toReal_eLpNorm] at hBound
  exact hBound

/-- All native energy-normalized and spatially TT-projected ADM rows
through order three have a common completed extension. At every smooth
physical representative in the ball the extension equals the literal
generator on spatial Lebesgue measure. -/
theorem continuation_phaseFour_nativeADM_uniform
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (n : ℕ) :
    ∃ r > (0 : ℝ), ∃ F : K → StrongPhaseFourParameter → RadialEnergySlot 3 → SpatialL2,
      ∃ C ≥ (0 : ℝ), UniformFrechetBounds n (ball 0 r) F ∧
      ∀ (t : K) z, z ∈ ball 0 r → PhaseFourSmoothAuxiliary z →
        ∀ Y, SmoothEnergy Y → coordinates 4 (A.y t) + z.1 = coordinates 4 Y →
          PhaseFourNativeADMRows (F t z) Y (phaseFourAuxiliary (A.a t) z) ∧
          PhaseFourNativeTensorBound C Y (phaseFourAuxiliary (A.a t) z) := by
  classical
  obtain ⟨_,hR⟩ := continuation_centre_value_margin_on_compact A hK
  let hA (t : K) := continuation_centre_value_spatialJetMemLp A t
  obtain ⟨r,hr,m,M,hm,hM,hDet⟩ := phaseFourCompletedValue_det_range_family
    (ι := K) hA zero_lt_one (fun t => hR t t.2)
  let Realizable (t : K) (z : StrongPhaseFourParameter) :=
    ∃ Y : Amp, SmoothEnergy Y ∧ coordinates 4 (A.y t) + z.1 = coordinates 4 Y
  let S (t : K) := {z ∈ ball (0 : StrongPhaseFourParameter) r | PhaseFourSmoothAuxiliary z ∧ Realizable t z}
  let Y (t : K) (z : StrongPhaseFourParameter) : Amp :=
    if h : Realizable t z then h.choose else A.y t
  have hY (t : K) (z : StrongPhaseFourParameter) (hz : z ∈ S t) :
      SmoothEnergy (Y t z) ∧ coordinates 4 (A.y t) + z.1 = coordinates 4 (Y t z) := by
    have H : Realizable t z := hz.2.2
    simpa only [Y, dite_eq_left H] using H.choose_spec
  have hD (t : K) (z : StrongPhaseFourParameter) (hz : z ∈ S t) (x : Space3) :
      m ≤ (baseDensityValues units (Y t z) (phaseFourAuxiliary (A.a t) z) x).metric.det ∧
        (baseDensityValues units (Y t z) (phaseFourAuxiliary (A.a t) z) x).metric.det ≤ M := by
    have he := hDet t z hz.1 x
    dsimp only at he
    rw [phaseFourCompletedValue_eq (A.lift t).2.1 (hY t z hz).1 (hA t) (hY t z hz).2 x] at he
    exact he
  have hMom := continuation_phaseFour_tensorMomentumADM_uniform A hK
    (fun t z hz => (hY t z hz).1) (fun t z hz => (hY t z hz).2)
    (fun t z hz => hz.2.1) n r hm hM hD
  obtain ⟨F,hF,hRead⟩ := continuation_phaseFour_projectedADM_uniform_of_momentum A hK
    (fun t z hz => (hY t z hz).1) (fun t z hz => (hY t z hz).2)
    (fun t z hz => hz.2.1) n r hm hM hD hMom
  have hLen (l : Word3) : (List.ofFn l.2).length ≤ 3 := by
    simpa only [List.length_ofFn] using Nat.le_of_lt_succ l.1.isLt
  let _ : Fact (UniqueDiffOn ℝ (ball (0 : StrongPhaseFourParameter) r)) := ⟨isOpen_ball.uniqueDiffOn⟩
  have hRawMomentum (i : Word3 × Axis × Axis) := physical_norm_of_uniform_rep
    (hMom (List.ofFn i.1.2) (hLen i.1) i.2.1 i.2.2)
  have hRawMetric (i : Word3 × Axis × Axis × Axis) :
      ∃ C ≥ (0 : ℝ), ∀ t z, z ∈ ball 0 r → z ∈ S t →
        let f x := tensorMetricADMWord (Y t z) (phaseFourAuxiliary (A.a t) z)
          i.2.2.2 (List.ofFn i.1.2) x i.2.1 i.2.2.1
        MemLp f 2 volume ∧ lpNorm f 2 volume ≤ C := by
    apply physical_norm_of_uniform_rep
    exact ((continuation_phaseFour_metricADM_uniform A hK
      (fun t z hz => (hY t z hz).1) (fun t z hz => (hY t z hz).2)
      (fun t z hz => hz.2.1) n r hm hM hD i.2.1 i.2.2.1 i.2.2.2
      (List.ofFn i.1.2) (hLen i.1)).const_smul units.kappa⁻¹).congr_on (fun _ _ _ => rfl)
  choose Bm hBm hBoundMom using hRawMomentum
  choose Bg hBg hBoundMetric using hRawMetric
  have hSm : 0 ≤ ∑ i, Bm i := Finset.sum_nonneg (fun i _ => hBm i)
  have hSg : 0 ≤ ∑ i, Bg i := Finset.sum_nonneg (fun i _ => hBg i)
  refine ⟨r,hr,F,(∑ i, Bm i) + (∑ i, Bg i),add_nonneg hSm hSg,hF,
    fun t z hz hAux W hW he => ?_⟩
  have hz' : z ∈ S t := ⟨hz,hAux,W,hW,he⟩
  have hData : Energy.data (Y t z) = Energy.data W := data_congr <|
    SmallBranch.ae_eq_of_coordinates_eq ((hY t z hz').1 4) (hW 4)
      ((hY t z hz').2.symm.trans he)
  let a := phaseFourAuxiliary (A.a t) z
  have hS (k : Option Axis) : scalarADMRow units (Y t z) a k = scalarADMRow units W a k := by
    simp only [scalarADMRow, hData]
  have hP (l : List Axis) : tensorMomentumADMWord (Y t z) a l = tensorMomentumADMWord W a l := by
    unfold tensorMomentumADMWord
    rw [hData]
  have hG (k : Axis) (l : List Axis) : tensorMetricADMWord (Y t z) a k l = tensorMetricADMWord W a k l := by
    unfold tensorMetricADMWord
    rw [hData]
  have h : PhaseFourNativeADMRows (F t z) (Y t z) a := hRead t z hz'
  constructor
  · unfold PhaseFourNativeADMRows NativeADMRows at h ⊢
    rwa [show phaseFourAuxiliary (A.a t) z = a from rfl, ← funext hS, ← funext hP,
      ← funext (fun k => funext (hG k))]
  · change PhaseFourNativeTensorBound _ W a
    intro l p q
    constructor
    · obtain ⟨hMem,hEst⟩ := hBoundMom (l,p,q) t z hz hz'
      rw [← hP]
      exact ⟨hMem,hEst.trans ((Finset.single_le_sum (fun i _ => hBm i) (Finset.mem_univ (l,p,q))).trans
        (le_add_of_nonneg_right hSg))⟩
    · intro k
      obtain ⟨hMem,hEst⟩ := hBoundMetric (l,p,q,k) t z hz hz'
      dsimp only at hMem hEst ⊢
      rw [← hG]
      exact ⟨hMem,hEst.trans ((Finset.single_le_sum (fun i _ => hBg i) (Finset.mem_univ (l,p,q,k))).trans
        (le_add_of_nonneg_left hSm))⟩

end QG.Scalar.Geometry.Dirichlet
