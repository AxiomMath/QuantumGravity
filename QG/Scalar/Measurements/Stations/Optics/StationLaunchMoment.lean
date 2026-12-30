import QG.Scalar.Measurements.Stations.Optics.StationLaunchGraph
import QG.Scalar.Measurements.Stations.Optics.StationRawGraphInitial
import QG.Scalar.Measurements.Stations.Waves.StationWaveGraphAxes
import QG.Scalar.Measurements.Stations.Waves.StationWaveIdentify
import QG.Scalar.Measurements.Stations.Waves.StationWaveOffTime

/-! At launch, eight time derivatives suffice to control the incident energy graph. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry (weighted_amplitude_of_X)
open Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open Geometry.DifferenceProof (mapValid normCongr)
open private amplitude_of_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private annulus_indicator_valid from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
open private stationWaveProjection_measurable from QG.Scalar.Measurements.Stations.Waves.StationWaveProjection

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 4096

/-- Cap the time frequencies at the shell threshold. The cap keeps the
low-frequency test and costs two powers of the shell in the moment bound. -/
private theorem launchMoment_shell {A B δ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ J > (0:ℝ), ∃ D > (0:ℝ), ∀ {b τ Q : ℝ} {K : StationWaveColumns},
      StationWaveOffTime b τ A δ K → StationWaveSigned B K → 0 ≤ Q →
      ∀ x : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ),
        let f := stationWaveCost x
        let θ := fun i : ModeIndex × ℤ => Records.dialCenteredFreq τ i.2
        let y := fun i => K i (x i)
        (Summable f ∧ (∑' i, f i) ≤ Q) →
        (Summable (fun i => θ i ^ 16 * f i) ∧ (∑' i, θ i ^ 16 * f i) ≤ Q) →
        Summable y ∧ ∀ z, HasSum y z → ‖z‖^2 ≤ J*Q ∧ ∀ H : ℝ, 1 ≤ H →
          ‖stationWaveProjection b H z.val‖^2 ≤ D*(1/H)^16*Q := by
  obtain ⟨J,hJ,hSigns⟩ := stationWaveSigns hA hB
  obtain ⟨M,hM,hSeparated⟩ := stationWaveSeparated
  let C : ℝ := max 1 (δ^2)
  have hC : 1 ≤ C := le_max_left _ _
  obtain ⟨D,hD,hShell⟩ :=
    stationWaveShell hJ.le (mul_nonneg hM.le (sq_nonneg A)) (zero_le_one.trans hC) hδ
  refine ⟨J,hJ,D,hD,?_⟩
  intro b τ Q K hOff hSigned hQ x f θ y hBase hTime
  let r (i : ModeIndex × ℤ) := ‖x i‖
  let v (i : ModeIndex × ℤ) := K (i.1,-i.2) (stationWaveConj (x i))
  have hv (i : ModeIndex × ℤ) (hi : i.2 < 0) :
      ‖v i‖ ≤ A * r i / (1+1+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13 := by
    simpa only [v,r,Int.cast_neg,abs_neg,LinearIsometry.norm_map] using
      hOff.sign (i.1,-i.2) (neg_nonneg.mpr hi.le) (stationWaveConj (x i))
  have hList (S : Finset (ModeIndex × ℤ)) : ‖∑ i ∈ S, y i‖^2 ≤ J * ∑ i ∈ S, f i :=
    hSigns y v r (fun i hi => hOff.sign i hi (x i)) hv (fun S hS => hSigned S hS x) S
  obtain ⟨hSum,hNorm⟩ := stationWaveSummable hBase.1 hList
  refine ⟨hSum,?_⟩
  intro z hz
  have hEq := hz.tsum_eq
  rw [hEq] at hNorm
  refine ⟨hNorm.trans (mul_le_mul_of_nonneg_left hBase.2 hJ.le),?_⟩
  intro H hH
  let P : QG.Scalar.Laboratory.FaceOneBody →L[ℂ] RealFrameAmbient :=
    (stationWaveProjection b H).comp (QG.Scalar.Laboratory.faceOneBodyBand univ).subtypeL
  let θ' (i : ModeIndex × ℤ) := min |θ i| (δ*H)
  have hHpos := zero_lt_one.trans_le hH
  have hθ' (i : ModeIndex × ℤ) : 0 ≤ θ' i :=
    le_min (abs_nonneg _) (mul_nonneg hδ.le hHpos.le)
  have hf (i : ModeIndex × ℤ) : 0 ≤ f i := by dsimp only [f,stationWaveCost]; positivity
  have hPoint (i : ModeIndex × ℤ) : θ' i ^ 18 * f i ≤ (δ*H)^2 * (θ i ^ 16 * f i) := by
    calc
      _ = (θ' i ^ 2 * θ' i ^ 16) * f i := by ring
      _ ≤ ((δ*H)^2 * |θ i|^16) * f i :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ (hθ' i) (min_le_right _ _) _)
            (pow_le_pow_left₀ (hθ' i) (min_le_left _ _) _) (by positivity) (by positivity)) (hf i)
      _ = _ := by rw [(by decide : Even (16:ℕ)).pow_abs]; ring
  have hMajor := hTime.1.mul_left ((δ*H)^2)
  have hMomentSum : Summable (fun i => θ' i ^ 18 * f i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg (hθ' i) _) (hf i)) hPoint hMajor
  have hMomentBound : (∑' i, θ' i ^ 18 * f i) ≤ C*(1:ℝ)^18*(H^2*Q) := by
    rw [one_pow,mul_one]
    calc
      _ ≤ ∑' i, (δ*H)^2 * (θ i ^ 16 * f i) := hMomentSum.tsum_le_tsum hPoint hMajor
      _ = (δ*H)^2 * (∑' i, θ i ^ 16 * f i) := tsum_mul_left
      _ ≤ (δ*H)^2 * Q := mul_le_mul_of_nonneg_left hTime.2 (sq_nonneg _)
      _ = δ^2*(H^2*Q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hBaseBound : (∑' i, f i) ≤ C*(H^2*Q) :=
    hBase.2.trans ((le_mul_of_one_le_left hQ (one_le_pow₀ hH)).trans
      (le_mul_of_one_le_left (by positivity) hC))
  have hProjected (S : Finset (ModeIndex × ℤ)) :
      ‖∑ i ∈ S, P (y i)‖^2 ≤ J * ∑ i ∈ S, f i := by
    rw [← map_sum]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (stationWaveProjection_contract b H (∑ i ∈ S, y i).val) 2).trans (hList S)
  have hLow (S : Finset (ModeIndex × ℤ)) (hS : ∀ i ∈ S, |θ' i| < δ*H) :
      ‖∑ i ∈ S, P (y i)‖^2 ≤ (M*A^2)/H^18 * ∑ i ∈ S, f i := by
    refine hSeparated hH hA S (fun i => P (y i)) r (fun i hi => ?_)
    have hθ := hS i hi
    rw [abs_of_nonneg (hθ' i)] at hθ
    exact hOff.shell H hH i (by
      simpa only [θ',min_lt_iff,lt_irrefl,or_false] using hθ) (x i)
  have hBound := hShell (N := 1) le_rfl hH (mul_nonneg (sq_nonneg H) hQ) θ' f
    (fun i => P (y i)) (P z) hf ⟨hBase.1,hBaseBound⟩ ⟨hMomentSum,hMomentBound⟩ hProjected hLow (P.hasSum hz)
  have hPower : (1/H)^18 * H^2 = (1/H)^16 := by
    field_simp [hHpos.ne']
  calc
    _ ≤ D*(1/H)^18*(H^2*Q) := hBound
    _ = D*((1/H)^18*H^2)*Q := by ring
    _ = _ := by rw [hPower]

private theorem launchMoment_weight {v : Amp} (hv : Amplitude v) {w : Space3 → ℝ}
    (hw : Measurable w) {C : ℝ} (hC : ∀ p, |w p| ≤ C) :
    Amplitude (weightedAmp v w) ∧ normAmp (weightedAmp v w) ≤ C * normAmp v := by
  have hIdentity : xWeight 0 v = v := by
    funext p
    simp only [xWeight,weightedAmp,pow_zero,one_smul]
  have hZero : X 0 v := by simpa only [X,hIdentity] using hv
  simpa only [xNorm_zero_eq_normAmp] using
    weighted_amplitude_of_X hZero hw (fun p => by simpa only [pow_zero,mul_one] using hC p)

private theorem launchMoment_graph {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ G > (0:ℝ), ∀ {b Q : ℝ} {v : Amp}, 0 ≤ b → 0 ≤ Q → Amplitude v →
      normAmp v ≤ A * Real.sqrt Q →
      (∀ H : ℝ, 1 ≤ H →
        normAmp ({p : Space3 | H ≤ 1+b*‖p‖ ∧ 1+b*‖p‖ < 2*H}.indicator v)^2 ≤ D*(1/H)^16*Q) →
      Amplitude (weightedAmp v (fun p => (1+b*‖p‖)^4)) ∧
        normAmp (weightedAmp v (fun p => (1+b*‖p‖)^4)) ≤ G*Real.sqrt Q := by
  obtain ⟨G,hG,hGraph⟩ := stationWaveGraph hA hD
  refine ⟨G,hG,?_⟩
  intro b Q v hb hQ hv hNorm hShell
  let w (p : Space3) : ℝ := 1+b*‖p‖
  let u := weightedAmp v (fun p => (w p)⁻¹)
  have hw (p : Space3) : 1 ≤ w p := le_add_of_nonneg_right (mul_nonneg hb (norm_nonneg _))
  have hwPos (p : Space3) : 0 < w p := zero_lt_one.trans_le (hw p)
  have hwMeas : Measurable (fun p => (w p)⁻¹) :=
    (measurable_const.add (measurable_const.mul measurable_norm)).inv
  obtain ⟨hu,hun⟩ := launchMoment_weight hv hwMeas (C := 1) (fun p => by
    rw [abs_of_nonneg (inv_nonneg.mpr (hwPos p).le), inv_le_one₀ (hwPos p)]
    exact hw p)
  have hUShell (H : ℝ) (hH : 1 ≤ H) :
      normAmp ({p : Space3 | H ≤ 1+b*‖p‖ ∧ 1+b*‖p‖ < 2*H}.indicator u)^2 ≤ D*(1/H)^18*Q := by
    let S : Set Space3 := {p | H ≤ 1+b*‖p‖ ∧ 1+b*‖p‖ < 2*H}
    have hS : MeasurableSet S := stationWaveProjection_measurable b H
    have hHpos := zero_lt_one.trans_le hH
    have he : S.indicator u = weightedAmp (S.indicator v) (S.indicator (fun p => (w p)⁻¹)) := by
      funext p
      by_cases hp : p ∈ S <;> simp [u,weightedAmp,hp]
    have hW (p : Space3) : |S.indicator (fun p => (w p)⁻¹) p| ≤ H⁻¹ := by
      by_cases hp : p ∈ S
      · rw [indicator_of_mem hp,abs_of_nonneg (inv_nonneg.mpr (hwPos p).le)]
        exact inv_le_inv₀ (hwPos p) hHpos |>.mpr hp.1
      · rw [indicator_of_notMem hp,abs_zero]
        positivity
    have hn := (launchMoment_weight (annulus_indicator_valid hS hv) (hwMeas.indicator hS) hW).2
    change normAmp (S.indicator u)^2 ≤ _
    rw [he]
    calc
      _ ≤ (H⁻¹*normAmp (S.indicator v))^2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hn _
      _ = (H⁻¹)^2 * normAmp (S.indicator v)^2 := mul_pow _ _ _
      _ ≤ (H⁻¹)^2 * (D*(1/H)^16*Q) := mul_le_mul_of_nonneg_left (hShell H hH) (sq_nonneg _)
      _ = _ := by simp only [one_div]; ring
  have he : weightedAmp u (fun p => (w p)^5) = weightedAmp v (fun p => (w p)^4) := by
    funext p
    simp only [u,weightedAmp,smul_smul]
    rw [show w p ^ 5 = w p ^ 4 * w p from pow_succ _ _,mul_assoc,
      mul_inv_cancel₀ (hwPos p).ne',mul_one]
  have h := hGraph (N := 1) le_rfl hQ hb (f := u) hu
    ((by simpa only [one_mul] using hun : normAmp u ≤ normAmp v).trans hNorm) hUShell 5 (by decide)
  rw [show (fun p : Space3 => (1+b*‖p‖)^5) = (fun p : Space3 => (w p)^5) from rfl,he] at h
  simpa only [w,one_pow,mul_one] using h

/-- Small time-derivative moments measured by the physical label tests
give a small launch graph in the original incident variables. -/
theorem stationLaunchMoment (c : Constants) {a l b R A B δ : ℝ}
    (ha : a < l) (hb : 0 < b) (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 < δ)
    {T : Tangent} {K : StationWaveColumns} (hT : StationWaveFrame b R T)
    (hO : StationWaveOffTime b (l-a) A δ K) (hS : StationWaveSigned B K)
    (P : Label → ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ))
    (hP : ∀ w m, Continuous (P w m))
    (hTest : ∀ (w : Label) (i : ModeIndex × ℤ) (x : Lp ℂ 2 (volume : Measure ℝ)),
      (⟪stationWaveTest c T w,K i x⟫_ℂ).im +
        (⟪stationWaveTest c T w,K (i.1,-i.2) (stationWaveConj x)⟫_ℂ).im =
      (⟪stationWaveCoeff ha (P w) i,x⟫_ℂ).re) :
    ∀ ε > (0:ℝ), ∃ Q > (0:ℝ), ∀ {g f : Amp}, Amplitude g → Amplitude f →
      ∀ h : ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ),
        (∀ m, ContDiff ℝ 8 (h m)) → (∀ m, tsupport (h m) ⊆ Ioo a l) →
        (∀ j ≤ 8, let F := fun m : ModeIndex =>
          (∫ t : ℝ, ‖iteratedDeriv j (h m) t‖^2)/(1+(m.degree:ℝ))
          Summable F ∧ (∑' m, F m) ≤ Q) →
        (∀ w : Label, HasSum (fun m => ∫ s in a..l, ⟪P w m s,h m s⟫_ℝ)
          (2 * (pairAmp (amplitude c.hbar w) (g-f)).im)) → StationLaunchGraph c ε g f := by
  obtain ⟨J,hJ,D,hD,hShell⟩ := launchMoment_shell hA hB hδ
  obtain ⟨G,hG,hGraph⟩ := launchMoment_graph (Real.sqrt_nonneg J) hD.le
  let n : ℝ := max 1 b
  have hn₁ : 1 ≤ n := le_max_left _ _
  have hn : 0 < n := zero_lt_one.trans_le hn₁
  have hω : 1 ≤ n/b := (le_div_iff₀ hb).2 (by simpa only [one_mul] using le_max_right 1 b)
  let E := 16*Real.sqrt c.hbar*(n/b)^3*Real.sqrt (n/b)
  let M := max 1 E * (R*G)
  have hM : 0 < M := mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (mul_pos hR hG)
  intro ε hε
  let Q := (ε/M)^2
  have hQ : 0 < Q := sq_pos_of_pos (div_pos hε hM)
  refine ⟨Q,hQ,?_⟩
  intro g f hg hf h hh hSupport hMom hRead
  have hJets (m : ModeIndex) (j : ℕ) : tsupport (iteratedDeriv j (h m)) ⊆ Ioo a l := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hSupport m
    | succ j ih =>
      rw [iteratedDeriv_succ]
      exact tsupport_deriv_subset.trans ih
  let x := stationWaveCoeff ha h
  let s := stationWaveCost x
  let θ := fun i : ModeIndex × ℤ => Records.dialCenteredFreq (l-a) i.2
  have hFourier (j : ℕ) (hj : j ≤ 8) := stationWaveFourierSum ha h
    (fun m => 1+(m.degree:ℝ)) (fun _ => by positivity)
    (d := 8) (fun m => by simpa using hh m) (fun m j _ => hJets m j) j hj (hMom j hj)
  have hZero : Summable s ∧ (∑' i, s i) ≤ Q := by
    change Summable (fun i => ‖x i‖^2/(1+(i.1.degree:ℝ))) ∧ _
    simpa only [s,x,stationWaveCost,stationWaveCoeff,Nat.mul_zero,pow_zero,one_mul] using
      hFourier 0 (by decide)
  have hTime : Summable (fun i => θ i ^ 16 * s i) ∧ (∑' i, θ i ^ 16 * s i) ≤ Q := by
    simpa only [s,x,θ,stationWaveCost,stationWaveCoeff,show 2*8 = (16:ℕ) from rfl,← mul_div_assoc] using
      hFourier 8 le_rfl
  obtain ⟨hSum,hBounds⟩ := hShell hO hS hQ.le x hZero hTime
  let u := g-f
  have hu : Amplitude u := amplitude_sub hg hf
  let v := T.direct u
  have hv : Amplitude v := mapValid T.continuous.1 hu
  have hIdentify := stationWaveIdentify ha T K P hP hTest h (fun m => (hh m).continuous) hu hRead hSum
  obtain ⟨hFull,hTail⟩ := hBounds _ hIdentify
  have hV : normAmp v ≤ Real.sqrt J * Real.sqrt Q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hJ.le,Real.sq_sqrt hQ.le,← ampLp_norm hv]
    exact hFull
  have hVTail (H : ℝ) (hH : 1 ≤ H) :
      normAmp ({p : Space3 | H ≤ 1+b*‖p‖ ∧ 1+b*‖p‖ < 2*H}.indicator v)^2 ≤ D*(1/H)^16*Q := by
    rw [← stationWaveProjection_norm b H hv]
    exact hTail H hH
  obtain ⟨hV₄,hVBound⟩ := hGraph hb.le hQ.le hv hV hVTail
  let w (p : Space3) := (1+b*‖p‖)^4
  obtain ⟨hInv₄,hInvBound⟩ := hT.inverse 4 (by decide) (by decide) hv hV₄
  have he : weightedAmp (T.inverse v) w =ᵐ[volume] weightedAmp u w :=
    (T.onto u hu).2.mono fun p hp => by simp only [weightedAmp,v,hp]
  have hU₄ := amplitude_of_ae_eq hInv₄ he
  let C := R*G*Real.sqrt Q
  have hU₄Bound : normAmp (weightedAmp u w) ≤ C :=
    (normCongr he).symm.le.trans (hInvBound.trans
      ((mul_le_mul_of_nonneg_left hVBound hR.le).trans_eq (by dsimp only [C]; ring)))
  have hw (p : Space3) : 0 < w p := by dsimp only [w]; positivity
  have hw₁ (p : Space3) : 1 ≤ w p :=
    one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hb.le (norm_nonneg _)))
  have hRecover : weightedAmp (weightedAmp u w) (fun p => (w p)⁻¹) = u := by
    funext p
    simp only [weightedAmp,smul_smul,inv_mul_cancel₀ (hw p).ne',one_smul]
  have hNormU : normAmp u ≤ C := by
    have hInvMeas : Measurable (fun p => (w p)⁻¹) :=
      ((measurable_const.add (measurable_const.mul measurable_norm)).pow_const 4).inv
    have hW (p : Space3) : |(w p)⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (inv_nonneg.mpr (hw p).le),inv_le_one₀ (hw p)]
      exact hw₁ p
    have h := (launchMoment_weight hU₄ hInvMeas hW).2
    rw [hRecover,one_mul] at h
    exact h.trans hU₄Bound
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hFourth : normAmp (weightedAmp u w) ≤ n^4*C :=
    hU₄Bound.trans (le_mul_of_one_le_left hC (one_le_pow₀ hn₁))
  obtain ⟨hEnergy,hENorm⟩ := stationRawGraph_initial c hb hn hω hu hNormU hU₄ hFourth 3 le_rfl
  have hBudget : max 1 E * C = ε := by
    dsimp only [C]
    rw [show Real.sqrt Q = ε/M from Real.sqrt_sq (div_nonneg hε.le hM.le),
      ← mul_assoc, show max 1 E * (R*G) = M from rfl, mul_div_cancel₀ ε hM.ne']
  refine ⟨hg,hNormU.trans ?_,hEnergy,hENorm.trans ?_⟩
  · simpa only [one_mul,hBudget] using mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) E) hC
  · have hE : E * C ≤ ε :=
      (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) E) hC).trans_eq hBudget
    convert hE using 1
    dsimp only [E]
    ring

end QG.Scalar.Measurements.Stations
