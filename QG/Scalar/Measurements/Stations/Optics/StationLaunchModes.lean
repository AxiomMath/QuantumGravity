import QG.Scalar.Measurements.Stations.Optics.StationLaunchAffine
import QG.Scalar.Measurements.Stations.Optics.StationLaunchJets
import QG.Scalar.Measurements.Stations.Optics.StationLaunchPolynomial
import QG.Scalar.Measurements.Stations.Optics.StationLaunchResidual
import QG.Scalar.Measurements.Stations.Cells.StationCellPotentialPatch

/-! Realize every odd mode of one placed row by the same eleven compact profiles. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Classical ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.StationPlacement (Cell)
open Barriers (modes)
open private stationWickIncident_zero from QG.Scalar.Measurements.Stations.QuantumFields.StationWickSpan

set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {b l r R : ℝ} {Z : StationCellCore} {p : StationCellPoint}
  {I : Band} {X : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}

private theorem launchModes_scale {V F : ℕ → ℝ → ℝ} {y : ℝ → ℝ}
    (h : StationCellFaceJets I X V 9 y F) (a : ℝ) :
    StationCellFaceJets I X V 9 (fun t => a * y t) (fun j x => a * F j x) := by
  refine ⟨fun j hj => ⟨contDiff_const.mul (h.regular j hj).1,
    tsupport_mul_subset_right.trans (h.regular j hj).2⟩,
    fun s hs => congrArg (a * ·) (h.trace s hs), ?_⟩
  intro j hj x
  rw [deriv_const_mul_field, deriv_const_mul_field', deriv_const_mul_field,
    ← mul_left_comm (a := a) (b := 2), ← mul_add, h.wave j hj x]
  unfold stationCellForce
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The core fixes the potential germs on the support of the jets.
Use the actual optical coefficients throughout the open launch collar. -/
private theorem launchModes_polynomial
    (hChart : StationWaveChart Z p I X b (-(2*b)) (-b) r R u v)
    (hp : p.1.2.2.1 = b) (hb : 0 < b)
    {Ω : Set (ℝ × ℝ)} (ho : IsOpen Ω)
    (hΩ : ∀ q ∈ Ω, 0 < q.1 ∧ q.1 < l ∧ 0 < q.2)
    {K : Set ℝ} (hk : IsCompact K) (hIn : ∀ x ∈ K, (b-x,x) ∈ Ω)
    {F : ℝ → ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ a, StationCellFaceJets I X (Z.potential p a) 9 f (F a))
    (hK : ∀ a, ∀ j ≤ 9, tsupport (F a j) ⊆ K)
    (hP : ∀ j ≤ 9, ∀ x, ∃ P : Polynomial ℝ, P.natDegree ≤ 9 ∧ ∀ a, F a j x = P.eval a) :
    ∃ (P : Fin 11 → Polynomial ℝ) (G : Fin 11 → ℝ × ℝ → ℝ),
      (∀ i, ContDiff ℝ ∞ (G i) ∧ HasCompactSupport (G i) ∧
        tsupport (G i) ⊆ stationCellShear.symm ⁻¹' Ω ∧
        ∀ j ≤ 8, ∀ x, iteratedDeriv j (fun t => G i (t,x)) b = 0) ∧
      ∀ a : ℝ, ∃ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w ∧ tsupport w ⊆ stationCellShear.symm ⁻¹' Ω ∧
        (∀ x, w (b,x) = F a 0 x) ∧ ∀ z,
          stationCellWaveOp (fun q => v (q.1-q.2,q.2) + a*((1+q.2^2*u (q.1-q.2,q.2))/q.2^2))
            w z = ∑ i, (P i).eval a * G i z := by
  obtain ⟨D, hD, hCone, hu, hv⟩ := hChart.patch
  let S := stationCellShear.symm ⁻¹' (Ω ∩ D)
  let V := fun q : ℝ × ℝ => v (q.1-q.2,q.2)
  let U := fun q : ℝ × ℝ => (1+q.2^2*u (q.1-q.2,q.2))/q.2^2
  have hs : IsOpen S := (ho.inter hD).preimage stationCellShear.symm.continuous
  have hSK (x : ℝ) (hx : x ∈ K) : (b,x) ∈ S := by
    obtain ⟨ht,_,hr⟩ := hΩ _ (hIn x hx)
    exact ⟨hIn x hx, hCone (b-x,x) ((neg_nonpos.mpr (by positivity)).trans ht.le)
      (by simp) hr.le⟩
  have hMap : ContDiff ℝ ∞ (⇑stationCellShear.symm) :=
    (contDiff_fst.sub contDiff_snd).prodMk contDiff_snd
  have hV (q : ℝ × ℝ) (hq : q ∈ S) : ContDiffAt ℝ ∞ V q :=
    (hv.contDiffAt (hD.mem_nhds hq.2)).comp q hMap.contDiffAt
  have hU (q : ℝ × ℝ) (hq : q ∈ S) : ContDiffAt ℝ ∞ U q := by
    have hx : 0 < q.2 := (hΩ _ hq.1).2.2
    have hu' := (hu.contDiffAt (hD.mem_nhds hq.2)).comp q hMap.contDiffAt
    exact (contDiffAt_const.add ((contDiffAt_snd.pow 2).mul hu')).div
      (contDiffAt_snd.pow 2) (pow_ne_zero 2 hx.ne')
  have hJet (a : ℝ) (i : ℕ) (x : ℝ) (hx : x ∈ Ioo (X I.A) (X I.B)) :
      Z.potential p a i x = iteratedDeriv i (fun t => V (t,x) + a * U (t,x)) b := by
    rw [← Z.chartPotential_jet, hp]
    apply Filter.EventuallyEq.iteratedDeriv_eq
    have hLine : Tendsto (fun t => t-x) (𝓝 b) (𝓝 (b-x)) :=
      continuousAt_id.sub continuousAt_const
    filter_upwards [hLine.eventually (hChart.matchFace x hx)] with t ht
    exact congrArg₂ (· + ·) ht.1.symm (congrArg (a * ·) ht.2.symm)
  have hWave (a : ℝ) (j : ℕ) (hj : j < 9) (x : ℝ) :
      2 * deriv (F a (j+1)) x + deriv (deriv (F a j)) x =
        stationCellForce (fun i r => iteratedDeriv i (fun t => V (t,r) + a*U (t,r)) b)
          (F a) j x := by
    rw [(hF a).wave j hj x, stationCellForce, stationCellForce]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : x ∈ Ioo (X I.A) (X I.B)
    · rw [hJet a _ x hx]
    · have hi := (Nat.le_of_lt_succ i.isLt).trans hj.le
      rw [image_eq_zero_of_notMem_tsupport (f := F a i.val) (x := x)
        (fun h => hx (((hF a).regular _ hi).2 h)), mul_zero, mul_zero, mul_zero, mul_zero]
  obtain ⟨P,G,hG,hLift⟩ := stationLaunchPolynomial hs hk hSK hV hU
    (fun a j hj => ⟨((hF a).regular j hj).1, hK a j hj⟩) hP hWave
  have hSub : S ⊆ stationCellShear.symm ⁻¹' Ω := preimage_mono inter_subset_left
  refine ⟨P,G,fun i => ⟨(hG i).1,(hG i).2.1,(hG i).2.2.1.trans hSub,
    (hG i).2.2.2⟩,fun a => ?_⟩
  obtain ⟨w,hw,_,hSupp,hTr,hOp⟩ := hLift a
  exact ⟨w, hw, hSupp.trans hSub, hTr, hOp⟩

/-- The closed residual on one tile represents the full incident
amplitude, with every angular profile supported on the original disk. -/
theorem StationCellChoice.launchModes {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {z : Label} {D : Canonical.Null.Diamond e b z}
    {C y r₀ : ℝ} (V : Canonical.Null.Inverse modes D true C)
    {U : Set StationCellPoint} {center θ : ℝ × ℝ} {n : ℕ} {B : StationCellBasis n}
    (T : StationCellChoice (stationCellMatrix 9 Z.wave B) U c.G b center y r₀)
    (h : Z.Analytic U) (hI : StationCellPatch b y r₀ I) (hθ : θ ∈ closedBall center r₀)
    {J : Cell} (hJ : J.range ⊆ I.range) (hMid : J.lower + J.upper = 2*J.center) (s : Bool)
    {Y : Function3} (hY : ContDiff ℝ ∞ Y) (hl : l ∈ Ioo 0 b) (hR : 1 ≤ R)
    {W : Label → ModeIndex → ℝ × ℝ → ℝ} :
    let X := Z.conformal c.G b θ
    let p := stationCellParam c.G b (θ,0,0)
    let f := T.placed B s (stationCellCoord b θ J)
    let H := stationColumnProfile (stationOddColumn modes Y) f
    StationWaveChart Z p I X b (-(2*b)) (-b) r R u v →
    StationWaveWard (2*b) (-b) u v W → StationOddReading V I (stationWaveFace b X W) →
    completed D.B H →
    ∀ {Ω : Set (ℝ × ℝ)}, IsOpen Ω → (∀ x ∈ Icc (X J.lower) (X J.upper), (b-x,x) ∈ Ω) →
    (∀ q ∈ Ω, 0 < q.1 ∧ q.1 < l ∧ 0 < q.2) →
    ∃ (G : Fin 11 → ℝ × ℝ → ℝ) (Z₀ : Fin 11 → Function3),
      (∀ i, ContDiff ℝ ∞ (G i) ∧ HasCompactSupport (G i) ∧ stationCellShear ⁻¹' tsupport (G i) ⊆ Ω ∧
        ∀ j ≤ 8, ∀ x, iteratedDeriv j (fun t => G i (t,x)) b = 0) ∧
      (∀ i, ContDiff ℝ ∞ (Z₀ i) ∧ tsupport (Z₀ i) ⊆ tsupport Y) ∧
      ∀ w : Label, HasSum (fun m => ∫ t in (0:ℝ)..l, ∫ x in (0:ℝ)..b,
        W w m (t,x) * ∑ i, stationOddColumn modes (Z₀ i) m * stationCellPhysicalSource b (G i) (t,x))
        (2 * (pairAmp (amplitude c.hbar w) (V.f H)).im) := by
  intro X p f H hChart hWave hRead hComp Ω ho hIn hΩ
  obtain ⟨F,hReg,hPoly,hTrace,hRec⟩ := T.launchJets h hI hθ hJ hMid s
  obtain ⟨hX,hd⟩ := h.wave_coordinate T.inside hI hθ
  have hEndpoints := (J.ordered.1.trans J.ordered.2).le
  have hLo := hJ (left_mem_Icc.mpr hEndpoints)
  have hHi := hJ (right_mem_Icc.mpr hEndpoints)
  have hA := hX (left_mem_Icc.mpr (hLo.1.trans hLo.2).le) (Ioo_subset_Icc_self hLo) hLo.1
  have hB := hX (Ioo_subset_Icc_self hHi) (right_mem_Icc.mpr (hHi.1.trans hHi.2).le) hHi.2
  have hF (a : ℝ) : StationCellFaceJets I X (Z.potential p a) 9 f (F a) :=
    ⟨fun j hj => ⟨(hReg a j hj).1,(hReg a j hj).2.trans (Ioo_subset_Ioo hA.le hB.le)⟩,
      hTrace a,hRec a⟩
  obtain ⟨P,G,hG,hLift⟩ := launchModes_polynomial hChart rfl hI.positive ho hΩ
    isCompact_Icc hIn hF (fun a j hj => (hReg a j hj).2.trans Ioo_subset_Icc_self) hPoly
  obtain ⟨Z₀,hZ,hPull⟩ := stationLaunchResidual (u := u) (v := v) (P := P) hG hY
  have hBack : stationCellShear ⁻¹' (stationCellShear.symm ⁻¹' Ω) ⊆ Ω := by
    intro q hq
    exact (stationCellShear.symm_apply_apply q) ▸
      (show stationCellShear.symm (stationCellShear q) ∈ Ω from hq)
  have hf := (hI.pair T B hθ hJ hMid (B := 7*b/8+1) (lt_add_of_pos_right _ zero_lt_one)).1 s
  refine ⟨G,Z₀,fun i => ⟨(hG i).1,(hG i).2.1,(preimage_mono (hG i).2.2.1).trans hBack,
    (hG i).2.2.2⟩,hZ,fun w => (stationWaveModeSum V hComp w).congr_fun ?_⟩
  intro m
  by_cases hm : m.type = .odd
  · obtain ⟨Y₀,hy,hs,ht,hOp⟩ := hLift (angular m)
    obtain ⟨hc,hw,hSupp,hDef⟩ := hPull m Y₀ hy hs hOp
    have hMode : ContDiff ℝ ∞ (H m) := contDiff_const.mul hf.1
    have hRange : tsupport (H m) ⊆ I.range :=
      tsupport_mul_subset_right.trans (hf.2.1.trans (Ioo_subset_Icc_self.trans hJ))
    refine (stationLaunchAffine V hI.positive hl rfl hR hChart hX hd hWave hRead hm
      hMode hRange (launchModes_scale (hF (angular m)) (stationOddColumn modes Y m))
      hw (fun q hq => hΩ q (hBack (hSupp hq))) ?_ hc hDef w).symm
    intro x
    change stationOddColumn modes Y m * Y₀ (b-x+x,x) = _
    rw [sub_add_cancel,ht]
  · have hOff : H m = 0 := by
      funext t
      simp [H,stationColumnProfile,stationOddColumn,hm]
    have hZero : (fun j => if j = m then H m else 0) = (0 : Profile) := by
      funext j
      simp [hOff]
    rw [hZero, realFrame_pair_congr EventuallyEq.rfl (stationWickIncident_zero V)]
    simp [stationOddColumn,hm,pairAmp]

end QG.Scalar.Measurements.Stations
