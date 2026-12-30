import QG.Scalar.Measurements.Stations.Optics.StationOpticalWide
import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredRawInputs

/-! The small positive cut path in the registered optical chart. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry (EinsteinFlow)
open PilotGrazingAmbient PilotGrazingNewtonMargin
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false

/-- The small positive cut path has a limiting clock and realizes the same joint inverse. -/
theorem stationLowReferencePath {c : Constants} {x : Realized c} (e : Canonical.Background x)
    (G : EinsteinFlow c) (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    {χ : Test} (hχ : Completion χ) (a : ℝ) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε)
    {O : Set Param} (hO : O ∈ 𝓝[{p : Param | 0 < p.1}] (0,a))
    {J : Param × QuotientPoint → QuotientPoint} {K : Param × ℝ → ℝ}
    (hJ : ContinuousAt J ((0,a),0,0)) (hJ₀ : J ((0,a),0,0) = (0,0))
    (hK : ContinuousAt K ((0,a),0)) (hK₀ : K ((0,a),0) = 0)
    (hSlice : ∀ θ ∈ O, let z := seedLabel c χ θ
      let y := rimStrengthToAmplitude c θ
      ∃ (F : QuotientPoint → QuotientPoint)
        (A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
          (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F),
        ∀ b p, A.raw b p = J (y,p.1+K (y,b),p.2)) :
    let y := fun s => rimStrengthToAmplitude c (s,a)
    let k := fun s => K (y s,s)
    let t := fun s => (J (y s,k s,0)).1
    Tendsto k (𝓝[>] 0) (𝓝 0) ∧ Tendsto t (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun s => (y s,k s)) (𝓝[>] 0) (𝓝 ((0,a),0)) ∧
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ P : SeedDiamondRawInputs e (seedLabel c χ (s,a)) τ s,
      P.future = t s ∧ ∀ p, P.q p = J (y s,p.1+k s,p.2) := by
  intro y k t
  have hId : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hθ : Tendsto (fun s : ℝ => (s,a)) (𝓝[>] 0) (𝓝 ((0,a) : Param)) :=
    hId.prodMk_nhds tendsto_const_nhds
  have hPositive : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have hθWithin : Tendsto (fun s : ℝ => (s,a)) (𝓝[>] 0) (𝓝[{p : Param | 0 < p.1}] (0,a)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hθ,hPositive⟩
  have hIn : ∀ᶠ s in 𝓝[>] (0:ℝ), (s,a) ∈ O := hθWithin.eventually hO
  have hY : Tendsto y (𝓝[>] 0) (𝓝 ((0,a) : Param)) := by
    have hCont : Continuous (rimStrengthToAmplitude c) := by
      unfold rimStrengthToAmplitude
      fun_prop
    have hY₀ : rimStrengthToAmplitude c (0,a) = (0,a) := by simp [rimStrengthToAmplitude]
    exact (hY₀ ▸ hCont.continuousAt.tendsto).comp hθ
  have hk : Tendsto k (𝓝[>] 0) (𝓝 0) :=
    (hK₀ ▸ hK.tendsto).comp (hY.prodMk_nhds hId)
  have ht : Tendsto t (𝓝[>] 0) (𝓝 0) :=
    ((hJ₀ ▸ hJ.tendsto).comp
      (hY.prodMk_nhds (hk.prodMk_nhds tendsto_const_nhds))).fst_nhds
  refine ⟨hk,ht,hY.prodMk_nhds hk,?_⟩
  have hRaw := (hθ.prodMk_nhds hId).eventually
    (seedRegistered_eventually_rawInputs e G hFlow hLift hχ a hτ)
  have hSmall : ∀ᶠ s in 𝓝[>] (0:ℝ), s < ε := hId.eventually_lt_const hε
  filter_upwards [hIn,hRaw,hPositive,hSmall] with s hs hSeed hsPos hsSmall
  obtain ⟨F,A,hA⟩ := hSlice (s,a) hs
  obtain ⟨D⟩ := hSeed hsPos
  obtain ⟨P,hq,_⟩ := A.wide hχ (seedLabel_spec c χ (s,a)) D.regular ⟨hsPos,hsSmall⟩
  have hQ (p : QuotientPoint) : P.q p = J (y s,p.1+k s,p.2) :=
    (congrFun hq p).trans (hA s p)
  refine ⟨P,?_,hQ⟩
  calc
    P.future = (P.q (0,0)).1 := (congrArg Prod.fst P.tip).symm
    _ = t s := by simpa only [t,zero_add] using congrArg Prod.fst (hQ (0,0))

end QG.Scalar.Measurements.Stations
