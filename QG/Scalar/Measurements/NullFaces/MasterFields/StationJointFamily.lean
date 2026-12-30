import QG.Scalar.Measurements.NullFaces.MasterFields.StationJointSpeed
import QG.Scalar.Measurements.Stations.Optics.StationLowRank

/-! Smooth speed and pivot factors on the translated signed patch. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry (EinsteinFlow)
open PilotGrazingAmbient PilotGrazingNewtonMargin
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {a τ b : ℝ} {p θ : Param} {z : Label}
  {D : StationLowDomain e χ τ a}


/-- A parameter and clock translation together with a Bondi point. -/
abbrev StationJointPoint := (Param × ℝ) × QuotientPoint

/-- The two scalar partials and the pivot include their physical amplitude
factors. All seven coefficients extend to the zero mark. -/
structure StationJointFamily (D : StationLowDomain e χ τ a) where
  Ω : Set StationJointPoint
  opened : IsOpen Ω
  origin : (((0,a),0),0,0) ∈ Ω
  k : StationJointPoint → ℝ
  F : StationJointPoint → ℝ
  U : StationJointPoint → ℝ
  k₂ : StationJointPoint → ℝ
  d₂ : StationJointPoint → ℝ
  f₁ : StationJointPoint → ℝ
  W : StationJointPoint → ℝ
  metric : ContDiffOn ℝ ∞ k Ω
  radial : ContDiffOn ℝ ∞ F Ω
  clock : ContDiffOn ℝ ∞ U Ω
  lapse : ContDiffOn ℝ ∞ k₂ Ω
  speed : ContDiffOn ℝ ∞ d₂ Ω
  difference : ContDiffOn ℝ ∞ f₁ Ω
  pivot : ContDiffOn ℝ ∞ W Ω
  normalized : ∀ w, k w = 1 + w.2.2^2 * k₂ w
  units : ∀ w ∈ Ω, k w ≠ 0 ∧ (w.1.1.1 ≠ 0 → U w ≠ 0 ∧ W w ≠ 0)
  read : ∀ {θ : Param} {z : Label} {b σ : ℝ} (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z), z = seedLabel c χ θ →
    let y := rimStrengthToAmplitude c θ
    y.1 ≠ 0 → (∀ q, P.q q = D.J (y,q.1+σ,q.2)) →
    ∀ p ∈ (P.realize hχ hz).patch, ((y,σ),p) ∈ Ω →
      ∀ᶠ q in 𝓝 p, let w := ((y,σ),q)
        P.fields.k q = k w ∧ radialSliceDeriv P.fields.φ q = F w ∧
        angularSliceDeriv P.fields.φ q = U w ∧ k w = 1 + q.2^2 * k₂ w ∧
        P.fields.V q = q.2 + q.2^3 * d₂ w ∧ F w - U w = q.2 * f₁ w ∧
        seedMasterDipolePivot P q = q.2^5 * W w

/-- One Taylor division on the signed chart suffices for every actual shifted line. -/
theorem StationLowDomain.jointFamily (D : StationLowDomain e χ τ a) (ha : 0 < a) :
    Nonempty (StationJointFamily D) := by
  let L := D.factors
  let S := stationLowRegion a D.δ
  let F₀ := fun w : (Param × ℝ) × ℝ => w.1.1.1 * L.F w
  let U₀ := fun w : (Param × ℝ) × ℝ => w.1.1.1 * L.U w
  have hF : ContDiffOn ℝ ∞ F₀ S := contDiffOn_fst.fst.fst.mul L.radial
  have hU : ContDiffOn ℝ ∞ U₀ S := contDiffOn_fst.fst.fst.mul L.clock
  obtain ⟨K,V,J,hK,hV,hJ,hLine⟩ := stationJointSpeed isOpen_ball isOpen_Ioo
    (convex_Ioo _ _) ⟨neg_lt_zero.mpr L.width,L.width⟩ L.metric hF hU
  obtain ⟨ρ,hρ,hSmall⟩ := D.rank ha
  let m := fun w : StationJointPoint => ((w.1.1,w.2.1+w.1.2),w.2.2)
  have hm : ContDiff ℝ ∞ m := (contDiff_fst.fst.prodMk
    (contDiff_snd.fst.add contDiff_fst.snd)).prodMk contDiff_snd.snd
  let O := m ⁻¹' stationLowRegion a ρ
  have ho : IsOpen O := (isOpen_ball.prod isOpen_Ioo).preimage hm.continuous
  have hMap : MapsTo m O S := fun w hw => (hSmall (m w) hw).1
  let k : StationJointPoint → ℝ := fun w => 1 + w.2.2^2 * K (m w)
  have hk₂ := hK.comp hm.contDiffOn hMap
  have hk : ContDiffOn ℝ ∞ k O :=
    contDiffOn_const.add ((contDiffOn_snd.snd.pow 2).mul hk₂)
  let Ω := O ∩ k ⁻¹' ({0} : Set ℝ)ᶜ
  have hΩ : IsOpen Ω := hk.continuousOn.isOpen_inter_preimage ho isClosed_singleton.isOpen_compl
  have h₀ : (((0,a),0),0,0) ∈ Ω := by
    refine ⟨?_,?_⟩
    · change (((0,a),(0:ℝ)+0),(0:ℝ)) ∈ stationLowRegion a ρ
      rw [zero_add]
      exact ⟨mem_ball_self hρ,neg_lt_zero.mpr hρ,hρ⟩
    · simp [k]
  have ht : MapsTo m Ω S := hMap.mono_left inter_subset_left
  refine ⟨⟨Ω,hΩ,h₀,k,F₀ ∘ m,U₀ ∘ m,K ∘ m,V ∘ m,J ∘ m,
    (fun w => w.1.1.1^2 * L.W (m w)),hk.mono inter_subset_left,
    hF.comp hm.contDiffOn ht,hU.comp hm.contDiffOn ht,hK.comp hm.contDiffOn ht,
    hV.comp hm.contDiffOn ht,hJ.comp hm.contDiffOn ht,
    (contDiffOn_fst.fst.fst.pow 2).mul (L.pivot.comp hm.contDiffOn ht),fun _ => rfl,?_,?_⟩⟩
  · intro w hw
    obtain ⟨_,_,hu,hw'⟩ := hSmall (m w) hw.1
    exact ⟨hw.2,fun hy => ⟨mul_ne_zero hy (abs_pos.mp (lt_trans (by norm_num) hu)),
      mul_ne_zero (pow_ne_zero 2 hy) (abs_pos.mp (lt_trans (by positivity) hw'))⟩⟩
  intro θ z b σ P hχ hz hLabel y hy hEq p hp hInside
  have hNear := (P.open_u.prod (P.open_s.inter isOpen_Ioi)).eventually_mem
    (show p ∈ P.U ×ˢ (P.S ∩ Ioi 0) from hp)
  have hSlice : Continuous (fun q : QuotientPoint => ((y,σ),q)) :=
    continuous_const.prodMk continuous_id
  filter_upwards [hNear,hSlice.continuousAt.eventually (hΩ.eventually_mem hInside)] with q hq hw
  have hw' := ht hw
  let d := (y,q.1+σ)
  have hRead (r : ℝ) (hr : r ∈ Ioo (-D.δ) D.δ ∩ P.S) (hpos : 0 < r) :
      P.fields.k (q.1,r) = L.k (d,r) ∧ radialSliceDeriv P.fields.φ (q.1,r) = F₀ (d,r) ∧
      angularSliceDeriv P.fields.φ (q.1,r) = U₀ (d,r) := by
    obtain ⟨hr₁,hr₂,hr₃⟩ := L.read P hLabel hy hEq (q.1,r) ⟨hq.1,hr.2⟩ ⟨hw'.1,hr.1⟩ hpos.le
    exact ⟨(hr₃ hpos).1,hr₁,hr₂⟩
  obtain ⟨hk₀,hv₀,hf₀⟩ := hLine P hχ hz hq.1 d hw'.1 hRead q.2 ⟨hw'.2,hq.2.1⟩ hq.2.2
  obtain ⟨hf,hu,hpiv⟩ := L.read P hLabel hy hEq q ⟨hq.1,hq.2.1⟩ hw' hq.2.2.le
  exact ⟨hk₀,hf,hu,rfl,hv₀,hf₀,((hpiv hq.2.2).2.trans (mul_assoc _ _ _))⟩

end QG.Scalar.Measurements.Stations
