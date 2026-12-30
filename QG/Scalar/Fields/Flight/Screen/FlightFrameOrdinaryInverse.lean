import QG.Scalar.Fields.Flight.Screen.FlightFrameRows
import QG.Scalar.Fields.Flight.Screen.FlightFrameTwoSlots
import QG.Scalar.Fields.Flight.Screen.FlightFrameScales
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOnPrior
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingScalarSector
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingProjectError
import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayCoefficients

/-! The inverse in ordinary energy on the signed expansion from
the installed launch. All positive powers are paid before the
radial estimate. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped SchwartzMap Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open Barriers (modes)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Env" => 𝓢(Space3, ℂ)
local notation "Tensor" => Axis → Axis → Env

local notation "Phase" => Space3 × Space3
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Poly" => MvPolynomial (Fin 3) ℂ

open private frame_inverse_apply from QG.Scalar.Fields.Flight.Screen.FlightFrameInverse
open Geometry.DifferenceProof (mapValid)
open QG.Scalar.Laboratory.PilotGrazingAmbient

/-- One compact set of ordinary profiles for both signs, all four
sites, dates and parameters. The inverse-frequency correction is
tested only on the original series. At order eight the required
amplitude accuracy for this factor is ten. -/
theorem flight_frame_ordinary_inverse {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} (B : SeedBox e hχ b τ center)
    (hτ : 0 < τ) {C : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse modes (B.D θ) true C)
    {I : Band} (hI : I.B ≤ 7*b/8)
    {F : EinsteinFlow c} {O : History → Tangent} {C₀ : ℝ}
    (hF : QG.Scalar.Integration.PilotBounds F e O) (transport : StationAngularTransport O (B.prior hτ V I hI) C₀)
    (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i) {M D₀ : ℝ} (hM : 1 ≤ M) (hD₀ : 0 ≤ D₀)
    (r k : ℕ) {d : ℝ} (hd : 0 < d) (order : ℕ → ℕ) (T : ℕ → ℝ) (hT : ∀ j, 0 ≤ T j)
    (S : ℕ × ℕ → ℝ) (hS : ∀ j, 0 ≤ S j) :
    ∃ W : Set Env, IsCompact W ∧ ∃ L ≥ (1:ℝ), ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val →
    let K := κ i * ScalarModel.Stations.frequency N i
    let l := Real.sqrt K
    ∀ θ ∈ closedBall center B.r, ∀ t ∈ Icc 0 (τ/2),
    ∀ {f : Amp}, AmpCore c f → PilotGrazingOddLaunch c f →
    let v := F.tangent (energyData c (seedLabel c χ θ)) f t
    ∀ {Δ K' n y p D G X Z u f₀ q m w},
    PilotGrazingSeriesEvolution l Δ K' n r S y p D G X Z u f₀ q m w →
    |t| < Δ → 1/2 ≤ ‖p t‖ → ‖p t‖ ≤ 2 →
    ∀ {Y : FrameOp}, FlightFrameLogAt B θ t D₀ Y →
    ∀ a : List (Factor),
    normAmp (v - flightFrameRestore c l (flightFrameInverse Y a (m t))) ≤ M*(l⁻¹)^8 →
    (∀ g : Component → Env, (∀ i x, g i x = pilotGrazingSeries l (y t) (p t) (X t) (q t) (2*r) i x) →
      FlightFrameRows 8 l d M k order T (y t) (p t) a (m t) g) →
    ∃ H : Bool → Tensor, (∀ s i j, H s i j ∈ W) ∧
      let spectrum := fun s => pilotGrazingSpectrum N 4 K (y t) (p t) (H s)
      let raw := toEnergy c (spectrum false + realMate (spectrum true))
      Amplitude raw ∧ normAmp (v-raw) ≤ L*(l⁻¹)^8 ∧
        normAmp (v - fun z => radialMeshFibreProjection z (raw z)) ≤ L*(l⁻¹)^8 := by
  have hIn : closedBall center B.r ×ˢ Icc 0 (τ/2) ⊆
      (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ Ioo (-τ) τ := by
    rintro ⟨θ,t⟩ ⟨hθ,ht⟩
    exact ⟨⟨B.covers hθ, SeedBox.pilot_positive hθ⟩,
      (neg_lt_zero.mpr hτ).trans_le ht.1,ht.2.trans_lt (half_lt_self hτ)⟩
  obtain ⟨U,hU,rows⟩ := flight_frame_rows (2*r) k hd order T hT S hS
  obtain ⟨W,hW,L,hL,slots⟩ := flight_frame_two_slots B F.base hLift hRadius
    ((isCompact_closedBall center B.r).prod isCompact_Icc) hIn hM hD₀ 8 hU
  obtain ⟨_,_,motion⟩ := stationPrior_transport hF
  refine ⟨W,hW,L,hL,?_⟩
  filter_upwards [flight_frame_scales κ hκ (zero_le_one.trans hM)] with N sizes
  intro i hi K l θ hθ t ht f hf ho v Δ K' n y p D G X Z u f₀ q m w evolution hTime hp hp'
    Y hY a hNear correction
  let P := B.prior hτ V I hI
  let β : P.box := ⟨θ,hθ⟩
  have date : t ∈ Icc 0 P.time := ht
  obtain ⟨_,time,hWindow,window⟩ := stationPrior_interval hF β
  have hDate : |t| ≤ time := by rw [abs_of_nonneg ht.1]; exact date.2.trans hWindow
  have label : P.z β.val = seedLabel c χ θ := B.label θ (B.covers hθ)
  have hv' := X_zero_iff.mp ((window.equation f hf.1 t hDate).1 0)
  change Amplitude (F.tangent (energyData c (P.z β.val)) f t) at hv'
  rw [label] at hv'
  have hv : Amplitude v := hv'
  obtain ⟨T₀,g₀,hT₀,hg₀,hOdd,hLaunch⟩ := ho
  have direct := (transport β t date).2.1
  have evol := (Geometry.boundedReal_congr direct.1 (mapValid hT₀.1 hg₀) hf.2 hLaunch).trans
    (((motion β).1 t date).2 f hf)
  have scalar : ∀ᵐ k ∂volume, toAmp c (F.tangent (energyData c (P.z β.val)) f t) k sc = 0 := by
    filter_upwards [evol,(direct.comp hT₀).grazingScalar hg₀ hOdd] with k hk hz
    exact (congrFun hk sc).symm.trans hz
  rw [label] at scalar
  have zero : ∀ᵐ k ∂volume, v k sc = 0 := by
    filter_upwards [scalar,Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k ht₀ hk₀
    change toAmp c v k sc = 0 at ht₀
    have hRoot := Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hk₀))
    have he := congrArg (fun z : ℂ => Real.sqrt (c.hbar * ‖k‖) • z) ht₀
    simpa only [toAmp,weightedAmp,Pi.smul_apply,smul_smul,mul_inv_cancel₀ hRoot.ne',
      one_smul,smul_zero] using he
  obtain ⟨hl,hNl,hlN,hsq,_⟩ := sizes i hi
  have hl₁ : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 16).trans hl
  obtain ⟨_,_,g,g',_,_,_,hg,hg',fourier,_,_,_,screen,_⟩ := evolution.2.2 t (abs_lt.mp hTime)
  obtain ⟨a',H',fit,mem,eq⟩ := rows hl₁ hlN (y t) (p t) (X t) (q t) g g' hg hg'
    fourier screen (correction g' hg')
  rw [frame_inverse_apply] at hNear
  obtain ⟨H,hH,hAmp,hError⟩ := slots hl hNl (y t) (p t) hp hp' ⟨hθ,ht⟩
    hY hv zero _ a' fit hNear H' mem eq
  change l^2 = K at hsq
  rw [hsq] at hAmp hError
  exact ⟨H,hH,hAmp,hError,(pilotGrazingScreenError hv _ hAmp.1).2.trans hError⟩

end QG.Scalar.Fields
