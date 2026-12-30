import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingProjectedSeries
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingScalarSector
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSharpLocalized
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingTensorEstimate

/-! Recover the two installed profiles directly from Cartesian inverse actions. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set MeasureTheory ScalarModel ScalarModel.Null Boson Canonical Canonical.Stations QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Geometry
open Barriers (modes)
open Geometry.DifferenceProof (mapValid)
open ScalarModel.Stations (frequency)
open private ordinary_carriers from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdinary
open private grazing_ninth_le_eighth from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSharpLocalized
open private x_zero_iff from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointVelocitySynthesis
open scoped SchwartzMap

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

local notation "Phase" => Space3 × Space3
local notation "Env" => 𝓢(Space3, ℂ)

/-- Localize the actual odd orbit from a screened comparison with a compact tensor family. -/
theorem StationAngularTransport.grazingScreened {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {S : History → Tangent} {Φ : EinsteinFlow c}
    {χ : Test} {b C : ℝ} {P : Prior e χ b modes}
    (h : StationAngularTransport S P C) (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i)
    {R α : ℝ} (hR : 1 ≤ R) (hα : 0 < α) {E : Set Env} (hE : IsCompact E) :
    ∃ V : Set Env, IsCompact V ∧ ∀ L : ℝ, ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val →
    let K := κ i * frequency N i
    let l := Real.sqrt K
    ∀ θ : P.box, ∀ t ∈ Icc 0 P.time, ∀ {f : Amp}, AmpCore c f → PilotGrazingOddLaunch c f →
    let v := Φ.tangent (energyData c (P.z θ.val)) f t
    Amplitude v ∧ (∀ᵐ k ∂volume, toAmp c v k sc = 0) ∧
    ∀ y p : Space3, ‖y‖ ≤ R → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    α*(N:ℝ)⁻¹ ≤ ‖grazingCross y p‖^2 →
    ∀ H : Bool → Axis → Axis → Env, (∀ s a b, H s a b ∈ E) →
    let m := fun s => pilotGrazingSpectrum N 4 K y p (H s)
    let raw := toEnergy c (m false + realMate (m true))
    normAmp (v - fun k => radialMeshFibreProjection k (raw k)) ≤ L*(l⁻¹)^8 →
      PilotGrazingLocalized c 6 V N K y p v := by
  obtain ⟨V,hV,localized⟩ := pilotGrazingEighthLocalized c κ hκ hE hR hα
  obtain ⟨_,_,transport⟩ := stationPrior_transport hΦ
  refine ⟨V,hV,fun L => ?_⟩
  filter_upwards [localized L] with N localize
  intro i hi K l θ t ht f hf odd v
  obtain ⟨_,time,hTime,window⟩ := stationPrior_interval hΦ θ
  have hDate : |t| ≤ time := by rw [abs_of_nonneg ht.1]; exact ht.2.trans hTime
  have hv : Amplitude v := (x_zero_iff _).1 ((window.equation f hf.1 t hDate).1 0)
  obtain ⟨T₀,g₀,rot,hg₀,hOdd,hEq⟩ := odd
  have direct := (h θ t ht).2.1
  have evol := (Geometry.boundedReal_congr direct.1 (mapValid rot.1 hg₀) hf.2 hEq).trans
      (((transport θ).1 t ht).2 f hf)
  have zero : ∀ᵐ k ∂volume, toAmp c v k sc = 0 := by
    filter_upwards [evol,(direct.comp rot).grazingScalar hg₀ hOdd] with k hk hZero
    exact (congrFun hk sc).symm.trans hZero
  refine ⟨hv,zero,?_⟩
  intro y p hy hp hp' cross H hH m raw near
  exact localize i hi y p hy hp hp' cross (direct.comp rot) hg₀ hOdd v hv evol H hH near

/-- One compact family suffices for every date and member and both signs.
The ordinary symbols act on every component of the raw signed series.
Their comparison in energy may be made on the physical screen. -/
theorem StationAngularTransport.grazingCartesianEight {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {S : History → Tangent} {Φ : EinsteinFlow c}
    {χ : Test} {b C : ℝ} {P : Prior e χ b modes}
    (h : StationAngularTransport S P C) (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i)
    {R α : ℝ} (hR : 1 ≤ R) (hα : 0 < α)
    (r k : ℕ) {d : ℝ} (hd : 0 < d) (order : ℕ → ℕ) (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n)
    (U : ℕ × ℕ → ℝ) (hU : ∀ j, 0 ≤ U j) :
    ∃ V : Set Env, IsCompact V ∧ ∀ L : ℝ, ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val →
    let K := κ i * frequency N i
    let l := Real.sqrt K
    ∀ θ : P.box, ∀ t ∈ Icc 0 P.time, ∀ {f : Amp}, AmpCore c f → PilotGrazingOddLaunch c f →
    let v := Φ.tangent (energyData c (P.z θ.val)) f t
    ∀ {Δ M n y p F G Z z u f₀ q m w},
    PilotGrazingSeriesEvolution l Δ M n r U y p F G Z z u f₀ q m w →
    t ∈ Ioo (-Δ) Δ → ‖y t‖ ≤ R → 1/2 ≤ ‖p t‖ → ‖p t‖ ≤ 2 →
    α*(N:ℝ)⁻¹ ≤ ‖grazingCross (y t) (p t)‖^2 →
    ∀ A : Bool → Component → Component → Phase → ℂ,
    (∀ s a b, PilotGrazingSymbolBounds l d k 0 order T (A s a b)) →
    ∃ (g : Component → Env) (D : Bool → Component → Env),
      (∀ a x, g a x = pilotGrazingSeries l (y t) (p t) (Z t) (q t) (2*r) a x) ∧
      (∀ s a x, D s a x = pilotGrazingLeftRow l (y t) (p t) (A s a) g x) ∧
      let a := fun s k b => faceFlatComplexFourier (D s b) k
      let raw := toEnergy c (a false + realMate (a true))
      let screen := fun k => radialMeshFibreProjection k (raw k)
      normAmp (v-screen) ≤ normAmp (v-raw) ∧
      (normAmp (v-screen) ≤ L*(l⁻¹)^8 → PilotGrazingLocalized c 6 V N K (y t) (p t) v) := by
  obtain ⟨W,_,action⟩ := pilotGrazingLeftRow_spectrum (2*r) k hd order T hT U hU
  obtain ⟨E,hE,compact⟩ := pilotGrazingEnvelopeCompact W
  obtain ⟨V,hV,screened⟩ := h.grazingScreened hΦ κ hκ hR hα hE
  refine ⟨V,hV,fun L => ?_⟩
  filter_upwards [screened L,ordinary_carriers κ hκ,eventually_gt_atTop (0:ℕ)]
    with N screen carriers hN
  intro i hi K l θ t ht f hf odd v Δ M n y p F G Z z u f₀ q m w evolution ht' hy hp hp' cross A hA
  obtain ⟨hv,zero,localize⟩ := screen i hi θ t ht hf odd
  obtain ⟨lo,upper⟩ := carriers i hi
  have hN₁ : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr hN
  have hK : 1 ≤ K := (one_le_pow₀ hN₁).trans lo
  have hl : 1 ≤ l := Real.one_le_sqrt.mpr hK
  obtain ⟨_,_,g',g,_,_,_,hg',hg,fourier,_⟩ := evolution.2.2 t ht'
  have row (s : Bool) (a : Component) :
      ∃ (D H : Env), H ∈ E ∧
        (∀ x, D x = pilotGrazingLeftRow l (y t) (p t) (A s a) g x) ∧
        ∀ z i j, faceFlatComplexFourier D z =
          pilotGrazingSpectrum N 4 K (y t) (p t) (fun _ _ => H) z (tt i j) := by
    obtain ⟨D,H,hH,hD,eq⟩ := action N l hl upper (y t) (p t) g' g
      (fun e he b => (hg' e he b).2) fourier (fun _ _ => A s a) (fun _ _ => hA s a)
    refine ⟨D 0 0,H 0 0,compact _ (hH 0 0),hD 0 0,fun z i j => ?_⟩
    rw [eq,show l^2 = K from Real.sq_sqrt (zero_le_one.trans hK)]
    rfl
  choose D H hH hD eq using row
  let H' := fun s i j => H s (tt i j)
  obtain ⟨tensor,contract⟩ := pilotGrazingTensorEstimate c hv zero D N K (y t) (p t) H'
    (fun s z i j => eq s (tt i j) z i j)
  refine ⟨g,D,hg,hD,contract,fun near => ?_⟩
  exact localize (y t) (p t) hy hp hp' cross H'
    (fun s i j => hH s (tt i j)) (tensor.trans near)

/-- The previous ninth-order comparison is sufficient as a special case. -/
theorem StationAngularTransport.grazingCartesian {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {S : History → Tangent} {Φ : EinsteinFlow c}
    {χ : Test} {b C : ℝ} {P : Prior e χ b modes}
    (h : StationAngularTransport S P C) (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i)
    {R α : ℝ} (hR : 1 ≤ R) (hα : 0 < α)
    (r k : ℕ) {d : ℝ} (hd : 0 < d) (order : ℕ → ℕ) (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n)
    (U : ℕ × ℕ → ℝ) (hU : ∀ j, 0 ≤ U j) :
    ∃ V : Set Env, IsCompact V ∧ ∀ L : ℝ, ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val →
    let K := κ i * frequency N i
    let l := Real.sqrt K
    ∀ θ : P.box, ∀ t ∈ Icc 0 P.time, ∀ {f : Amp}, AmpCore c f → PilotGrazingOddLaunch c f →
    let v := Φ.tangent (energyData c (P.z θ.val)) f t
    ∀ {Δ M n y p F G Z z u f₀ q m w},
    PilotGrazingSeriesEvolution l Δ M n r U y p F G Z z u f₀ q m w →
    t ∈ Ioo (-Δ) Δ → ‖y t‖ ≤ R → 1/2 ≤ ‖p t‖ → ‖p t‖ ≤ 2 →
    α*(N:ℝ)⁻¹ ≤ ‖grazingCross (y t) (p t)‖^2 →
    ∀ A : Bool → Component → Component → Phase → ℂ,
    (∀ s a b, PilotGrazingSymbolBounds l d k 0 order T (A s a b)) →
    ∃ (g : Component → Env) (D : Bool → Component → Env),
      (∀ a x, g a x = pilotGrazingSeries l (y t) (p t) (Z t) (q t) (2*r) a x) ∧
      (∀ s a x, D s a x = pilotGrazingLeftRow l (y t) (p t) (A s a) g x) ∧
      let a := fun s k b => faceFlatComplexFourier (D s b) k
      let raw := toEnergy c (a false + realMate (a true))
      let screen := fun k => radialMeshFibreProjection k (raw k)
      normAmp (v-screen) ≤ normAmp (v-raw) ∧
      (normAmp (v-screen) ≤ L*(l⁻¹)^9 → PilotGrazingLocalized c 6 V N K (y t) (p t) v) := by
  obtain ⟨V,hV,banks⟩ :=
    h.grazingCartesianEight hΦ κ hκ hR hα r k hd order T hT U hU
  refine ⟨V,hV,fun L => ?_⟩
  filter_upwards [banks |L|,grazing_ninth_le_eighth κ hκ L] with N install compare
  intro i hi K l θ t ht f hf odd v Δ M n y p F G Z z u f₀ q m w evolution ht' hy hp hp' cross A hA
  obtain ⟨g,D,hg,hD,contract,localize⟩ :=
    install i hi θ t ht hf odd evolution ht' hy hp hp' cross A hA
  exact ⟨g,D,hg,hD,contract,fun near => localize (near.trans (compare i hi))⟩

end QG.Scalar.Measurements.Stations
