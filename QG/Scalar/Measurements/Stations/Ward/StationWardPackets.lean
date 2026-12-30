import QG.Scalar.Measurements.Stations.Ward.StationWardPacket
import QG.Scalar.Measurements.Stations.Ward.StationWardDistributionScreen
import QG.Scalar.Measurements.Stations.Ward.StationWardRepresent
import QG.Scalar.Measurements.Stations.Ward.StationWardFunctional
import QG.Scalar.Measurements.Stations.Ward.StationWardPhysicalDomain
import QG.Scalar.Measurements.Stations.Ward.StationWardBallExclusion

/-! Test one carrier ball at a time on the actual master waves of a mark. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

open scoped InnerProductSpace
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)
open Barriers (modes)
open QG.Scalar.Geometry (tangentInv)
open QG.Scalar.Geometry.DifferenceProof (mapValid)

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

/-- The two changes of variables needed to test a distribution of arbitrary
finite order against incident packets. -/
def StationWardRegular (F : Tangent) : Prop :=
  (∀ {f : Amp}, Annular f → SmoothEnergy (F.direct f)) ∧
  ∀ j : ℕ, ∃ D ≥ (0:ℝ), ∀ {f : Amp}, X j f →
    X j (F.inverse f) ∧ xNorm j (F.inverse f) ≤ D * xNorm j f

namespace StationRankCone

variable {u v : QuotientPoint → ℝ} (C : StationRankCone D B θ u v H)
  (T : ℝ) (ψ : QuotientPoint → ℝ)

/-- Qualitative decay for a fixed mode and radial test. The correction
list and threshold may depend on both orders. -/
def WardRapid : Prop :=
  ∀ (i : ModeIndex × ℤ) (y : Lp ℂ 2 (volume : Measure ℝ)), StationWaveAnnular y →
    ∀ j m : ℕ, ∃ F : Tangent, StationWardRegular F ∧
    ∃ M ≥ (0:ℝ), ∀ᶠ s : ℝ in atTop, ∀ p : Space3, ‖p‖ = 1 →
      ∀ z : Amp, Annular z → normAmp z = 1 → tsupport z ⊆ ball (s^2 • p) 10 →
      ∀ ε > (0:ℝ), ∃ f : Amp, Annular f ∧ xNorm j (f - F.inverse z) ≤ ε ∧
        ∃ Z, C.MasterRead f Z ∧ ‖stationWaveSignal T ψ (Z i.1) i.2 y‖ ≤ M/(1+s^2)^(m+2) + ε

/-- Quantitative exclusion at the chosen screen. Both real inverse
images are approximated in the incident norm before testing the signed sum. -/
def WardPackets (F : Tangent) (R A : ℝ) : Prop :=
  ∀ (i : ModeIndex × ℤ) (y : Lp ℂ 2 (volume : Measure ℝ)), StationWaveAnnular y →
    let n := 1+|(i.2:ℝ)|
    let q := 1+1+(i.1.degree:ℝ)+|(i.2:ℝ)|
    ∀ s ≥ (2:ℝ), (0 ≤ i.2 ∨ n > R*(1+s^2) ∨ R*n < 1+s^2) →
    ∀ p : Space3, ‖p‖ = 1 → ∀ z : Amp, Annular z → normAmp z = 1 →
      tsupport z ⊆ ball (s^2 • p) 10 →
      ∀ ε > (0:ℝ), ∃ f g : Amp, Annular f ∧ Annular g ∧
        normAmp (f - F.inverse z) ≤ ε ∧ normAmp (g - F.inverse (Complex.I • z)) ≤ ε ∧
        ∃ Z W, C.MasterRead f Z ∧ C.MasterRead g W ∧
          ‖stationWaveSignal T ψ (Z i.1) i.2 y +
            Complex.I * stationWaveSignal T ψ (W i.1) i.2 y‖ ≤ 2*(A*‖y‖/(q+s^2)^17) + ε

end StationRankCone

/-- Construct the physical columns by annular duality. They are
transverse, and both quadratures are in the half-weight domain. -/
theorem StationRankBox.wardColumns (R : StationRankBox D B) (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {M : ℝ} (hM : 1 ≤ M) (bound : C.CanonicalBound M)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 e.small) (htime : τ ≤ e.time/δ)
    (A : StationProbeBox B δ) (hH : FlightWardOn (B.D θ) hχ θ τ H)
    {T h : ℝ} (ht : 0 < T) (hT : T < h) (hb : h < b)
    {ψ : QuotientPoint → ℝ} (cut : StationWaveWindow 0 T h ψ)
    (rapid : C.WardRapid T ψ)
    {F : Tangent} {N : ℝ} (frame : StationWaveFrame b N (tangentInv F)) :
    ∃ K : StationWardColumns, C.WardSignals T ψ F K ∧ StationWardPhysical F K ∧
      ∀ i y, StationWaveAnnular y → StationWardDomain (K i y) ∧
        ∃ v, Amplitude v ∧ K i y = ampLp v := by
  obtain ⟨j,dist⟩ := R.wardFunctional hθ C hM bound E hLift hRadius hδ htime A hH ht hT hb cut
  have forms (i : ModeIndex × ℤ) (y : Lp ℂ 2 (volume : Measure ℝ)) (hy : StationWaveAnnular y)
      (P : ℂ → ℝ) (hp : P ∈ ({Complex.re,Complex.im} : Set (ℂ → ℝ))) :
      ∃ a, Amplitude a ∧ SmoothEnergy a ∧ ∀ f, Annular f → ∀ Z, C.MasterRead f Z →
        P (stationWaveSignal T ψ (Z i.1) i.2 y) = 2 * (pairAmp f a).im := by
    obtain ⟨L,K,hK,lin,price,read⟩ := dist i y hy P hp
    have component (z : ℂ) : |P z| ≤ ‖z‖ := by
      rcases mem_insert_iff.mp hp with rfl | hp
      · exact Complex.abs_re_le_norm _
      · rw [mem_singleton_iff.mp hp]
        exact Complex.abs_im_le_norm _
    have smooth : ∃ a, Amplitude a ∧ SmoothEnergy a ∧
        ∀ f, Annular f → L f = 2 * (pairAmp f a).im := by
      obtain ⟨d,hd,reading⟩ := stationWardDistribution lin hK price
      apply stationWardSmoothOfOrders
      intro m
      obtain ⟨G,⟨forward,inverse⟩,Q,hQ,decay⟩ := rapid i y hy j m
      obtain ⟨D,hD,cost⟩ := inverse j
      obtain ⟨_,_,order⟩ := inverse m
      apply stationWardDistributionScreen hd reading (T := G) (fun hf => forward hf j)
        hD cost (fun hf => (order hf).1)
      refine ⟨Q,hQ,?_⟩
      filter_upwards [decay] with s hs
      intro w hw z hz hunit support ε hε
      obtain ⟨f,hf,near,Z,hZ,size⟩ := hs w hw z hz hunit support ε hε
      refine ⟨f,hf,near,?_⟩
      rw [read f hf Z hZ]
      exact (component _).trans size
    obtain ⟨a,ha,sa,rep⟩ := smooth
    exact ⟨a,ha,sa,fun f hf Z hZ => (read f hf Z hZ).symm.trans (rep f hf)⟩
  have both (i : ModeIndex × ℤ) (y : Lp ℂ 2 (volume : Measure ℝ)) (hy : StationWaveAnnular y) :
      ∃ a u : Amp, Amplitude a ∧ Amplitude u ∧ SmoothEnergy a ∧ SmoothEnergy u ∧
        ∀ f, Annular f → ∀ Z, C.MasterRead f Z →
          let r := stationWaveSignal T ψ (Z i.1) i.2 y
          r.re = 2 * (pairAmp f a).im ∧ r.im = 2 * (pairAmp f u).im := by
    obtain ⟨a,ha,sa,re⟩ := forms i y hy Complex.re (mem_insert ..)
    obtain ⟨u,hu,su,im⟩ := forms i y hy Complex.im (mem_insert_of_mem _ (mem_singleton _))
    exact ⟨a,u,ha,hu,sa,su,fun f hf Z hZ => ⟨re f hf Z hZ,im f hf Z hZ⟩⟩
  obtain ⟨K,signals,physical,repr⟩ := C.wardRepresent F both
  refine ⟨K,signals,physical,?_⟩
  intro i y hy
  obtain ⟨a,u,ha,hu,sa,su,hK⟩ := repr i y hy
  have hFa := mapValid F.continuous.1 ha
  have hFu := mapValid F.continuous.1 hu
  have hI := amplitude_smul Complex.I hFu
  rw [hK]
  refine ⟨stationWardPhysicalDomain B.spans.1 frame ha hu sa su,
    F.direct a + Complex.I • F.direct u,amplitude_add hFa hI,?_⟩
  rw [ampLp_add hFa hI,ampLp_smul _ hFu]

/-- A single enlarged constant suffices for all marks, mode-frequency
indices and smooth radial tests. -/
theorem stationWardPackets {Q A : ℝ} (hQ : 1 < Q) (hA : 0 < A) :
    ∃ L ≥ A, ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {a τ b : ℝ} {p θ : Param}
      {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
      {H : Amp → FaceAffineL2 (B.D θ).B} {u v : QuotientPoint → ℝ}
      {C : StationRankCone D B θ u v H} {T : ℝ} {ψ : QuotientPoint → ℝ}
      {F : Tangent} {K : StationWardColumns},
      C.WardSignals T ψ F K →
      (∀ i y, StationWaveAnnular y → StationWardDomain (K i y) ∧
        ∃ v, Amplitude v ∧ K i y = ampLp v) →
      C.WardPackets T ψ F Q A → StationWardExclusion (6*Q) L K := by
  obtain ⟨L,hL,exclude⟩ := stationWardBallExclusion hQ hA
  refine ⟨L,hL,?_⟩
  intro c x e χ hχ a τ b p θ D B H u v C T ψ F K sig domain approx
  apply exclude K domain
  intro i y hy n q s hs off w hw z hz unit support
  exact sig.packet i hy hz (approx i y hy s hs off w hw z hz unit support)

end QG.Scalar.Measurements.Stations
