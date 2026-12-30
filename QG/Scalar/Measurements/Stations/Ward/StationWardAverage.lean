import QG.Scalar.Measurements.Stations.Ward.StationWardSample
import QG.Scalar.Measurements.Stations.Ward.StationWardLabelPair
import QG.Scalar.Measurements.Stations.Ward.StationWardFrameForward
import QG.Scalar.Measurements.Stations.Ward.StationWardFrameInverse
import QG.Scalar.Fields.Flight.Screen.FlightFramePhysical

/-! Estimate one excluded signed time average for the original labels.
Choose a new correction list for each requested decay order. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2500000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}
  {u v : QuotientPoint → ℝ}

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Time" => Param × ℝ
local notation "Mat" => Matrix Component Component ℂ

/-- For any prescribed accuracy, first choose the tolerance of the
two physical labels. Only their Hilbert distances and one energy
order enter the test. The two signs can use different tolerances. -/
def StationRankCone.WardAverage (C : StationRankCone D B θ u v H)
    (T : ℝ) (ψ : QuotientPoint → ℝ) (W : FrameOp) (R A : ℝ) (N J : ℕ) (L : ℝ) : Prop :=
  ∀ (i : ModeIndex) (k : ℤ) (s : ℝ), 2 ≤ s →
    let n := 1+|(k:ℝ)|
    let q := 1+1+(i.degree:ℝ)+|(k:ℝ)|
    (0 ≤ k ∨ n > R*(1+s^2) ∨ R*n < 1+s^2) →
    ∀ a : Space3, ‖a‖ = 1 → ∀ z : Amp, ∀ hz : Annular z, normAmp z = 1 →
      tsupport z ⊆ ball (s^2 • a) 10 →
      let y := amplitudePoint hz.1
      ∀ ε > (0:ℝ), ∃ η > (0:ℝ), ∀ w u : Label,
        Annular (amplitude c.hbar w) → Annular (amplitude c.hbar u) →
        ‖amplitudePoint (amplitude_valid c.quantum w) - W y‖ ≤ η →
        ‖amplitudePoint (amplitude_valid c.quantum u) - W (Complex.I • y)‖ ≤ η →
        xNorm J (energyData c w) ≤ L * (1+s^2)^(J+1) →
        xNorm J (energyData c u) ≤ L * (1+s^2)^(J+1) →
        ∀ Z Y, C.MasterRead (amplitude c.hbar w) Z → C.MasterRead (amplitude c.hbar u) Y →
        ∀ᵐ r : ℝ ∂volume, r ∈ Ioo 0 b →
          ‖stationWaveTimeColumn T (fun t => ψ (t,r)) (Z i) k r +
            Complex.I * stationWaveTimeColumn T (fun t => ψ (t,r)) (Y i) k r‖ ≤
            A/(q+s^2)^N + ε

/-- For a compact set of initial sites the same price works for all
labels, marks, radii and tolerances. The distribution order is free. -/
theorem stationWardLabels (c : Constants) {n : ℕ} {I K : Set (Time)}
    {p₀ : Time → Function3} {g : Fin n → Param → ℝ → Factor}
    {P : Fin n → Time → Space3 → Space3 → Mat}
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hp : FlightFrameCoefficient I p₀)
    (hg : ∀ i, FlightFrameQuantizedMatrix I I (i.val+1) (P i) (g i)) :
    let W := flightFrameTimeUndo p₀ (pilotGrazingCorrections g)
    ∃ L : ℕ → ℝ, (∀ j, 1 ≤ L j) ∧ ∀ {θ : Param}, (θ,(0:ℝ)) ∈ K →
      ∀ {b M : ℝ} {F : Tangent}, FlightFrameAt b M (pilotGrazingLogOp (p₀ (θ,0)))
        ((pilotGrazingCorrections g θ).map fun f => f 0) F →
      StationWardRegular F ∧ ∀ {x : Realized c} {e : Canonical.Background x}
        {χ : Test} {hχ : Completion χ} {τ a : ℝ} {p : Param}
        {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
        {H : Amp → FaceAffineL2 (B.D θ).B} {u v : QuotientPoint → ℝ}
        {C : StationRankCone D B θ u v H} {T : ℝ} {ψ : QuotientPoint → ℝ}
        {R A : ℝ} {N J : ℕ}, C.WardAverage T ψ (W θ 0) R A N J (L J) →
          C.WardSample T ψ F R A N := by
  classical
  intro W
  obtain ⟨L,hL,pair⟩ := stationWardLabelPair c hI hK hKI hp hg
  refine ⟨L,hL,?_⟩
  intro θ hθ b M F frame
  refine ⟨⟨stationWardFrameForward hI hp hg (hKI hθ) frame,
    stationWardFrameInverse hI hp hg (hKI hθ) frame⟩,?_⟩
  intro x e χ hχ τ a p D B H u v C T ψ R A N J price i s hs n q d hd z hz hn supp j ε hε
  let y := amplitudePoint hz.1
  let off (k : ℤ) := 0 ≤ k ∨ n > R*(1+s^2) ∨ R*n < 1+s^2
  have both (k : ℤ) (hk : k ∈ ({i.2,-i.2} : Set ℤ)) :
      ∃ η > (0:ℝ), ∀ w u : Label,
        Annular (amplitude c.hbar w) → Annular (amplitude c.hbar u) →
        ‖amplitudePoint (amplitude_valid c.quantum w) - W θ 0 y‖ ≤ η →
        ‖amplitudePoint (amplitude_valid c.quantum u) - W θ 0 (Complex.I • y)‖ ≤ η →
        xNorm J (energyData c w) ≤ L J * (1+s^2)^(J+1) →
        xNorm J (energyData c u) ≤ L J * (1+s^2)^(J+1) →
        ∀ Z Y, C.MasterRead (amplitude c.hbar w) Z → C.MasterRead (amplitude c.hbar u) Y →
        off k → ∀ᵐ r : ℝ ∂volume, r ∈ Ioo 0 b →
          ‖stationWaveTimeColumn T (fun t => ψ (t,r)) (Z i.1) k r +
            Complex.I * stationWaveTimeColumn T (fun t => ψ (t,r)) (Y i.1) k r‖ ≤
            A/(q+s^2)^N + ε := by
    by_cases ho : off k
    · have eq : |(k:ℝ)| = |(i.2:ℝ)| := by
        rcases mem_insert_iff.mp hk with rfl|h
        · rfl
        rw [mem_singleton_iff.mp h,Int.cast_neg,abs_neg]
      have applyPrice := price i.1 k s hs
      dsimp only at applyPrice
      rw [eq] at applyPrice
      obtain ⟨η,hη,bound⟩ := applyPrice ho d hd z hz hn supp ε hε
      exact ⟨η,hη,fun w u hw hu nw nu cw cu Z Y hZ hY _ => bound w u hw hu nw nu cw cu Z Y hZ hY⟩
    exact ⟨ε,hε,fun _ _ _ _ _ _ _ _ _ _ _ _ h => (ho h).elim⟩
  obtain ⟨δ,hδ,first⟩ := both i.2 (mem_insert ..)
  obtain ⟨γ,hγ,second⟩ := both (-i.2) (mem_insert_of_mem _ (mem_singleton _))
  let η := min ε (min δ γ)
  have hη : 0 < η := lt_min hε (lt_min hδ hγ)
  obtain ⟨w,u,hw,hu,xw,xu,nw,nu,cw,cu⟩ := pair hθ frame hs hd hz.1 hn supp j J η hη
  have read {f : Amp} (hf : Annular f) : ∃ Z, C.MasterRead f Z := by
    obtain ⟨w,hw,J,R,A,hR,hA,hV,V,_⟩ := C.ward f hf
    exact ⟨_,w,hw,J,R,A,hR,hA,hV,V,rfl⟩
  obtain ⟨Z,hZ⟩ := read hw
  obtain ⟨Y,hY⟩ := read hu
  refine ⟨_,_,hw,hu,xw.trans (min_le_left ..),xu.trans (min_le_left ..),Z,Y,hZ,hY,?_⟩
  intro k hk
  rcases mem_insert_iff.mp hk with rfl|hk
  · have le : η ≤ δ := (min_le_right ..).trans (min_le_left ..)
    exact first w u hw hu (nw.trans le) (nu.trans le) cw cu Z Y hZ hY
  rw [mem_singleton_iff.mp hk]
  have le : η ≤ γ := (min_le_right ..).trans (min_le_right ..)
  exact second w u hw hu (nw.trans le) (nu.trans le) cw cu Z Y hZ hY

open private frame_enlarge from QG.Scalar.Fields.Flight.Screen.FlightFramePhysical

/-- The bound at a given decay order is uniform over the original
closed ball. The frame and energy order can vary with the mark. -/
theorem stationWardSampleOrder (R : StationRankBox D B)
    (H : ∀ θ ∈ closedBall p B.r, Amp → FaceAffineL2 (B.D θ).B)
    (C : ∀ θ hθ, StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) (H θ hθ))
    {n : ℕ} {I : Set (Time)} {p₀ : Time → Function3}
    {g : Fin n → Param → ℝ → Factor} {P : Fin n → Time → Space3 → Space3 → Mat}
    (hI : IsOpen I) (sites : ∀ θ ∈ closedBall p B.r, (θ,(0:ℝ)) ∈ I)
    (hp : FlightFrameCoefficient I p₀)
    (hg : ∀ i, FlightFrameQuantizedMatrix I I (i.val+1) (P i) (g i))
    {M : ℝ} (frames : ∀ θ ∈ closedBall p B.r, ∃ F,
      FlightFrameAt b M (pilotGrazingLogOp (p₀ (θ,0)))
        ((pilotGrazingCorrections g θ).map fun f => f 0) F)
    {N : ℕ} {T : ℝ} {ψ : QuotientPoint → ℝ}
    (tests : ∀ L : ℕ → ℝ, (∀ j, 1 ≤ L j) →
      ∃ Q > (1:ℝ), ∃ A > (0:ℝ), ∀ θ hθ, ∃ J : ℕ,
        (C θ hθ).WardAverage T ψ (flightFrameTimeUndo p₀ (pilotGrazingCorrections g) θ 0)
          Q A N J (L J)) :
    ∃ Q > (1:ℝ), ∃ A > (0:ℝ), ∀ θ hθ,
      ∃ F : Tangent, StationWaveFrame b A F ∧ StationWaveFrame b A (tangentInv F) ∧
        StationWardRegular F ∧ (C θ hθ).WardSample T ψ F Q A N := by
  let K := closedBall p B.r ×ˢ ({0} : Set ℝ)
  have hK : IsCompact K := (isCompact_closedBall ..).prod isCompact_singleton
  have hKI : K ⊆ I := by
    rintro ⟨θ,t⟩ ⟨hθ,ht⟩
    have ht₀ : t = 0 := ht
    rw [ht₀]
    exact sites θ hθ
  obtain ⟨L,hL,labels⟩ := stationWardLabels c hI hK hKI hp hg
  obtain ⟨Q,hQ,A,hA,price⟩ := tests L hL
  refine ⟨Q,hQ,max A M,hA.trans_le (le_max_left ..),?_⟩
  intro θ hθ
  obtain ⟨F,frame⟩ := frames θ hθ
  obtain ⟨regular,test⟩ := labels ⟨hθ,mem_singleton _⟩ frame
  obtain ⟨J,averages⟩ := price θ hθ
  have sample := test averages
  refine ⟨F,frame_enlarge frame.1 (le_max_right ..),
    frame_enlarge frame.2.1 (le_max_right ..),regular,?_⟩
  intro i s hs n q d hd z hz hn supp j ε hε
  obtain ⟨f,u,hf,hu,ef,eu,X,Y,hX,hY,bound⟩ := sample i s hs d hd z hz hn supp j ε hε
  refine ⟨f,u,hf,hu,ef,eu,X,Y,hX,hY,?_⟩
  intro k hk off
  filter_upwards [bound k hk off] with r hr
  intro inside
  exact (hr inside).trans (add_le_add (div_le_div_of_nonneg_right (le_max_left ..)
    (by positivity)) le_rfl)

end QG.Scalar.Measurements.Stations
