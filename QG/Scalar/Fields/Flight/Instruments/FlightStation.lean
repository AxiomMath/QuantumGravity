import QG.Scalar.Fields.Flight.Instruments.FlightReturned
import QG.Scalar.Fields.Flight.Instruments.FlightStationPhase

/-! Uniform physical Weyl returns in a compact set of dates of any
registered diamond, with either orientation of the flight. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Witness Recognition Canonical.Null QG.Scalar.Laboratory QG.Approximation
open QG.Scalar.Dynamics.Einstein QG.Scalar.Measurements.Stations
open _root_.QG.Scalar.Geometry.DifferenceProof (mapValid)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {w : Field x}
  {S : Sectors x.H} {A : Shear c} {B : WhiteBasis}
  {e : Canonical.Background x} {T : History → Tangent}
  {factors : Factors x} {z : Label} {b : ℝ} {K : Set ℝ}

/-- A date sequence in a compact part of a diamond can be marked on
one fixed regular singleton. The direct labels converge on the same
subsequence, including when the date approaches zero. -/
private theorem flight_dates {F : Geometry.EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e T)
    (D : Diamond e b z) (hK : IsCompact K) (hs : K ⊆ D.slab)
    {g : Amp} (hg : Amplitude g) {t : ℕ → ℝ} (ht : ∀ n, t n ∈ K) :
    ∃ (r : ℝ) (σ : ℕ → ℕ) (a : Amp), Canonical.Regular e [(z,r)] ∧
      StrictMono σ ∧ (∀ n, Mark [(z,r)] [(z,t (σ n))]) ∧ Amplitude a ∧
      Tendsto (fun n => normAmp ((T [(z,t (σ n))]).direct g - a)) atTop (𝓝 0) := by
  have hNe : K.Nonempty := ⟨_,ht 0⟩
  obtain ⟨p,hp⟩ := hK.exists_isLeast hNe
  obtain ⟨q,hq⟩ := hK.exists_isGreatest hNe
  have hDates : ∀ᶠ n in atTop, t n ∈ uIcc 0 p ∨ t n ∈ uIcc 0 q := by
    refine .of_forall fun n => ?_
    rcases le_total (t n) 0 with hn | hn
    · exact Or.inl (mem_uIcc.mpr (Or.inr ⟨hp.2 (ht n),hn⟩))
    · exact Or.inr (mem_uIcc.mpr (Or.inl ⟨hn,hq.2 (ht n)⟩))
  have hOr : ∃ r ∈ K, ∃ᶠ n in atTop, t n ∈ uIcc 0 r := by
    rcases frequently_or_distrib.mp hDates.frequently with h | h
    · exact ⟨p,hp.1,h⟩
    · exact ⟨q,hq.1,h⟩
  obtain ⟨r,hr,hFr⟩ := hOr
  obtain ⟨σ,hσ,hDates⟩ := extraction_of_frequently_atTop hFr
  have hReg := D.regular.2.2.2.2.2.2.2 _ (hs hr)
  obtain ⟨_,_,hMatch⟩ := hF.singletons
  obtain ⟨_,_,hCont⟩ := hMatch hReg
  obtain ⟨s,hS,φ,hφ,hlim⟩ := isCompact_uIcc.tendsto_subseq (x := t ∘ σ) hDates
  have ha (r : ℝ) : Amplitude ((T [(z,r)]).direct g) := mapValid (T _).continuous.1 hg
  refine ⟨r,σ ∘ φ,(T [(z,s)]).direct g,hReg,hσ.comp hφ,?_,ha s,?_⟩
  · intro n
    have he : (fun u : ℝ => u*r) '' Icc 0 1 = uIcc 0 r := by
      simpa only [uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1),zero_mul,one_mul] using
        image_mul_const_uIcc r (0:ℝ) 1
    have hu := hDates (φ n)
    rw [← he] at hu
    obtain ⟨u,hu,he'⟩ := hu
    change u*r = t (σ (φ n)) at he'
    exact Or.inr ⟨0,by simp,u,hu,by simp [prefixAt,he']⟩
  · apply (ampLp_tendsto (fun n => ha (t (σ (φ n)))) (ha s)).mp
    exact (hCont g hg s hS).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hlim,.of_forall fun n => hDates (φ n)⟩)

/-- For every compact set of dates in the actual slab the ordinary
target is the original input displacement. The flight uses the very
same signed transport as the fluctuation and trajectory tests. -/
theorem flight_station {F : Geometry.EinsteinFlow c}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (orders : QG.Scalar.Integration.RegisteredCutOrders x) (hAssigned : Assigned x factors)
    {J₀ : ℝ} (hProtect : Canonical.BH.protectedCentres w e J₀)
    (hLow : NewtonLowSquare factors S J₀)
    (hT : Canonical.Linearizes e T) (hPilot : QG.Scalar.Integration.PilotBounds F e T)
    {M : ℝ} (hM : 1 ≤ M) (hGreen : QG.Scalar.Integration.SignedGreen F e M)
    (h : ∀ U, Canonical.GoodFamily e U → ExtractedMarks w e T factors S U)
    (D : Diamond e b z) (hK : IsCompact K) (hs : K ⊆ D.slab) :
    StationFlightLimit w T z K := by
  apply flight_station_of_subseq w hF T z K
  intro g hg L t hL hp ht
  obtain ⟨r,σ,a,hr,hσ,hm,ha,hlim⟩ := flight_dates hPilot D hK hs hg ht
  let d : History := [(z,r)]
  let k (n : ℕ) : History := [(z,t (σ n))]
  have hU : Canonical.GoodFamily e {d} := Or.inr ⟨d,hr,rfl⟩
  have hL' := hL.comp hσ.tendsto_atTop
  obtain ⟨φ,hφ,hFit⟩ := h {d} hU 1 (by rintro _ rfl; rfl)
    (L ∘ σ) (fun _ => d) k hL' (fun n => hp (σ n)) (fun _ => mem_singleton _) hm
  obtain ⟨C,hC,hBound⟩ := markedInverseBound_of_signedGreen e T hT hM hGreen hU
  obtain ⟨y,_,_,hReturn⟩ := flight_returned (z := fun _ => z) (t := t ∘ σ ∘ φ)
    (d := fun _ => d) hx hF orders hAssigned hProtect hLow hT hU
    (hL'.comp hφ.tendsto_atTop) (fun n => hp (σ (φ n))) (fun _ => mem_singleton _)
    (fun n => hm (φ n)) hC (fun n => hBound d (mem_singleton _) _ (hm (φ n))) hFit
  let f (n : ℕ) := (T (k (φ n))).direct g
  have hf (n : ℕ) : Amplitude (f n) := mapValid (T _).continuous.1 hg
  refine ⟨σ ∘ φ,fun n => cis (-2*L (σ (φ n))*(pairAmp (toAmp c (y n)) (f n)).im),
    hσ.comp hφ,fun _ => Complex.norm_exp_I_mul_ofReal _,?_⟩
  intro v
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine (hReturn f a hf ha (hlim.comp hφ.tendsto_atTop) v).congr fun n => ?_
  have he : x.F.D ((T (k (φ n))).inverse (f n)) = S.displacement g := by
    rw [hF]
    exact S.displacement_congr (mapValid (T _).continuous.2 (hf n)) hg
      ((T (k (φ n))).onto g hg).2
  rw [dist_eq_norm]
  exact congrArg (fun U : Unitary x.H x.H =>
    ‖(cis (-2*L (σ (φ n))*(pairAmp (toAmp c (y n)) (f n)).im) •
      (faceFlight w z (L (σ (φ n))) (t (σ (φ n)))).pull
        (unitaryOp (w.W (dilate (L (σ (φ n))) (f n))))) v - U v‖) he

set_option backward.isDefEq.respectTransparency false in
/-- Both station faces use this single return estimate. Only the registered cut orders, low
square and extracted marks of Volume II enter. -/
theorem flight_registered {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)
    (orders : QG.Scalar.Integration.RegisteredCutOrders (D.final F p o))
    (low : NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    (marks : ∀ U, Canonical.GoodFamily (D.background F p o) U →
      ExtractedMarks (D.field F p o) (D.background F p o) D.S
        (D.factors F p o) completedSectors U)
    (d : Diamond (D.background F p o) b z) (hK : IsCompact K) (hs : K ⊆ d.slab) :
    StationFlightLimit (D.field F p o) D.S z K := by
  have assigned : Assigned (D.final F p o) (D.factors F p o) :=
    (F.finalLaws.registeredAssignment p o (QG.Scalar.Integration.registeredFactors F p o) rfl rfl).1.2.2
  exact flight_station (x := D.final F p o) (w := D.field F p o) (e := D.background F p o)
    (T := D.S) (factors := D.factors F p o) (F := Geometry.solveEinsteinFlow c)
    (A := lateShear c) (S := completedSectors) (B := whiteBasis) (b := b) (z := z)
    rfl rfl orders assigned (D.centres F p o le_rfl) low D.linearizes
    ⟨D.pilot.size,D.pilot.time,D.pilot.singletons,D.pilot.intervals,D.pilot.hessian⟩ D.greenPos
    (D.green (D.background F p o) rfl rfl le_rfl le_rfl le_rfl) marks d hK hs

end QG.Scalar.Fields
