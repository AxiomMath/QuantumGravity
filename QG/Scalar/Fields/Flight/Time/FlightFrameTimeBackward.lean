import QG.Scalar.Fields.Flight.Time.FlightFrameTimeGeneratorRow
import QG.Scalar.Fields.Flight.Time.FlightFrameTimePlancherel
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeWindowJets
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeRays
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeTravel
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesPropagation

/-! A Fourier packet launched at any short signed date returns to
the initial slice with arbitrarily many moments and arbitrarily small
algebraic generator defect. The slots are the raw Cartesian slots. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology ContDiff Matrix InnerProductSpace SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Measurements.Stations
open Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Geometry QG.Geometry.Hamiltonian

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

local notation "Time" => Param × ℝ
local notation "Sym" => Space3 → Space3 → ℂ
local notation "Poly" => MvPolynomial Axis ℂ
local notation "Env" => 𝓢(Space3, ℂ)
local notation "coeff " h:arg p:arg => AddMonoidAlgebra.coeff p h

variable {c : Constants} {F : EinsteinFlow c} {χ : Test} {T R : ℝ}
  {I K : Set (Time)} {N : ℕ}
  {G : Component → Component → Fin (N+1) → Time → Sym}

theorem flight_frame_time_backward (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hF : FlightFrameDegree I 1 (flightFrameFrequency F χ) (fun k => (‖k‖:ℂ)))
    (hG : ∀ i j r, FlightFrameSeparable I (G i j r) 0)
    (hT : 0 < T) (hR : 1 ≤ R) (m M n : ℕ) (B : ℝ) :
    ∃ L ≥ (1:ℝ), ∀ᶠ l : ℝ in atTop, ∀ θ, FlightFrameTimeRays F χ θ T R →
      ∀ s : ℝ, |s| < T → (∀ t ∈ Icc (-T) T, (θ,s+t) ∈ K) →
      ∀ y p : Space3, ‖y‖ ≤ 1 → 3/4 ≤ ‖p‖ → ‖p‖ ≤ 1 →
      ∀ u : ℕ → Component → Poly,
      (∀ i ≤ m, ∀ j, (u i j).totalDegree ≤ n+i*(m+2) ∧ ∀ h, ‖coeff h (u i j)‖ ≤ B) →
      ∃ z, FlightFrameTimePath F χ G θ s L l m M z ∧
        ∃ (q : ℕ → Component → Poly) (f : Component → Env),
          (∀ i ≤ m, q i = u i) ∧
          (∀ j x, f j x = pilotGrazingSeries l y p (Complex.I • 1) q m j x) ∧
          z 0 = fun j => (faceFlatComplexFourier (f j)).toLp 2 volume := by
  obtain ⟨A,hA,window⟩ := flight_frame_time_window_jets hI hK hKI hF.sep hG
  let R' := max R B
  have hR' : R ≤ R' := le_max_left _ _
  obtain ⟨D,hD,S,hS,solve⟩ := pilotGrazingSeries_propagation Component n m 0 0
    (c := 1) zero_lt_one (hR.trans hR') hT 0 (V := 2) zero_le_two A hA
  obtain ⟨C,hC,price⟩ := flight_frame_moment_series S m M
  obtain ⟨U,hU,transform⟩ := flight_frame_time_plancherel
  let L := max C D
  have hCL : C ≤ L := le_max_left _ _
  have hDL : D ≤ L := le_max_right _ _
  refine ⟨L,hC.trans hCL,?_⟩
  filter_upwards [window,eventually_ge_atTop (1:ℝ)] with l jets hl
  intro θ rays s hs hK' y p hy hp hp' u hu
  obtain ⟨Y,P,v,w,A₀,B₀,C₀,Z,hY,hP,hZ,hBC,ray⟩ := rays s hs.le y p hy hp hp'
  let date := fun t : ℝ => (θ,s+t)
  let F₀ := fun t => flightFrameWindowAt (flightFrameFrequency F χ (date t)) (Y t,P t)
  let G₀ := fun (t : ℝ) i j => flightFrameWindowSeries l (fun r => G i j r (date t)) (Y t,P t)
  have hd : ContinuousOn date (Icc (-T) T) :=
    continuousOn_const.prodMk (continuousOn_const.add continuousOn_id)
  have hY' : ContinuousOn Y (Icc (-T) T) :=
    fun t ht => (ray t ht).2.2.1.continuousAt.continuousWithinAt
  have hP' : ContinuousOn P (Icc (-T) T) :=
    fun t ht => (ray t ht).2.2.2.1.continuousAt.continuousWithinAt
  obtain ⟨hConst,hCoeff,hBound⟩ :=
    jets (B := B₀) hd hK' hY' hP' (fun i j => (hBC i j).1)
  obtain ⟨q,hq,f,f',series⟩ := solve hl Y P v w F₀ G₀ A₀ B₀ C₀ Z u
    (fun t ht => (ray t ht).2.1) hBC hConst (fun i _ => hCoeff m i) (by
      intro t ht
      obtain ⟨_,_,hdY,hdP,jet,hsym,hZsym,bound,hRate,hImag⟩ := ray t ht
      obtain ⟨h₁,h₂⟩ := hBound t ht 1 m
      refine ⟨hdY,hdP,h₁,h₂,jet,hsym,hZsym,?_,hRate,hImag⟩
      intro i j
      obtain ⟨b,c,z⟩ := bound i j
      exact ⟨b.trans hR',c.trans hR',z.trans hR'⟩) (by
        intro i hi j
        obtain ⟨hdeg,hc⟩ := hu i hi j
        exact ⟨hdeg,fun a => (hc a).trans (le_max_right ..)⟩)
  let z := fun t a => U (f a t)
  have hZero : (0:ℝ) ∈ Ioo (-T) T := ⟨neg_lt_zero.mpr hT,hT⟩
  refine ⟨z,?_,?_⟩
  · intro t ht
    have ht' : t ∈ Ioo (-T) T := ordConnected_Ioo.uIcc_subset hZero
      (abs_lt.mp (by rwa [abs_neg] : |-s| < T)) ht
    have hc := Ioo_subset_Icc_self ht'
    obtain ⟨g,hg,fit⟩ := series t ht'
    choose D₀ hD₀ herr using fun a => (fit a).2.1
    choose b hb _ hf _ using fun a => (fit a).2.2
    have he : z t = fun j => (faceFlatComplexFourier (b j)).toLp 2 volume :=
      funext fun a => hU (hb a)
    have hSem (i) (hi : i ≤ m) (a) := (hg i hi a).2
    obtain ⟨h₁,h₂⟩ := hBound t hc 1 m
    obtain ⟨b',hb',hGen⟩ := flight_frame_time_generator_row hI hF.sep hG (hKI (hK' t hc))
      hl zero_lt_one hA hS hSem hf h₁ h₂
    have hEq : (fun j => U (D₀ j)) = flightFrameGeneratorOp l (flightFrameFrequency F χ (date t))
        (fun i j r => G i j r (date t)) (z t) := by
      rw [he,← hGen]
      refine funext fun j => hU ?_
      filter_upwards [hD₀ j] with x hx
      exact hx.trans (hb' j x).symm
    obtain ⟨z',hz,hres⟩ := transform (u := f) (v := fun a => f' a t) (D := D₀)
      (mul_nonneg (zero_le_one.trans hD) (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hl)) _))
      (fun a => (fit a).1) herr
    refine ⟨P t,(ray t hc).1,(ray t hc).2.1,?_,z',hz,?_⟩
    · intro j
      rw [he]
      exact (price hl (Y t) (P t) (fun i => g i j) (b j)
        (fun i hi => hSem i hi j) (hf j)).mono hCL
    · change ‖z' + Complex.I • (fun j => U (D₀ j))‖ ≤ D * (l⁻¹)^(m+1) at hres
      rw [hEq] at hres
      exact hres.trans (mul_le_mul hDL (pow_le_pow_of_le_one
        (inv_nonneg.mpr (zero_le_one.trans hl)) (inv_le_one_of_one_le₀ hl) (Nat.le_succ _))
          (by have := zero_le_one.trans hl; positivity) (zero_le_one.trans (hC.trans hCL)))
  · obtain ⟨_,_,fit⟩ := series 0 hZero
    choose b hb hseries _ _ using fun a => (fit a).2.2
    rw [hY,hP,hZ] at hseries
    exact ⟨q 0,b,fun i hi => (hq i hi).1,hseries,funext fun i => hU (hb i)⟩

end QG.Scalar.Fields
