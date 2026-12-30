import QG.Scalar.Fields.Flight.Corrections.FlightFrameLeading
import QG.Scalar.Fields.Flight.Screen.FlightFrameRegular
import QG.Scalar.Fields.Flight.Screen.FlightFrameFloor
import QG.Scalar.Fields.Flight.Corrections.FlightFrameHalo

/-! Uniform spectra of the leading logarithm on the full spatial slice
for compact subsets of the positive parameter and signed date domain. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Geometry
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

/-- The coefficient off the origin determines the screened logarithm.
At the origin the operator uses its continuous Fourier representative. -/
def FlightFrameLogAt (B : SeedBox e hχ b τ center) (θ : Param) (t D : ℝ) (A : FrameOp) : Prop :=
  let lam := fun z : Space3 => (B.A θ).ψ (t,‖z‖)^4
  (∀ z : Space3, z ≠ 0 → 0 < lam z) ∧
  ∃ d : Component → Space3 → ℂ, (∀ a, Measurable (d a) ∧ Integrable (d a)) ∧
    (∀ a z, z ≠ 0 → radialAngularInverse (d a) z =
      ((flightFrameScale a * Real.log (lam z) : ℝ) : ℂ)) ∧
    (∀ a, ∀ j : ℕ, j ≤ 8 →
      let g := fun k : Space3 => (1+b*‖k‖)^j * ‖d a k‖
      Integrable g ∧ lpNorm g 1 volume ≤ D) ∧
    FlightFrameKernel d A ∧ flightFramePart (A,A) = A

theorem FlightFrameLogAt.mono {B : SeedBox e hχ b τ center} {θ : Param} {t D H : ℝ}
    {A : FrameOp} (h : FlightFrameLogAt B θ t D A) (hDH : D ≤ H) :
    FlightFrameLogAt B θ t H A := by
  obtain ⟨hl,d,hd,he,hw,hA,hPart⟩ := h
  exact ⟨hl,d,hd,he,fun a j hj => ⟨(hw a j hj).1,(hw a j hj).2.trans hDH⟩,hA,hPart⟩

theorem FlightFrameSlice.at_zero {B : SeedBox e hχ b τ center} {θ : Param} {D : ℝ}
    {A : FrameOp} (h : FlightFrameSlice B θ D A) :
    FlightFrameLogAt B θ 0 D A := by
  obtain ⟨hl,_,hp,d,hd,he,hw,hA,hPart⟩ := h
  exact ⟨fun z hz => (zero_lt_one.trans_le (hl z)).trans_eq (hp z hz),d,hd,
    fun a z hz => by rw [he,hp z hz],hw,hA,hPart⟩

theorem FlightFrameLogAt.factor {B : SeedBox e hχ b τ center} {θ : Param} {t D : ℝ}
    {A : FrameOp} (h : FlightFrameLogAt B θ t D A) (hD : 0 ≤ D) :
    FlightFrameFactor b (‖radialAngularFactor‖*D) (A,A) ∧ flightFramePart (A,A) = A := by
  obtain ⟨_,d,hd,_,hw,hA,hPart⟩ := h
  obtain ⟨A',hA',_,hFactor⟩ := flight_frame_compression B.spans.1.le hD d
    (fun a => (hd a).1) (fun a => (hd a).2) hw
  have he : A' = A := by
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    apply frameRep_ext
    filter_upwards [hA' v,hA v] with k ha hb
    exact ha.trans hb.symm
  exact ⟨he ▸ hFactor,hPart⟩

/-- The same constants hold with all Euclidean space in each fibre,
including the centre and spatial infinity. -/
theorem flight_frame_slab (B : SeedBox e hχ b τ center) (E : StationaryEnergy c)
    (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {K : Set (Param × ℝ)} (hK : IsCompact K)
    (hIn : K ⊆ (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ Ioo (-τ) τ) :
    ∃ δ > (0:ℝ), ∃ D ≥ (0:ℝ), ∀ q ∈ K,
      let y := e.flow (energyData c (B.z q.1)) q.2
      let a := e.lift y
      (∀ z, spatialMetric c y a z = (1+a.1.1 z) • (1:Mat3)) ∧
      (∀ z, δ ≤ 1+a.1.1 z ∧ δ ≤ 1+a.2.1 z) ∧
      ∃ A : FrameOp, FlightFrameLogAt B q.1 q.2 D A := by
  let U := (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ Ioo (-τ) τ
  have hU : IsOpen U := (B.opened.inter (isOpen_lt continuous_const continuous_fst)).prod isOpen_Ioo
  let Y (q : Param × ℝ) := e.flow (energyData c (B.z q.1)) q.2
  let a (q : Param × ℝ) := e.lift (Y q)
  let f (q : Param × ℝ) := (a q).1.1
  obtain ⟨hReg,hSmooth⟩ := flight_frame_regular B
  have hBall (q) (hq : q ∈ U) : inBall E.radius (Y q) ∧ SmoothEnergy (Y q) :=
    ⟨⟨(hReg q hq).1.1,(hReg q hq).1.2.trans_le hRadius⟩,(hReg q hq).2⟩
  have hWords (s : AuxiliarySlot) (l : List Axis) :
      ∃ u : Param × ℝ → ScalarCompletion 2, ContinuousOn u K ∧ ∀ q ∈ K,
        spatialDerivative (auxiliarySlot (a q) s) l =
          ⇑(scalarDerivativeBCF [] (by simp) (u q)) := by
    obtain ⟨u,hu,he⟩ := flight_frame_orbit E hU hBall hSmooth s l
    refine ⟨u,hu.mono hIn,fun q hq => ?_⟩
    dsimp only [a]
    rw [hLift]
    exact he q (hIn hq)
  have hSlot (q) (hq : q ∈ K) (s : AuxiliarySlot) :=
    (e.constrained _ (hReg q (hIn hq)).1 (hReg q (hIn hq)).2).1.regular _
      (auxiliarySlot_mem (a q) s)
  have hHalo (q) (hq : q ∈ K) := flight_frame_halo B q.1 (hIn hq).2
  obtain ⟨δ,hδ,hFloor⟩ := flight_frame_floor (f := f) hK (hWords (false,none) [])
    (fun q hq => (hSlot q hq (false,none)).2.1) (fun q hq z => ((hHalo q hq).2.1 z).1)
  obtain ⟨μ,hμ,hLapse⟩ := flight_frame_floor (f := fun q => (a q).2.1) hK (hWords (true,none) [])
    (fun q hq => (hSlot q hq (true,none)).2.1) (fun q hq z => ((hHalo q hq).2.1 z).2)
  obtain ⟨M,hM,hJets⟩ := flight_frame_jets (f := f) hK (hWords (false,none))
  obtain ⟨C,hC,hLog⟩ := flight_frame_log hM hδ
  obtain ⟨D,hD,hSpec⟩ := flight_frame_spectrum B.spans.1.le hC
  refine ⟨min δ μ,lt_min hδ hμ,D,hD,?_⟩
  intro q hq y a'
  refine ⟨(hHalo q hq).1,fun z => ⟨(min_le_left ..).trans (hFloor q hq z),
    (min_le_right ..).trans (hLapse q hq z)⟩,?_⟩
  have hf : ∀ n : ℕ, ContDiff ℝ n (f q) := (hSlot q hq (false,none)).1
  have hEnd : Tendsto (f q) (Bornology.cobounded Space3) (𝓝 0) := (hSlot q hq (false,none)).2.1
  have hPos (z) := hδ.trans_le (hFloor q hq z)
  have hs : ContDiff ℝ 2 (fun z => Real.log (1 + f q z)) :=
    (contDiff_const.add (hf 2)).log (fun z => (hPos z).ne')
  have hLim : Tendsto (fun z => Real.log (1 + f q z)) (Bornology.cobounded Space3) (𝓝 0) := by
    have hl : Tendsto (fun z => 1 + f q z) (Bornology.cobounded Space3) (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add hEnd
    simpa only [Real.log_one] using hl.log one_ne_zero
  have hScale (j : Component) : |flightFrameScale j| ≤ 1 := by
    cases j <;> norm_num [flightFrameScale]
  have h (j : Component) := hLog hf (hFloor q hq) (hJets q hq) (flightFrameScale j) (hScale j)
  choose d hd hi hPhys hGraph using fun j =>
    hSpec (f := fun z => flightFrameScale j * Real.log (1 + f q z))
      (contDiff_const.mul hs) (by simpa only [mul_zero] using hLim.const_mul (flightFrameScale j))
      (h j).1 (h j).2
  obtain ⟨A,hA,hPart,_⟩ := flight_frame_compression B.spans.1.le hD d hd hi hGraph
  have hRead (z : Space3) (hz : z ≠ 0) : 1 + f q z = (B.A q.1).ψ (q.2,‖z‖)^4 :=
    ((hHalo q hq).2.2 z hz).1
  exact ⟨A,fun z hz => (hPos z).trans_eq (hRead z hz),d,fun j => ⟨hd j,hi j⟩,
    fun j z hz => by rw [hPhys,hRead z hz],hGraph,hA,hPart⟩

end QG.Scalar.Fields
