import QG.Scalar.Fields.Flight.Time.FlightFrameTimeFlow

/-! The scalar pairing transported from a physical observation date
to the initial slice along a Fourier packet with controlled defect. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Measurements.Stations Metric

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Mat" => Matrix Component Component ℂ
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Factor" => (FrameOp) × (FrameOp)

open scoped InnerProductSpace

set_option backward.isDefEq.respectTransparency false

local notation "Cut" => amplitudeSpace →L[ℝ] RealFrameAmbient

variable {c : Constants} {χ : Test} {F : EinsteinFlow c}
  {n N : ℕ} {I : Set (Time)} {p : Time → Function3}
  {P : Fin n → Time → Space3 → Space3 → Mat}
  {g : Fin n → Param → ℝ → Factor}
  {G : Component → Component → Fin (N+1) → Time → Symbol}
  {V : In} {U : Out} {θ : Param}

variable {x : Amp} {W : ℝ → FrameOp} {D σ : ℝ} {m M : ℕ}
  {s L l : ℝ} {u : ℝ → Slots}

/-- A Cartesian test launched at date s and run until date zero.
The parameter for the packet is elapsed signed time. -/
def FlightFrameTimePath (F : EinsteinFlow c) (χ : Test)
    (G : Component → Component → Fin (N+1) → Time → Symbol)
    (θ : Param) (s L l : ℝ) (m M : ℕ) (u : ℝ → Slots) : Prop :=
  ∀ t ∈ uIcc 0 (-s), ∃ k : Space3, 1/2 ≤ ‖k‖ ∧ ‖k‖ ≤ 2 ∧
    (∀ i, FlightFrameMoment l k M (u t i) L) ∧
    ∃ v : Slots, HasDerivAt u v t ∧
      let H := flightFrameGeneratorOp l (flightFrameFrequency F χ (θ,s+t))
        (fun i j a => G i j a (θ,s+t)) (u t)
      ‖v + Complex.I • H‖ ≤ L * (l⁻¹)^m

theorem FlightFrameTimeFlow.travel
    (h : FlightFrameTimeFlow F χ x V W G θ σ D m M)
    (hs : |s| ≤ σ) (hl : 2 ≤ l) (hL : 0 ≤ L)
    (path : FlightFrameTimePath F χ G θ s L l m M u)
    {v : Amp} (hv : AmpCore c v) :
    let Z := flightFrameTimeTest F x v (flightFrameTimeCut c l) V W
    ‖Z s (u 0) - Z 0 (u (-s))‖ ≤ 2 * (D * normAmp (toAmp c v) * L * (l⁻¹)^m) * |s| := by
  intro Z
  let f := fun t => Z (s+t) (u t)
  let A := D * normAmp (toAmp c v) * L * (l⁻¹)^m
  have rate (t) (ht : t ∈ uIcc 0 (-s)) :
      HasDerivWithinAt f (deriv f t) (uIcc 0 (-s)) t ∧ ‖deriv f t‖ ≤ 2*A := by
    have ht' : |s+t| ≤ σ := by
      rcases mem_uIcc.mp ht with ht | ht <;>
        exact abs_le.mpr ⟨by linarith only [ht.1,abs_le.mp hs,ht.2],
          by linarith only [ht.2,abs_le.mp hs,ht.1]⟩
    obtain ⟨k,hk,hk',hu,w,hw,defect⟩ := path t ht
    obtain ⟨bound,test⟩ := h _ ht' hl
    have hd : HasDerivAt (fun a : ℝ => s+a) 1 t := (hasDerivAt_id' t).const_add s
    obtain ⟨e,he,hder⟩ := (test k hk hk' hL).2 v hv rfl hd hw hu
    simp only [one_smul,Complex.ofReal_one,one_mul] at hder
    have hEq := hder.deriv
    change deriv f t = _ at hEq
    rw [hEq]
    refine ⟨hder.hasDerivWithinAt,?_⟩
    rw [two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ he)
    have hB : ‖Z (s+t)‖ ≤ D * normAmp (toAmp c v) := bound v hv
    refine ((Z (s+t)).le_opNorm _).trans ?_
    dsimp only [A]
    rw [mul_assoc (D * _)]
    exact mul_le_mul hB defect (norm_nonneg _) ((norm_nonneg _).trans hB)
  have hd := (convex_uIcc (𝕜 := ℝ) 0 (-s)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (rate t ht).1) (fun t ht => (rate t ht).2) right_mem_uIcc left_mem_uIcc
  simpa only [f,add_zero,add_neg_cancel,zero_sub,neg_neg,Real.norm_eq_abs] using hd

end QG.Scalar.Fields
