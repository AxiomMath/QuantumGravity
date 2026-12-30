import QG.Scalar.Dynamics.Radiation.Profiles.BroadColourUniform
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadPassage
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadMeeting

/-! The signed leading comparison at the physical meeting indices,
on the entire growing energy ball, before the outer partition. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Interval ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a)

variable {L R D : ℕ → ℝ} {j : ℕ → ℕ} {b : Bool} {t : ℝ}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy

local notation "CoreEnd" => Module.End ℂ EnergyCore

variable {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}

local notation "Auto" => Unitary completedHilbert completedHilbert

variable {y g : ℕ → ℝ → Amp} {α θ : ℕ → ℝ → ℝ} {V : ℕ → ℝ → Auto}

/-- Select a date on the signed segment at each index. The graph price
uses the same phase and leading flow, uniformly over all incident columns. -/
theorem broad_colour_comparison_at (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop)
    (hjL : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ L n^(102/100:ℝ))
    (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadColourLabels c W₀ L t y) (hV : BroadColourTransport c L t V)
    (hSol : ∀ᶠ n in atTop,
      BroadColourCentre cube Z.window δ a (j n) b (L n) t (y n) (g n) (α n) ∧
      BroadLeadingColour cube Z.window δ a (j n) b (L n) t (F b) (y n) (g n) (α n) (V n))
    (hθ : ∀ᶠ n in atTop, BroadColourPhase c (L n) t (y n) (g n) (α n) (θ n))
    (G : ∀ n, BroadRawGroup Y true b (j n))
    (q : ℕ → ℝ) (hq : ∀ n, q n ∈ uIcc 0 t) :
    let A : ℕ → ℝ → Auto := fun n s =>
      pulseLabFrame (base c) completedSectors (L n) (broadLabel c (L n) (y n) s)
    BroadComparison (base c) L
      (fun n => ((A n 0).trans ((G n).flow ((-1/c.hbar)*q n))).trans (A n (q n)).symm)
      (fun n => broadPhased (V n (q n)) (θ n (q n))) := by
  intro A
  have hTransport : BroadTransport (base c) L (fun n => broadPhased (V n (q n)) (θ n (q n))) :=
    broad_transport_congr (θ := fun n => θ n (q n)) (hV id tendsto_id q hq)
      (.of_forall fun _ _ => rfl)
  apply broad_comparison_joint hL hTransport
  intro φ hφ R D v hIn hCount _ ξ hξ
  have hScale := hL.comp hφ
  have hU := BroadInputs.colourUniform Y (v := v) hF hScale (hj.comp hφ)
    (hφ.eventually hjL) hδ ha (hy.comp hφ) (hV.comp hφ) hIn (half_pos hξ)
  filter_upwards [hφ.eventually hSol,hφ.eventually hθ,hU,hIn.1,hScale.eventually_ge_atTop 1,
    hScale.eventually (broad_drift_price t (-1/c.hbar) hξ)]
    with n hSol hPhase uniform hR hl hPrice
  obtain ⟨hCentre,hLead⟩ := hSol
  have hSub := uIcc_subset_uIcc_left (hq (φ n))
  have hCentre' : BroadColourCentre cube Z.window δ a (j (φ n)) b (L (φ n)) (q (φ n))
      (y (φ n)) (g (φ n)) (α (φ n)) :=
    { regular := hCentre.regular
      symbol := fun s hs => hCentre.symbol s (hSub hs)
      rate := hCentre.rate.mono hSub
      speed := hCentre.speed.mono hSub
      derivative := fun s hs => hCentre.derivative s (hSub hs)
      weighted := fun s hs => hCentre.weighted s (hSub hs)
      weightedDerivative := fun s hs => hCentre.weightedDerivative s (hSub hs) }
  have hLead' : BroadLeadingColour cube Z.window δ a (j (φ n)) b (L (φ n)) (q (φ n))
      (F b) (y (φ n)) (g (φ n)) (α (φ n)) (V (φ n)) :=
    ⟨hLead.1,fun s hs => hLead.2 s (hSub hs)⟩
  have hPhase' : BroadColourPhase c (L (φ n)) (q (φ n)) (y (φ n)) (g (φ n))
      (α (φ n)) (θ (φ n)) :=
    ⟨hPhase.1,fun s hs => hPhase.2 s (hSub hs)⟩
  have hTime : |q (φ n)| ≤ |t| := by
    simpa only [sub_zero] using abs_sub_le_of_uIcc_subset_uIcc hSub
  have hD := (norm_nonneg _).trans hR.2.2
  let ε := |(-1/c.hbar:ℝ)| * (2*(L (φ n)^(-93/100:ℝ)*R n^(3/2:ℝ)*(L (φ n)^(ξ/2)*D n)))
  have hε : 0 ≤ ε := by
    dsimp only [ε]
    positivity [zero_le_one.trans hl,zero_le_one.trans hR.1,hD]
  have hBound := hLead'.bound hCentre' hPhase' (G (φ n)).stone (hCount n) (ε := ε)
    (fun s hs u hInput hN hl hf Q v' hQ hd =>
      uniform (s,u) ⟨hSub hs,hInput⟩ hN hl hf b (α (φ n) s) (g (φ n) s) Q v' hQ hd (G (φ n)))
  exact hBound.trans ((mul_le_mul_of_nonneg_right hTime hε).trans
    (hPrice (zero_le_one.trans hR.1) hD))

/-- The same phase, leading propagator and colour solution work on
every incident graph column. The final price contains no count factor. -/
theorem broad_colour_comparison (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop)
    (hjL : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ L n^(102/100:ℝ))
    (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadColourLabels c W₀ L t y) (hV : BroadColourTransport c L t V)
    (hSol : ∀ᶠ n in atTop,
      BroadColourCentre cube Z.window δ a (j n) b (L n) t (y n) (g n) (α n) ∧
      BroadLeadingColour cube Z.window δ a (j n) b (L n) t (F b) (y n) (g n) (α n) (V n))
    (hθ : ∀ᶠ n in atTop, BroadColourPhase c (L n) t (y n) (g n) (α n) (θ n))
    (G : ∀ n, BroadRawGroup Y true b (j n)) :
    let A : ℕ → ℝ → Auto := fun n s =>
      pulseLabFrame (base c) completedSectors (L n) (broadLabel c (L n) (y n) s)
    BroadComparison (base c) L
      (fun n => ((A n 0).trans ((G n).flow ((-1/c.hbar)*t))).trans (A n t).symm)
      (fun n => broadPhased (V n t) (θ n t)) :=
  broad_colour_comparison_at Y hF hL hj hjL hδ ha hy hV hSol hθ G (fun _ => t)
    (fun _ => right_mem_uIcc)

/-- The meeting need only tend to infinity with an upper bound linear
in the scale. The energy divided by the scale can tend to zero. -/
theorem broad_colour_transfer (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hL : Tendsto L atTop atTop) {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) {A : ℝ}
    (hA : 0 < A) (hu : ∀ᶠ n in atTop, d n ≤ A * L n)
    (hm : ∀ᶠ n in atTop, d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n)
    (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadColourLabels c W₀ L t y) (hV : BroadColourTransport c L t V)
    (hSol : ∀ᶠ n in atTop,
      BroadColourCentre cube Z.window δ a (j n) b (L n) t (y n) (g n) (α n) ∧
      BroadLeadingColour cube Z.window δ a (j n) b (L n) t (F b) (y n) (g n) (α n) (V n))
    (G : ∀ n, BroadRawGroup Y true b (j n)) :
    BroadTransfer (base c) completedSectors L (fun n => broadLabel c (L n) (y n) 0)
      (fun n => broadLabel c (L n) (y n) t)
      (fun n => (G n).flow ((-1/c.hbar)*t)) := by
  obtain ⟨hj,hRadius⟩ := broad_meeting_radii hL hd hA hu hm
  have hEdge : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ L n^(102/100:ℝ) := by
    filter_upwards [hRadius,hL.eventually_ge_atTop 1] with n hR hl
    exact hR.1.trans (Real.rpow_le_rpow_of_exponent_le hl (by norm_num))
  let θ (n : ℕ) := if h : BroadColourCentre cube Z.window δ a (j n) b (L n) t
      (y n) (g n) (α n) then h.phase.choose else 0
  have hθ : ∀ᶠ n in atTop, BroadColourPhase c (L n) t (y n) (g n) (α n) (θ n) := by
    filter_upwards [hSol] with n hn
    simpa only [θ,dite_eq_left hn.1] using hn.1.phase.choose_spec
  exact ⟨_,broad_colour_comparison Y hF hL hj hEdge hδ ha hy hV hSol hθ G⟩

end QG.Scalar.Dynamics.Radiation
