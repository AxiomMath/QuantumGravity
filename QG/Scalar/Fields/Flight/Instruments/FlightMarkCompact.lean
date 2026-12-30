import QG.Scalar.Fields.Flight.Instruments.FlightMarkCongr
import QG.Scalar.Fields.Flight.Instruments.FlightMarkReturn
import QG.Scalar.Fields.Flight.Instruments.FlightCompactOperators
import QG.Scalar.Fields.Flight.Instruments.FlightShiftCompact
import QG.Scalar.Measurements.Stations.Writing.StationMoveLimit
import QG.Scalar.Measurements.Stations.Writing.StationWeylSwitch
import QG.Scalar.Fields.Operators.StrongUnitaryComparison
import QG.Scalar.Scattering.Collision.Generators.StrongInteractionLimit

/-! Strong compactness of returned occupation tests with freely varying
physical frames, complements and intertwiners. -/

noncomputable section

open Filter Set
open scoped Topology Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Witness Recognition Canonical.StationFlags QG.Scalar.Measurements.Stations
open private tendsto_unitary_symm_apply from QG.Scalar.Fields.Operators.StrongUnitaryComparison

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} (w : Field x) {ι σ τ : Type}
    [Fintype ι] [Countable σ] [Countable τ] (e : (ι → ℕ) ≃ σ × τ)

def flightMarkOperators (D : Set Amp) (E : Set (Op (StationCountRegister σ))) :
    Set (Op x.H) :=
  {A | ∃ (T : OscFrame w ι) (G : StationColumnFactor T.toColumns e)
    (g : AxisIndex ι → Amp) (U : Unitary x.H x.H) (X : Op (StationCountRegister σ)),
    Shift (fun i => g (i,false)) (fun i => g (i,true)) ∧ (∀ j, g j ∈ D) ∧
    (∀ j (t : ℝ) v, w.W (t • axis T j) (U v) = U (x.F.D (t • g j) v)) ∧
    X ∈ E ∧ A = pullOp U (G.split.left.pull X)}

/-- Pull all tests back through one reference factor. A near-identity
ordinary change of frame then implements the subsequence on that factor. -/
theorem flight_mark_compact (a : Shear c) (S : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S basis)
    {D : Set Amp} (hD : IsCompact (ampLp '' D)) (hv : ∀ f ∈ D, Amplitude f)
    {E : Set (Op (StationCountRegister σ))} (hE : FlightCompactOperators E) :
    FlightCompactOperators (flightMarkOperators w e D E) := by
  obtain ⟨M,hM,hBound⟩ := hE.1
  constructor
  · refine ⟨M,hM,?_⟩
    rintro _ ⟨T,G,g,U,X,_,_,_,hX,rfl⟩
    exact (stationPullNorm _ _).trans ((pullNorm G.split.left.toOperation _).trans (hBound X hX))
  intro A hA
  choose T G g U X hg hm hU hX hEq using hA
  obtain ⟨f,hf,φ,hφ,hlim⟩ := flight_shift_compact g hg hD hv hm
  let B (n : ℕ) := (G 0).split.left.pull (X n)
  obtain ⟨C,ψ,hψ,hC⟩ := (hE.idle (G 0).split).2 (B ∘ φ)
    (fun n => mem_image_of_mem _ (hX (φ n)))
  let ρ := φ ∘ ψ
  obtain ⟨R,hR⟩ := flight_mark_return a S basis hx (T 0) f hf
  obtain ⟨W,hW,hMove⟩ := stationMoveLimit x f (g ∘ ρ) hf
    (Eventually.of_forall (fun n => hg (ρ n))) (fun j => (hlim j).comp hψ.tendsto_atTop)
  let V (n : ℕ) := (W n).symm.trans R
  have hV : ∀ᶠ n in atTop, ∀ j (t : ℝ) v, w.W (t • axis (T 0) j) (V n v) =
      V n (x.F.D (t • g (ρ n) j) v) := by
    filter_upwards [hW] with n hn j t v
    change w.W _ (R ((W n).symm v)) = R ((W n).symm _)
    rw [hR]
    apply congrArg R
    apply (W n).injective
    rw [hn, (W n).apply_symm_apply, (W n).apply_symm_apply]
    rfl
  let I : Unitary x.H x.H := LinearIsometryEquiv.refl ℂ _
  have hId (z : x.H.E) : Tendsto (fun n => W n z) atTop (𝓝 (I z)) := hMove z
  have hNorm (n : ℕ) : ‖B (ρ n)‖ ≤ M :=
    (pullNorm (G 0).split.left.toOperation _).trans (hBound _ (hX _))
  refine ⟨pullOp R C,ρ,hφ.comp hψ,fun v => ?_⟩
  have hVec : Tendsto (fun n => V n v) atTop (𝓝 (R v)) :=
    (R.continuous.tendsto v).comp (tendsto_unitary_symm_apply hId v)
  have hCol := Scattering.tendsto_apply_of_uniform_bound hNorm hVec (hC (R v))
  have hOut : Tendsto (fun n => pullOp (V n) (B (ρ n)) v) atTop (𝓝 (pullOp R C v)) :=
    unitary_tendsto_apply hId ((R.symm.continuous.tendsto _).comp hCol)
  apply hOut.congr'
  filter_upwards [hV] with n hn
  rw [hEq]
  exact DFunLike.congr_fun (flight_mark_congr hn (hU (ρ n)) (G 0) (G (ρ n)) (X (ρ n))) v

end QG.Scalar.Fields
