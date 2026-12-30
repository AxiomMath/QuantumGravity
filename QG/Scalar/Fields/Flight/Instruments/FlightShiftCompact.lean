import QG.Canonical.StationFlags
import QG.Scalar.Fields.Flight.Instruments.FlightCompact
import QG.Scalar.Fields.Operators.ShiftPlane

/-! Simultaneous compact extraction of the amplitude axes of a canonical frame. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields
open QG.ScalarModel QG.Boson
open QG.Canonical.StationFlags (AxisIndex)

set_option autoImplicit false

/-- A sequence of skew frames whose axes belong to a compact family admits
a subsequence converging in the amplitude norm to a skew frame. -/
theorem flight_shift_compact {ι : Type} [Fintype ι]
    (f : ℕ → AxisIndex ι → Amp)
    (hf : ∀ n, Shift (fun i => f n (i,false)) (fun i => f n (i,true)))
    {K : Set Amp} (hK : IsCompact (ampLp '' K))
    (hV : ∀ a ∈ K, Amplitude a) (hm : ∀ n j, f n j ∈ K) :
    ∃ g : AxisIndex ι → Amp, Shift (fun i => g (i,false)) (fun i => g (i,true)) ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ j, Tendsto (fun n => normAmp (f (σ n) j - g j)) atTop (𝓝 0) := by
  let S : Set (AxisIndex ι → RealFrameAmbient) := {u | ∀ j, u j ∈ ampLp '' K}
  have hS : IsCompact S := isCompact_pi_infinite fun _ => hK
  let u (n : ℕ) (j : AxisIndex ι) := ampLp (f n j)
  have hu (n : ℕ) : u n ∈ S := fun j => Set.mem_image_of_mem ampLp (hm n j)
  obtain ⟨v, hv, σ, hσ, hLim⟩ := hS.tendsto_subseq hu
  have hRep (j : AxisIndex ι) : ∃ a ∈ K, ampLp a = v j := hv j
  choose g hg hLift using hRep
  have hValid (j : AxisIndex ι) : Amplitude (g j) := hV _ (hg j)
  have hSeqValid (j : AxisIndex ι) (n : ℕ) : Amplitude (f (σ n) j) := hV _ (hm (σ n) j)
  have hLp (j : AxisIndex ι) :
      Tendsto (fun n => ampLp (f (σ n) j)) atTop (𝓝 (ampLp (g j))) := by
    rw [hLift j]
    exact tendsto_pi_nhds.mp hLim j
  have hIm (j k : AxisIndex ι) :
      Tendsto (fun n => (pairAmp (f (σ n) j) (f (σ n) k)).im) atTop
        (𝓝 (pairAmp (g j) (g k)).im) :=
    (Complex.continuous_im.tendsto _).comp
      (pair_tendsto (hSeqValid j) (hSeqValid k) (hValid j) (hValid k) (hLp j) (hLp k))
  refine ⟨g, ⟨fun i => ⟨hValid (i,false), hValid (i,true)⟩, ?_⟩, σ, hσ,
    fun j => (ampLp_tendsto (hSeqValid j) (hValid j)).mp (hLp j)⟩
  intro i j
  refine ⟨tendsto_nhds_unique (hIm (i,false) (j,false))
      (tendsto_const_nhds.congr fun n => ((hf (σ n)).2 i j).1.symm),
    tendsto_nhds_unique (hIm (i,true) (j,true))
      (tendsto_const_nhds.congr fun n => ((hf (σ n)).2 i j).2.1.symm),
    tendsto_nhds_unique ((hIm (i,false) (j,true)).const_mul 2)
      (tendsto_const_nhds.congr fun n => ((hf (σ n)).2 i j).2.2.symm)⟩

end QG.Scalar.Fields
