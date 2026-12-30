import QG.Boson.SmoothFamily
import QG.Cutoffs.FlightLimit

/-! Energy and cutoff flights preserve smooth parameter families. -/

noncomputable section
open scoped Topology

namespace QG.Boson
open ScalarModel
open QG.Spectral (powerOne powerProduct continuousBoundedOrbit)

variable {H : Hilbert} {A : Spectrum H} {ι : Type} [TopologicalSpace ι] {x : ι → H.E}

theorem SmoothFamily.energy (ha : A.nonnegative) (hx : SmoothFamily A x) :
    ∃ y : ι → H.E, SmoothFamily A y ∧ ∀ i, Graph A.operator (x i) (y i) := by
  obtain ⟨u, _, hu⟩ := hx 1
  have hgu (i : ι) : Graph (A.power 1) (x i) (u i) := by
    simpa only [Nat.cast_one] using hu i
  have hs : SmoothFamily A u := by
    intro m
    obtain ⟨v, hv, hgv⟩ := hx (1 + m)
    refine ⟨v, hv, fun i => (powerProduct ha (hgu i) m (v i)).mpr ?_⟩
    simpa only [Nat.cast_add, Nat.cast_one] using hgv i
  refine ⟨fun i => u i + (-1 : ℂ) • x i, hs.add (hx.const_smul (-1)), fun i => ?_⟩
  apply (powerOne A _ _).mp
  simpa only [neg_one_smul, ← sub_eq_add_neg, sub_add_cancel] using hgu i

private theorem continuous_flight_family {hbar : ℝ} (D : Dynamics H hbar)
    {z : ι → Cutoffs.Date} {t : ι → ℝ} {v : ι → H.E}
    (hz : Continuous z) (ht : Continuous t) (hv : Continuous v) :
    Continuous (fun i => Cutoffs.flight D (z i) (t i) (v i)) := by
  let f (p : Cutoffs.Date × ℝ) := Cutoffs.flightFactor p.1 hbar p.2
  have hf : Continuous (Function.uncurry f) := by
    unfold f Function.uncurry Cutoffs.flightFactor
    fun_prop
  have hOrbit (w : H.E) : Continuous (fun p : Cutoffs.Date × ℝ => Cutoffs.flight D p.1 p.2 w) := by
    unfold Cutoffs.flight
    exact continuousBoundedOrbit D.energy w hf (c := 1) zero_le_one
      (fun p : Cutoffs.Date × ℝ => Cutoffs.flightBound p.1 hbar p.2)
  refine continuous_iff_continuousAt.mpr fun i => Recognition.movingInput
    (fun j => Cutoffs.flightNorm D (z j) (t j)) (fun w => ?_) (hv.tendsto i)
  exact ((hOrbit w).comp (hz.prodMk ht)).tendsto i

theorem SmoothFamily.flight {hbar : ℝ} {D : Dynamics H hbar} (hx : SmoothFamily D.energy x)
    {z : ι → Cutoffs.Date} {t : ι → ℝ} (hz : Continuous z) (ht : Continuous t) :
    SmoothFamily D.energy (fun i => Cutoffs.flight D (z i) (t i) (x i)) := by
  intro m
  obtain ⟨y, hy, hxy⟩ := hx m
  exact ⟨fun i => Cutoffs.flight D (z i) (t i) (y i), continuous_flight_family D hz ht hy,
    fun i => (Cutoffs.flightPower (hxy i) (z i) (t i)).1⟩

end QG.Boson
