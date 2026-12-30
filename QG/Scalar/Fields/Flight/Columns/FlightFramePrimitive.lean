import QG.Scalar.Fields.Flight.Corrections.FlightFrameSeparableJet
import QG.Scalar.Geometry.Flow.SignedParameterIntegral

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : Set E}

theorem FlightFrameCoefficient.primitive {f : E × ℝ → Function3}
    (hf : FlightFrameCoefficient (I ×ˢ (univ : Set ℝ)) f) (hI : IsOpen I) :
    FlightFrameCoefficient (I ×ˢ (univ : Set ℝ))
      (fun t x => ∫ s in (0:ℝ)..t.2, f (t.1,s) x) := by

  obtain ⟨u, hu, he⟩ := hf
  let g (q : ((E × ℝ) × Space3) × ℝ) : (E × ℝ) × Space3 :=
    ((q.1.1.1, q.2), q.1.2)
  have hg : ContDiff ℝ ∞ g := by
    dsimp only [g]
    exact (contDiff_fst.fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd
  have hU : ContDiffOn ℝ ∞ (u ∘ g)
      ((((I ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set Space3))) ×ˢ (univ : Set ℝ)) :=
    hu.comp hg.contDiffOn fun q hq => ⟨⟨hq.1.1.1, mem_univ _⟩, mem_univ _⟩
  let U (q : (E × ℝ) × Space3) : ScalarCompletion 2 :=
    ∫ s in (0 : ℝ)..q.1.2, u ((q.1.1, s), q.2)
  refine ⟨U, ?_, ?_⟩
  · apply contDiffOn_infty.mpr
    intro n
    exact contDiffOn_signedParameterIntegral
      ((hI.prod isOpen_univ).prod isOpen_univ) isOpen_univ ordConnected_univ
      (contDiffOn_infty.mp hU n) contDiffOn_const contDiffOn_fst.snd
      (mapsTo_univ _ _) (mapsTo_univ _ _)
  · intro t ht x r
    have hSlice : Continuous (fun s : ℝ => u ((t.1, s), x)) :=
      (contDiffOn_univ.mp (hu.comp
        ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const).contDiffOn
        (fun s _ => ⟨⟨ht.1, mem_univ s⟩, mem_univ x⟩))).continuous
    change scalarValue r (∫ s in (0 : ℝ)..t.2, u ((t.1, s), x)) = _
    rw [← (scalarValue r).intervalIntegral_comp_comm (hSlice.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun s _ =>
      he (t.1, s) ⟨ht.1, mem_univ s⟩ x r

theorem FlightFrameSeparable.primitive {F : E × ℝ → Space3 → Space3 → ℂ}
    (hf : FlightFrameSeparable (I ×ˢ (univ : Set ℝ)) F 0) (hI : IsOpen I) :
    FlightFrameSeparable (I ×ˢ (univ : Set ℝ))
      (fun t x k => ∫ s in (0:ℝ)..t.2, F (t.1,s) x k) 0 := by
  classical
  obtain ⟨ι, hι, p, a, hp, ha, he⟩ := hf.decay
  refine ⟨ι, hι, fun i t x => ∫ s in (0 : ℝ)..t.2, p i (t.1, s) x,
    0, a, fun i => FlightFrameAtInfinity.vanishing ((hp i).primitive hI), ha, ?_, ?_⟩
  · intro t ht x k hk
    have hP (i : ι) : Continuous (fun s : ℝ => p i (t.1, s) x) :=
      (contDiffOn_univ.mp ((hp i).smooth.comp
        ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const).contDiffOn
        (fun s _ => ⟨⟨ht.1, mem_univ s⟩, mem_univ x⟩))).continuous
    have hInt (i : ι) : IntervalIntegrable (fun s : ℝ => (p i (t.1, s) x : ℂ) * a i k)
        volume 0 t.2 :=
      ((Complex.continuous_ofReal.comp (hP i)).mul continuous_const).intervalIntegrable _ _
    have hF : (fun s : ℝ => F (t.1, s) x k) =
        fun s => ∑ i, (p i (t.1, s) x : ℂ) * a i k :=
      funext fun s => he (t.1, s) ⟨ht.1, mem_univ s⟩ x k hk
    change (∫ s in (0 : ℝ)..t.2, F (t.1, s) x k) =
      ∑ i, (↑(∫ s in (0 : ℝ)..t.2, p i (t.1, s) x) : ℂ) * a i k
    rw [hF, intervalIntegral.integral_finsetSum (fun i _ => hInt i)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  · intro k hk
    simp

end QG.Scalar.Fields
