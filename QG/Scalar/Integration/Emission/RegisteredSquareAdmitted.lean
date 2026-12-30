import QG.Scalar.Integration.Emission.RegisteredAdmittedBand
import QG.Scalar.Integration.Experiments.RegisteredSquareCap

/-! A fixed square cap excludes the admitted bank uniformly before
the opening floor and physical table are selected. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical.PolygonView Canonical.EmissionSpace
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs)
open QG.Scalar.Microscopic.OpeningOccupiedRestrictions (AdmittedEnclosure)
open private closure_span_pairing_left from QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 4096

/-- The TT indices occur in every nonzero coefficient of the whole
placed vector, including sectors carrying the optional scalar. -/
private theorem placed_high_leg {c : Constants} {x : Realized c}
    {s : IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape}
    {f : ℝ → Shape41 → ℂ} {F : Mat3 × Space3 → x.H.E} {v : x.H.E} {R : ℝ}
    (hR : R ≤ (r s.1) ^ (4/5 : ℝ)) (hv : Placed x A f F v) :
    Canonical.BodyPlacement.Supported x v (fun _ k _ => ∃ i, R ≤ frequency c (k i)) := by
  classical
  intro n
  filter_upwards [hv.1 n] with k hk σ hσ
  obtain ⟨tt, _, _, _, hTT, _, hparts⟩ := hk σ hσ
  let i := tt 0
  have hi : i ∈ clockParticles c (r s.1) k σ := by
    change i ∈ {l | l ∈ clockParticles c (r s.1) k σ}
    rw [hparts]
    exact Or.inl ⟨0, rfl⟩
  rcases (Finset.mem_filter.mp hi).2 with h | h
  · exact ⟨i, hR.trans h.2.le⟩
  · exact ((hTT 0).1 h.1).elim

/-- The square threshold fixes the floor before any tuple, source bank
or generator set is chosen. The exclusion holds at every depth. -/
theorem eventually_square_admitted (R : ℝ) (hR : 0 ≤ R) :
    ∀ᶠ N : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {C₀ : ℝ}
      {S : PhysicalSources x} {E : FactorInputs S} (Y : AdmittedEnclosure E),
      PhysicalTuples x C₀ N Y.generators →
        ∀ d j {v : x.H.E}, SquareCap x R v → E.source.level d (j, true) v = 0 := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (hr.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4/5)).eventually_ge_atTop R))
  filter_upwards [eventually_ge_atTop M] with N hN
  intro c x C₀ S E Y tuples d j v hv
  apply apply_eq_zero_of_inner (E.source.projection d (j, true)).1
  intro w
  apply closure_span_pairing_left ((Y.enclosure d j _).mp
    (DFunLike.congr_fun (E.source.projection d (j, true)).2 w))
  intro u hu
  obtain ⟨hj, s, _, _, _, _, _, _, _, _, _, hs, _, _, _, _, _, huPlaced⟩ := tuples d j u hu
  have hRj : R ≤ (r s.1) ^ (4/5 : ℝ) := by
    rw [hs]
    exact hM j (hN.trans hj)
  exact hv.inner_leg hR (placed_high_leg hRj huPlaced)

end QG.Scalar.Integration.RegisteredEmission
