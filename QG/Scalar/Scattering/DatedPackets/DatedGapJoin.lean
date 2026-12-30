import QG.Scalar.Scattering.DatedPackets.DatedGapAdjoint
import QG.Scalar.Scattering.DatedPackets.DatedGapFilter
import QG.Scalar.Scattering.DatedPackets.DatedGapScale
import QG.Scalar.Scattering.DatedPackets.DatedJoinWave
import QG.Scalar.Scattering.Transport.FieldCutPair

/-! The actual tensor join on the laboratory annulus. Read the
adjoint on a pair, so every screened parent test is available. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition QG.Scalar.Integration.RegisteredSplitting

variable {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {Z : Unitary x.H x.H}
    {U : Fin 2 → ℕ → Op x.H} {Γ : Fin 2 → Spectrum x.H}

open Boson.TensorTests
open private datedJoinWave_trim datedJoinWave_fibre_integrable datedJoinWave_indicator
  from QG.Scalar.Scattering.DatedPackets.DatedJoinWave

/-- The screened, ordered adjoint kernel before integration along a fibre. -/
def datedGapJoin (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (d : Axis × Axis) (f g : Amp) (a b : Axis × Axis) (z : Space3 × Space3) : ℂ :=
  (rareGapFilter cut D 1 z : ℂ) * conj (fastTensorGap c a b d z) *
    f z.1 (tt a.1 a.2) * g z.2 (tt b.1 b.2)

private theorem datedGapJoin_integrable (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (d : Axis × Axis) (f g : Amp)
    (h : ∀ h : Space3 → ℂ, Amplitude (fun k => h k • screenCoordinate (tt d.1 d.2) k) →
      ∀ a b, Integrable (fun z => datedGapJoin c cut D d f g a b z * conj (h (z.1+z.2)))) :
    ∀ᵐ q : Shell 1 ∂volume, ∀ a b,
      Integrable (fun y => datedGapJoin c cut D d f g a b (y,q 0-y)) := by
  have hEval : MeasurePreserving (fun q : Shell 1 => q 0) volume volume :=
    volume_preserving_funUnique (Fin 1) Space3
  apply hEval.quasiMeasurePreserving.ae
    (p := fun k => ∀ a b, Integrable (fun y => datedGapJoin c cut D d f g a b (y,k-y)) volume)
  refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b =>
    datedJoinWave_fibre_integrable _ ?_
  intro s hs hfin
  have hu := datedJoinWave_indicator (tt d.1 d.2) hs hfin
  exact (datedJoinWave_trim _ hs (h _ hu a b)).1

set_option maxHeartbeats 500000 in
/-- Every tensor component of the negative-adjoint block uses both
orders of the two incident singles and the registered gap filter. -/
theorem DatedGapSum.tensor (p : Packets x) {b : ℕ} {E : ℝ} {B : Op x.H}
    (hB : DatedGapSum x S Γ b E B) (hE : 0 < E) (hd : 25 ≤ w.d)
    (h : Scheduled W j₀ w)
    (hF : x.F = S.fock c.hbar)
    (hU : ∀ i, w.DatedWindow C (ramp c) (profile c) S (U i))
    (hLimit : ∀ i, w.DatedLimit x S i (U i) (Γ i)) :
    ∃ e > (0 : ℝ), ∀ {r R : ℝ}, 0 < r → ∀ {f g : Amp},
      Amplitude f → Amplitude g → TensorOnly f → TensorOnly g → inBand r R f → inBand r R g →
      let v := (orderedSplit S 1 1).adjoint (orderedPure (p.single f) (p.single g))
      boundedEnergy x e v → ∀ d : Axis × Axis,
      let K := datedGapJoin c (lateShear c).cut (datedGapCut c W j₀ w.d) d
      ∀ᵐ q : Shell 1 ∂volume,
        x.F.wave 1 (B.adjoint v) q (fun _ => tt d.1 d.2) =
          (c.hbar : ℂ)⁻¹ * ∑ a : Axis × Axis, ∑ b : Axis × Axis,
            ∫ y, (K f g a b (y,q 0-y) + K g f a b (y,q 0-y)) ∧
        ∀ a b, Integrable (fun y => K f g a b (y,q 0-y)) ∧
          Integrable (fun y => K g f a b (y,q 0-y)) := by
  obtain ⟨e,he,hMatrix⟩ := hB.adjoint p hE hd h hF hU hLimit
  refine ⟨e,he,?_⟩
  intro r R hr f g hf hg hfTT hgTT hfb hgb v hv d K
  let D := datedGapCut c W j₀ w.d
  let cut := (lateShear c).cut
  let z := (c.hbar : ℂ)⁻¹
  let F (q : Space3 × Space3) := z * ∑ a : Axis × Axis, ∑ b : Axis × Axis,
    (K f g a b q + K g f a b q)
  have hprefix : Tendsto (fun M : ℕ => M^2-w.d) atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [eventually_ge_atTop (N+w.d)] with M hM
    have hsq : M ≤ M^2 := by simpa only [pow_two] using Nat.le_mul_self M
    omega
  have htest := datedGap_filter p hF cut D hf hg hfTT hgTT hr hfb hgb d
  have hp (h : Space3 → ℂ) (hu : Amplitude (fun k => h k • screenCoordinate (tt d.1 d.2) k)) :
      ⟪p.single (fun k => h k • screenCoordinate (tt d.1 d.2) k),B.adjoint v⟫_ℂ =
        (∫ q, F q * conj (h (q.1+q.2))) ∧
      Integrable (fun q => F q * conj (h (q.1+q.2))) := by
    obtain ⟨hst,hint⟩ := htest h hu
    have ht := hMatrix v (datedGap_sharp S 1 1 _ _) hv _ (orderedCount_one_single p hF hu)
    have heq := tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
      (hprefix.eventually hst)
    let J (a b : Axis × Axis) (q : Space3 × Space3) :=
      K f g a b q * conj (h (q.1+q.2)) + K g f a b q * conj (h (q.1+q.2))
    have hi (a b : Axis × Axis) : Integrable (J a b) := (hint a b).1.add (hint a b).2
    have hpoint (q : Space3 × Space3) : F q * conj (h (q.1+q.2)) =
        z * ∑ a : Axis × Axis, ∑ b : Axis × Axis, J a b q := by
      simp only [F, J, mul_assoc, Finset.sum_mul, add_mul]
    simp_rw [hpoint]
    refine ⟨heq.trans ?_, (integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => hi a b).const_mul z⟩
    rw [integral_const_mul, integral_finsetSum _ (fun a _ =>
      integrable_finsetSum _ fun b _ => hi a b)]
    exact congrArg (z * ·) (Finset.sum_congr rfl fun a _ =>
      (integral_finsetSum _ (fun b _ => hi a b)).symm)
  have hf' := datedGapJoin_integrable c cut D d f g fun h hu a b => ((htest h hu).2 a b).1
  have hg' := datedGapJoin_integrable c cut D d g f fun h hu a b => ((htest h hu).2 a b).2
  filter_upwards [datedJoinWave_of_screened_pairing p _ _ F hp, hf', hg'] with q hq h₁ h₂
  refine ⟨?_, fun a b => ⟨h₁ a b,h₂ a b⟩⟩
  have hi (a b : Axis × Axis) : Integrable (fun y => K f g a b (y,q 0-y) +
      K g f a b (y,q 0-y)) := (h₁ a b).add (h₂ a b)
  rw [hq]
  dsimp only [F]
  rw [integral_const_mul, integral_finsetSum _ (fun a _ =>
    integrable_finsetSum _ fun b _ => hi a b)]
  exact congrArg (z * ·) (Finset.sum_congr rfl fun a _ =>
    integral_finsetSum _ (fun b _ => hi a b))

end QG.Scalar.Scattering
