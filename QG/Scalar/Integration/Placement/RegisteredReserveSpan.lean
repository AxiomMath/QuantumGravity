import QG.Scalar.Integration.Placement.RegisteredPriorGuards
import QG.Scalar.Integration.Placement.RegisteredReserveModes
import QG.Scalar.Integration.Placement.RegisteredReserveWaves

/-! Close the auxiliary span once, before taking the original clock
blocks. Its projection also supplies the displacement test. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredPrincipalVacancies

open ScalarModel ScalarModel.BH Fields Scattering
open QG.Scalar.Measurements.Laboratory (OutsideLabels)

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {t b J : ℝ}

/-- The projection of the actual generators. -/
def auxiliaryProjection {H : Hilbert} (S : Set H.E) : Op H :=
  (Submodule.span ℂ S).topologicalClosure.starProjection

/-- On the given support and mode choices, the projection, its separation
and its action come from the closed span. Only fixation off the two
spaces is used from the original placement. -/
theorem reserve_span (c : Constants) (hJ : 0 < J) (ht : t ∈ Ioc (0:ℝ) 1)
    (hb : b ∈ Ioc (0:ℝ) (1/20)) :
    ∀ᶠ M in atTop, ∀ {x : Realized c} {s : Schedule} (g : Guard.Cut x s J), 4 ≤ s.floor →
    ∀ (S : Set x.H.E), (∀ v ∈ S, ReserveWave x M t b v) →
      (∀ n (l : Spins n), ReserveModes x S l) →
    let R := auxiliaryProjection (H := x.H) S
    Body.project R ∧ g.Pg * R = 0 ∧ (∀ v, R v ∈ closure (Submodule.span ℂ S : Set x.H.E)) ∧
    (∀ v, v ∈ closure (Submodule.span ℂ S : Set x.H.E) → R v = v) ∧
    FieldCutAction x R ∧ (∀ v ∈ S, OutsideLabels x v) ∧
    (∀ v ∈ S, QG.Scalar.Binding.MovingCompatibility.NoScalarVacancyWaves x v ∨
      ∃ (I : Set ℝ) (a : ℕ × ℕ), (QG.Scalar.Binding.vacancyFramePatch x I (spareLabel a)).reads v) ∧
    ∀ V : Unitary x.H x.H, (∀ v, g.Pg v = 0 → R v = 0 → V v = v) →
      FieldCutAction x (unitaryOp V - 1) ∧
      (∀ v, finiteCount x 2 v → V v = v) ∧
      (∀ v, SquareCap x (Real.sqrt (J/2)) v → V v = v) ∧
      (∀ N, RegisteredHead.OnStrips x N V) ∧
      ∀ j v, (QG.Scalar.Microscopic.EmissionBanks.depthPatch x (true,j) 0).reads v → V v = v := by
  filter_upwards [eventually_reserve c J ht hb] with M ready x s g floor S support modes R
  let K := (Submodule.span ℂ S).topologicalClosure
  have data := fun v hv => ready g v (support v hv)
  have proj : Body.project R :=
    ⟨isSelfAdjoint_starProjection K, K.isIdempotentElem_starProjection⟩
  have span (v : x.H.E) : R v ∈ closure (Submodule.span ℂ S : Set x.H.E) :=
    K.starProjection_apply_mem v
  have ker : K ≤ g.Pg.ker := by
    apply Submodule.topologicalClosure_minimal _ _ g.Pg.isClosed_ker
    exact Submodule.span_le.mpr fun v hv => (data v hv).1
  have apart : g.Pg * R = 0 :=
    ContinuousLinearMap.ext fun v => ker (K.starProjection_apply_mem v)
  have profiles (n : ℕ) (l : Spins n) := (modes n l).profiles
  have spare := fun v hv => (data v hv).2.2.2
  refine ⟨proj, apart, span, fun v hv => K.starProjection_eq_self_iff.mpr hv,
    FieldCutAction.of_profiles R S span profiles, fun v hv => (data v hv).2.2.1, spare, ?_⟩
  intro V rest
  have high (v : x.H.E) (hv : v ∈ S) : Canonical.BodyPlacement.Supported x v
      (fun _ k _ => J/2 ≤ ∑ i, frequency c (k i)^2) :=
    fun n => ((data v hv).2.1 n).mono fun _ hk σ h =>
      (half_le_self hJ.le).trans (hk σ h)
  have guards := prior_guards g hJ floor V R proj apart rest S span profiles high spare
  obtain ⟨escape, low, square, _, radial⟩ := guards 0
  exact ⟨escape, low, square, fun N => (guards N).2.2.2.1, radial⟩

end QG.Scalar.Integration.RegisteredPrincipalVacancies
