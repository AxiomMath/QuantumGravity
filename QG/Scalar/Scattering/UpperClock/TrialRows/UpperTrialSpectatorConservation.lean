import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow

/-! The Cartesian Wick rows intertwine momentum events on the labelled
product, including all unchanged spectator momenta. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellFrame
open private spectatorIncoming spectatorIncoming_preserving spectatorOutgoing
  spectatorOutgoing_preserving from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow

private def trialLpCut {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B : Set X} (hB : MeasurableSet B) (u : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ((Lp.memLp u).indicator hB.nullMeasurableSet).toLp _

private theorem trialLpCut_ae_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B : Set X} (hB : MeasurableSet B) (u : Lp ℂ 2 μ) :
    (trialLpCut hB u : X → ℂ) =ᵐ[μ] B.indicator u :=
  ((Lp.memLp u).indicator hB.nullMeasurableSet).coeFn_toLp

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
variable {m n : ℕ} {R C : ℝ} {E : S → ℝ}
variable {K : Shell (m+1) × Shell ((n+1)+1) → ℂ}
variable (hE : Measurable E) (hR : 0 ≤ R) (hmK : Measurable K) (hC : ∀ z, ‖K z‖ ≤ C)
variable (hK : ∀ {z}, K z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

private def trialProductMomentum (j : ℕ) (z : S × Shell j) : S × Space3 :=
  (z.1, (freeTotal c.hbar z.2).2)

private theorem trialProductMomentum_measurable (j : ℕ) :
    Measurable (trialProductMomentum (S := S) c j) :=
  measurable_fst.prodMk (((Boson.ShellObservable.charge c.hbar).measurable j).snd.comp measurable_snd)

omit [MeasurableSpace S] in
private theorem trialProductMomentum_atSpatial (j : ℕ) (s : S) (P : Space3) (k : Shell j) :
    trialProductMomentum c (j+1) (s, atSpatial c P k) = (s,P) := by
  simp only [trialProductMomentum]
  congr 1
  rw [Boson.freeTotal_space]
  simpa only [total, Prod.snd_sum, nullVec, Pi.smul_apply] using total_atSpatial c P k

/-- Pull back a measurable multiplier cut along the spectator label and
physical active momentum. The shared spectator label makes this also
apply to a cut in the full spatial momentum of all particles. -/
def trialSpectatorMomentumCut (j : ℕ) {B : Set (S × Space3)} (hB : MeasurableSet B)
    (u : Lp ℂ 2 (τ.prod (volume : Measure (Shell j)))) : Lp ℂ 2 (τ.prod (volume : Measure (Shell j))) :=
  trialLpCut (hB.preimage (trialProductMomentum_measurable c j)) u

/-- Both sides of the Cartesian row see the identical momentum event,
for every time and arbitrary unchanged measured spectators. -/
theorem spatialTrialSpectatorRow_momentumCut {B : Set (S × Space3)} (hB : MeasurableSet B)
    (t : ℝ) (u : Lp ℂ 2 (τ.prod (volume : Measure (Shell ((n+1)+1))))) :
    spatialTrialSpectatorRow c τ hE hR hmK hC hK t
      (trialSpectatorMomentumCut c τ ((n+1)+1) hB u) =
      trialSpectatorMomentumCut c τ (m+1) hB (spatialTrialSpectatorRow c τ hE hR hmK hC hK t u) := by
  let uB := trialSpectatorMomentumCut c τ ((n+1)+1) hB u
  let row := spatialTrialSpectatorRow c τ hE hR hmK hC hK t
  let v := row u
  let eo := spectatorOutgoing c (S := S) (m := m)
  let heo := spectatorOutgoing_preserving c τ (m := m)
  let hei := spectatorIncoming_preserving c τ (n := n)
  have hOut := heo.quasiMeasurePreserving.ae
    (trialLpCut_ae_eq (hB.preimage (trialProductMomentum_measurable c (m+1))) v)
  have hIn := hei.quasiMeasurePreserving.ae
    (trialLpCut_ae_eq (hB.preimage (trialProductMomentum_measurable c ((n+1)+1))) u)
  have hin := (quasiMeasurePreserving_fst (ν := (volume : Measure (Shell m)))).ae
    (ae_ae_of_ae_prod hIn)
  have ha : ∀ᵐ y ∂((τ.prod (trialSpatialMeasure c)).prod (volume : Measure (Shell m))),
      row uB (eo y) = trialSpectatorMomentumCut c τ (m+1) hB v (eo y) := by
    filter_upwards [hOut, hin,
      spatialTrialSpectatorRow_ae_eq c τ hE hR hmK hC hK t uB,
      spatialTrialSpectatorRow_ae_eq c τ hE hR hmK hC hK t u] with y hy hiy h₁ h₂
    change trialSpectatorMomentumCut c τ (m+1) hB v (eo y) =
      (trialProductMomentum c (m+1) ⁻¹' B).indicator v (eo y) at hy
    rw [hy]
    have ho : eo y ∈ trialProductMomentum c (m+1) ⁻¹' B ↔ (y.1.1,y.1.2) ∈ B := by
      change trialProductMomentum c (m+1) (y.1.1,atSpatial c y.1.2 y.2) ∈ B ↔ _
      rw [trialProductMomentum_atSpatial]
    have hi (z : Shell n × Space3) :
        (y.1.1,atSpatial c y.1.2 (Fin.snoc z.1 z.2)) ∈ trialProductMomentum c ((n+1)+1) ⁻¹' B ↔
        (y.1.1,y.1.2) ∈ B := by
      change trialProductMomentum c ((n+1)+1) (y.1.1,atSpatial c y.1.2 (Fin.snoc z.1 z.2)) ∈ B ↔ _
      rw [trialProductMomentum_atSpatial]
    by_cases hb : (y.1.1,y.1.2) ∈ B
    · rw [indicator_of_mem (ho.mpr hb)]
      change row uB (y.1.1,atSpatial c y.1.2 y.2) = row u (y.1.1,atSpatial c y.1.2 y.2)
      rw [h₁, h₂]
      apply integral_congr_ae
      filter_upwards [hiy] with z hz
      change uB (y.1.1,atSpatial c y.1.2 (Fin.snoc z.1 z.2)) =
        (trialProductMomentum c ((n+1)+1) ⁻¹' B).indicator u
          (y.1.1,atSpatial c y.1.2 (Fin.snoc z.1 z.2)) at hz
      rw [indicator_of_mem ((hi z).mpr hb)] at hz
      rw [hz]
    · rw [indicator_of_notMem (fun h => hb (ho.mp h))]
      change row uB (y.1.1,atSpatial c y.1.2 y.2) = 0
      rw [h₁, ← integral_zero (α := Shell n × Space3) (G := ℂ)
        (μ := (volume : Measure (Shell n)).prod volume)]
      apply integral_congr_ae
      filter_upwards [hiy] with z hz
      change uB (y.1.1,atSpatial c y.1.2 (Fin.snoc z.1 z.2)) =
        (trialProductMomentum c ((n+1)+1) ⁻¹' B).indicator u
          (y.1.1,atSpatial c y.1.2 (Fin.snoc z.1 z.2)) at hz
      rw [indicator_of_notMem (fun h => hb ((hi z).mp h))] at hz
      simp only [hz, mul_zero]
  apply Lp.ext
  filter_upwards [(heo.symm eo).quasiMeasurePreserving.ae ha] with z hz
  change row uB (eo (eo.symm z)) = trialSpectatorMomentumCut c τ (m+1) hB v (eo (eo.symm z)) at hz
  simpa only [eo.apply_symm_apply] using hz

end QG.Scalar.Scattering
