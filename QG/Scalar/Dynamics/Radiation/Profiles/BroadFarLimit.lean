import QG.Scalar.Dynamics.Radiation.Profiles.BroadCubicPrice
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadDifference
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadFar
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadSeries
import QG.Scalar.Fields.Newton.Profiles.NewtonColourGlobalPrice
import QG.Scalar.Scattering.Collision.Generators.CoreDense

/-! The cancellation past the near dyads on the actual raw Newton series.
Take the two-count-cut difference before removing the count projection. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a)

open private radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

/-- Difference with the common carrier on each side. -/
def broadCorrection (D : ℝ) (j : ℕ) (P : Op completedHilbert) (I : Finset ℕ) :
    Op completedHilbert :=
  broadNewtonSum Y D j true I - P * broadNewtonSum Y D j false I * P

private theorem broad_correction_apply (D : ℝ) (j : ℕ) (P : Op completedHilbert)
    (I : Finset ℕ) (v : completedHilbert.E) :
    let S := Z.window.datedShell completedSectors (Y.U D)
    broadCorrection Y D j P I v =
      (∑ i ∈ I, Y.mask j i * S i * Y.mask j i) v - P ((∑ i ∈ I, S i) (P v)) := by
  simp only [broadCorrection,broadNewtonSum,ite_true,Bool.false_eq_true,ite_false,
    one_mul,mul_one,sub_apply,mul_apply_eq_comp]

private theorem broad_dyads (d j : ℕ) (b : Bool) (A : ℝ) :
    ∃ I : Finset ℕ, ∀ i, i ∈ I ↔ newtonRawKeep d b j i ∧ r (d+i) < A := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (radialDyad_tendsto.eventually_ge_atTop A)
  refine ⟨(Finset.range m).filter (fun i => newtonRawKeep d b j i ∧ r (d+i) < A), ?_⟩
  intro i
  rw [Finset.mem_filter,Finset.mem_range]
  exact and_iff_right_of_imp fun h => lt_of_not_ge fun hi => h.2.not_ge (hm (d+i) (by omega))

/-- The low-frequency tails cancel for every input with the indicated
energy support. The limit holds with arbitrary populations of soft modes.
The right-hand operator is a finite correction at any sufficiently high
energy ceiling. -/
theorem broad_far_limit (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ l : ℝ in atTop, ∀ j,
    ∃ P : Op completedHilbert, NewtonColourMask c P ∧
      (∀ n v, ∀ᵐ k ∂volume, completedSectors.wave n (P v) k =
        ((newtonColourExclusion c W₀ Ec (r j)).value n k : ℂ) • completedSectors.wave n v k) ∧
    ∀ b : Bool, ∃ I : Finset ℕ,
      (∀ i, i ∈ I ↔ newtonRawKeep Z.window.d b j i ∧ r (Z.window.d+i) < l^(102/100:ℝ)) ∧
      ∀ {D : ℝ}, 2*l^(201/200:ℝ) ≤ D → ∀ {v : completedHilbert.E},
        boundedEnergy (base c) (l^(201/200:ℝ)) v →
        Tendsto (fun n => Y.A true b n j v - P (Y.A false b n j (P v))) atTop
          (𝓝 (broadCorrection Y D j P I v)) := by
  filter_upwards [broad_far_shell Y hδ ha, eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 201/200)).eventually_ge_atTop (2*Z.window.C₁)]
    with l far hl hGrow
  intro j
  obtain ⟨P,hP,wave⟩ := newton_colour_multiplier c _
    (newtonColourExclusion_bound c W₀ Ec (r j)) (newtonColourExclusion_isometry c W₀ Ec (r j))
  refine ⟨P,hP,wave,?_⟩
  intro b
  obtain ⟨I,hI⟩ := broad_dyads Z.window.d j b (l^(102/100:ℝ))
  refine ⟨I,hI,?_⟩
  intro D hD v hv
  let E := l^(201/200:ℝ)
  have h₀ := zero_lt_one.trans_le hl
  have hD' : E + 2*Z.window.C₁ ≤ D := by dsimp only [E]; linarith
  have hD₀ : 0 ≤ D := (by positivity : 0 ≤ 2*l^(201/200:ℝ)).trans hD
  have hPv : boundedEnergy (base c) E (P v) :=
    (DFunLike.congr_fun (hP.energy (measurableSet_Iic (a := E))).eq.symm v).trans (congrArg P hv)
  let T := broadCorrection Y D j P I
  refine ((T.continuous.tendsto v).comp (spectrum_Iic_tendsto (base c).F.number v)).congr ?_
  intro n
  let N : Op completedHilbert := (base c).F.number.P (Iic (n:ℝ))
  let Q : Op completedHilbert := (base c).F.energy.P (Iic D)
  have hn : finiteCount (base c) n (N v) := by
    change ((base c).F.number.P (Iic (n:ℝ)) * (base c).F.number.P (Iic (n:ℝ))) v = N v
    rw [← (base c).F.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    rfl
  have he : boundedEnergy (base c) E (N v) :=
    (DFunLike.congr_fun (number_energy_commute (base c) n E).eq.symm v).trans (congrArg N hv)
  have heq := broad_newton_difference Y hD₀ j b P hP I (fun i hi => ((hI i).mp hi).1)
    n (N v) hn (fun i hi hnot => far j P hP wave hD₀ i
      (le_of_not_gt fun hh => hnot ((hI i).mpr ⟨hi,hh⟩)) _ he)
  have hg : (Q * Y.A true b n j * Q) (N v) = Y.A true b n j v :=
    broad_series_clip Z.window (Y.masks j) (Y.masked b j) n hv hD'
  have hf : (Q * Y.A false b n j * Q) (N (P v)) = Y.A false b n j (P v) :=
    broad_series_clip Z.window (fun _ => NewtonColourMask.one c) (Y.unmasked b j) n hPv hD'
  have hcomm : P (N v) = N (P v) :=
    DFunLike.congr_fun (hP.number (measurableSet_Iic (a := (n:ℝ)))).eq v
  change broadCorrection Y D j P I (N v) = Y.A true b n j v - P (Y.A false b n j (P v))
  rw [broad_correction_apply, ← hg, ← hf, ← hcomm, heq]
  exact (show ∀ a b d : completedHilbert.E, b - d = a + b - d - a by
    intro a b d
    abel) (P ((Q * Y.A false b n j * Q) (P (N v)))) _ _

end QG.Scalar.Dynamics.Radiation
