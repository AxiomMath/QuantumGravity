import QG.Scalar.Dynamics.Radiation.Profiles.BroadFarLimit
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadUniformTail
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadBareTail
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadExclusionCount

/-! Cancel the two physical rows at a fixed count, before letting the count
grow. Above the retained radii the whole difference factors through the
carrier on at least one side. -/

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


open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

/-- On the energy window, all count cuts of the difference come from a
single operator. Only the difference has a uniform bound on this space. -/
theorem broad_cancellation (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ l : ℝ in atTop, ∀ j b, ∃ I : Finset ℕ,
      (∀ i, i ∈ I ↔ newtonRawKeep Z.window.d b j i ∧ r (Z.window.d+i) ≤ l^32) ∧
      ∃ U : Op completedHilbert, ‖U‖ ≤ 4*(l^8)⁻¹ ∧
        let D := 2*l^(201/200:ℝ)
        let A := broadNewtonSum Y D j true I - broadNewtonSum Y D j false I + U
        ∀ {v : completedHilbert.E}, boundedEnergy (base c) (l^(201/200:ℝ)) v →
          (∀ n : ℕ, Y.A true b n j v - Y.A false b n j v =
            A ((base c).F.number.P (Iic (n:ℝ)) v)) ∧
          Tendsto (fun n => Y.A true b n j v - Y.A false b n j v) atTop (𝓝 (A v)) := by
  filter_upwards [broad_far_shell Y hδ ha,broad_bare_tail Y,broad_exclusion_count c W₀ Ec,
    eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 201/200)).eventually_ge_atTop (2*Z.window.C₁)]
    with l far tail count hl hGrow
  intro j b
  let E := l^(201/200:ℝ)
  let D := 2*E
  let Q : Op completedHilbert := (base c).F.energy.P (Iic D)
  let M (n : ℕ) : Op completedHilbert := (base c).F.number.P (Iic (n:ℝ))
  have hl₀ := zero_lt_one.trans_le hl
  have hD : 0 ≤ D := by unfold D E; positivity
  have hCeil : E + 2*Z.window.C₁ ≤ D := by unfold D E; linarith
  have hRadius : l^(102/100:ℝ) ≤ l^32 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  obtain ⟨P,hP,wave⟩ := newton_colour_multiplier c _
    (newtonColourExclusion_bound c W₀ Ec (r j)) (newtonColourExclusion_isometry c W₀ Ec (r j))
  obtain ⟨I,hI,hShell⟩ := tail j b
  obtain ⟨hS,hCut,hErr⟩ := hShell hD
  let S := ∑ i ∈ I, Z.window.datedShell completedSectors (Y.U D) i
  let T := ∑ i ∈ I, Y.mask j i * Z.window.datedShell completedSectors (Y.U D) i * Y.mask j i
  obtain ⟨U,hU,hTail⟩ := broad_carrier_tail c D P hP ⌈l^4⌉₊ (fun n => Y.A false b n j)
    (Y.unmasked b j).symmetric S hS hCut (count le_rfl wave) hErr
  refine ⟨I,hI,U,hU,?_⟩
  intro _ A v hv
  have hA : A = T-S+U := by
    simp only [A,broadNewtonSum,T,S,ite_true,Bool.false_eq_true,ite_false,one_mul,mul_one]
    rfl
  have hEq (n : ℕ) : Y.A true b n j v - Y.A false b n j v = A (M n v) := by
    have hn : finiteCount (base c) n (M n v) := by
      change ((base c).F.number.P (Iic (n:ℝ)) * (base c).F.number.P (Iic (n:ℝ))) v = M n v
      rw [← (base c).F.number.inter _ _ measurableSet_Iic measurableSet_Iic,inter_self]
      rfl
    have he : boundedEnergy (base c) E (M n v) :=
      (DFunLike.congr_fun (number_energy_commute (base c) n E).eq.symm v).trans (congrArg (M n) hv)
    have heq := broad_newton_difference Y hD j b P hP I (fun i hi => ((hI i).mp hi).1)
      n (M n v) hn (fun i hi hnot => far j P hP wave hD i
        (hRadius.trans (le_of_not_ge fun hh => hnot ((hI i).mpr ⟨hi,hh⟩))) _ he)
    have hg : (Q * Y.A true b n j * Q) (M n v) = Y.A true b n j v :=
      broad_series_clip Z.window (Y.masks j) (Y.masked b j) n hv hCeil
    have hf : (Q * Y.A false b n j * Q) (M n v) = Y.A false b n j v :=
      broad_series_clip Z.window (fun _ => NewtonColourMask.one c) (Y.unmasked b j) n hv hCeil
    rw [hA,← hg,← hf]
    exact broad_tail_reassemble P (M n) _ _ S T U (M n v) hn
      (hP.number measurableSet_Iic) heq (hTail n (M n v) hn)
  exact ⟨hEq,((A.continuous.tendsto v).comp (spectrum_Iic_tendsto (base c).F.number v)).congr
    fun n => (hEq n).symm⟩

end QG.Scalar.Dynamics.Radiation
