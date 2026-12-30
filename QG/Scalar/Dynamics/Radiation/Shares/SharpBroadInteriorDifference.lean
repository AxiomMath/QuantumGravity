import QG.Scalar.Dynamics.Radiation.Profiles.BroadCancellation
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadWindowNorm
import QG.Scalar.Integration.LocalTests.RegisteredMiddleCut
import QG.Scalar.Integration.LocalTests.RegisteredColourInterior
import QG.Scalar.Integration.LocalTests.RegisteredRawColours

/-! A count-independent norm bound for the difference of the installed interiors. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Scattering Fields QG.Spectral
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (FromRows Position difference interior commonTerm)
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_count middle_energy middle_project)
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open private guard guard_count from QG.Scalar.Integration.LocalTests.RegisteredColourInterior
open private outerSubtractionObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

/-- The common visible sum cancels on the same finite-count input, so the
remaining interior difference has the broad window norm bound. -/
theorem broad_interior_difference {c : Constants} {N j₀ visible : ℕ}
    {η Ec δ a : ℝ} {W : Windows} {cube : WickVertexCubeFamily N}
    {Z : Choice c cube 25 η j₀ W} (Y : NewtonRows Z visible Ec δ a)
    (hδ : 0 < δ) (ha : 0 < a) {s : Schedule} {first : ℕ}
    {near : ℕ → Op completedHilbert} {T₀ Tg : Bool → ℕ → Op completedHilbert}
    {B₀ : ℝ} {U₀ Ug : Unitary completedHilbert completedHilbert}
    (installed₀ : FromRows c s visible first (fun k => W.stage (r k)) Y.K (Y.A false) near T₀ 1 B₀ U₀)
    (installedg : FromRows c s visible first (fun k => W.stage (r k)) Y.K (Y.A true) near Tg 1 B₀ Ug)
    (hNear : Position c first near) :
    ∀ᶠ d : ℝ in atTop, ∀ j ≥ first, c.mass*r j ≤ 32*d →
      ∀ (i : Bool) (n : ℕ) (v : completedHilbert.E), finiteCount (base c) n v →
        let w := interior c visible (fun k => W.stage (r k)) near (T₀ i) j v -
          interior c visible (fun k => W.stage (r k)) near (Tg i) j v
        finiteCount (base c) (n+1) w ∧ ‖w‖ ≤ d^102 * ‖v‖ := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/200)).eventually_ge_atTop 512,
    broad_cancellation Y hδ ha, broad_newton_wide Y, broad_window_price (H := completedHilbert)]
    with d hd hGrow hCancel hWide hPrice
  intro j hj hRadius i n v hv w
  have hd₀ := zero_lt_one.trans_le hd
  let stage := fun k => W.stage (r k)
  let G := guard c visible stage j
  let M := middle c visible stage j
  let y := near j (G v)
  let z := M y
  let t := Y.A false i n j z - Y.A true i n j z
  have hY : finiteCount (base c) n y := hNear.count j hj n _ (guard_count c visible stage j hv)
  have hZ : finiteCount (base c) n z := middle_count c visible stage j hY
  have hE : c.mass * (16 * r j) ≤ d^(201/200 : ℝ) := calc
    _ = 16 * (c.mass * r j) := by ring
    _ ≤ d*512 := by linarith only [hRadius]
    _ ≤ d*d^(1/200 : ℝ) := mul_le_mul_of_nonneg_left hGrow hd₀.le
    _ = _ := by rw [mul_comm, ← Real.rpow_add_one hd₀.ne']; norm_num
  have hZEnergy : boundedEnergy (base c) (d^(201/200 : ℝ)) z :=
    boundedEnergy_mono hE (middle_energy c visible stage j y)
  let hidden := ∑' k, if visible ≤ k then commonTerm c visible stage (Y.K i) n k z else 0
  have hRead₀ := installed₀.read i j hj n y hY
  have hReadg := installedg.read i j hj n y hY
  change difference c visible stage (T₀ i) j y = M (Y.A false i n j z - hidden) at hRead₀
  change difference c visible stage (Tg i) j y = M (Y.A true i n j z - hidden) at hReadg
  have hDiff : difference c visible stage (T₀ i) j y - difference c visible stage (Tg i) j y =
      M t := by
    rw [hRead₀, hReadg, ← map_sub, sub_sub_sub_cancel_right]
  have hW : w = G (near j (M t)) := by
    change G (near j (difference c visible stage (T₀ i) j y)) -
      G (near j (difference c visible stage (Tg i) j y)) = _
    rw [← map_sub, ← map_sub, hDiff]
  have hCount₀ := ((Y.unmasked i j).step n z hZ).1
  have hCountg := ((Y.masked i j).step n z hZ).1
  have hTCount : finiteCount (base c) (n+1) t := by
    let P : Op completedHilbert := (base c).F.number.P (Iic ((n+1 : ℕ) : ℝ))
    change P (Y.A false i n j z - Y.A true i n j z) = Y.A false i n j z - Y.A true i n j z
    rw [map_sub, show P (Y.A false i n j z) = Y.A false i n j z from hCount₀,
      show P (Y.A true i n j z) = Y.A true i n j z from hCountg]
  obtain ⟨I, hI, U, hU, hRead⟩ := hCancel j i
  let D := 2*d^(201/200 : ℝ)
  let A₀ := broadNewtonSum Y D j false I
  let Ag := broadNewtonSum Y D j true I
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hKeep (k : ℕ) (hk : k ∈ I) := ((hI k).mp hk).2
  have hOp : ‖Ag-A₀+U‖ ≤ d^102 :=
    hPrice (hWide hD le_rfl j true I hKeep) (hWide hD le_rfl j false I hKeep) hU
  have hApply := (hRead hZEnergy).1 n
  change Y.A true i n j z - Y.A false i n j z =
    (Ag-A₀+U) ((base c).F.number.P (Iic (n : ℝ)) z) at hApply
  rw [show (base c).F.number.P (Iic (n : ℝ)) z = z from hZ] at hApply
  have hTNorm : ‖t‖ ≤ d^102 * ‖z‖ := calc
    _ = ‖Y.A true i n j z - Y.A false i n j z‖ := norm_sub_rev _ _
    _ = ‖(Ag-A₀+U) z‖ := congrArg norm hApply
    _ ≤ _ := (Ag-A₀+U).le_of_opNorm_le hOp z
  let O := outerSubtractionObservable c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
  have hG (u : completedHilbert.E) : ‖G u‖ ≤ ‖u‖ :=
    (fromSpectral (O.spectral completedSectors)).contract (measurableSet_singleton 1) u
  have hProject := middle_project c visible stage j
  have hMProj : IsStarProjection M := ⟨hProject.2, hProject.1⟩
  have hM (u : completedHilbert.E) : ‖M u‖ ≤ ‖u‖ :=
    (M.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) hMProj.norm_le)
  have hZNorm : ‖z‖ ≤ ‖v‖ := (hM y).trans ((hNear.contract j hj _).trans (hG v))
  rw [hW]
  refine ⟨guard_count c visible stage j (hNear.count j hj _ _ (middle_count c visible stage j hTCount)), ?_⟩
  calc
    _ ≤ ‖t‖ := (hG _).trans ((hNear.contract j hj _).trans (hM t))
    _ ≤ d^102 * ‖z‖ := hTNorm
    _ ≤ d^102 * ‖v‖ := mul_le_mul_of_nonneg_left hZNorm (pow_nonneg hd₀.le _)

end QG.Scalar.Dynamics.Radiation
