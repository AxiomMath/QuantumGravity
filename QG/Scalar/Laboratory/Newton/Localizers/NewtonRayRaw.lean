import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayCompression
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayHasSum
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayOmitted
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRaySum
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourProjection

/-! Identification of the original local row with the Stone generator on the square-gap
vacuum. `sp:II:dy:restore`. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting
open private wickVertexDyadic_energyCuts_tendsto
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicBlockWindows
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- Compare the two limits at each finite clip before removing the
energy projection. The omitted terms vanish separately, including
the adjoints, without estimating their sum. -/
theorem newton_ray_raw {c : Constants} {N q j₀ : ℕ} {ε : ℝ} {W : Canonical.RadialDelay.Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube q ε j₀ W}
    {D : Bool → NewtonLocalGroup c} {H : Bool → ℕ → ℕ → Op completedHilbert}
    (rotation : NewtonLocalRotation Z D) (rows : NewtonRaySum Z H)
    {b B : ℝ} (hb : 0 < b) (hB : 0 < B) :
    ∀ᶠ L : ℝ in atTop, ∀ {d : ℝ}, b*L ≤ d → d ≤ B*L →
      ∀ (i : Bool) (j : ℕ), d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d →
      ∀ {k : ℕ}, k % 2 = (if i then 1 else 0) → L^(183/256:ℝ) ≤ (2:ℝ)^(k*k) →
      ∀ {m : ℕ} {v : completedHilbert.E}, finiteCount (base c) m v →
        (base c).F.energy.P (newtonColourBand d 3) v = v → newtonLocalVacuum k v = v →
        H i m j v = (D i).row m v := by
  let w := Z.window
  let R (n : ℕ) := (2:ℝ)^(w.d+n)
  let E : Spectrum completedHilbert := (base c).F.energy
  let e (l : ℕ) := (1:ℝ)*((l:ℝ)+1)
  have growth : Tendsto e atTop atTop := tendsto_atTop.2 fun u => by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop u] with l hl
    exact (hl.trans (le_add_of_nonneg_right zero_le_one)).trans_eq (one_mul _).symm
  unfold NewtonRaySum at rows
  dsimp only at rows
  filter_upwards [newton_ray_meeting c rows hb hB] with L meet
  intro d hd hD i j hj k hk hr m v hv hBand hVac
  obtain ⟨read,hScale⟩ := meet hd hD j hj
  let colour : Fin 2 := if i then 1 else 0
  have hc : colour.val = (if i then 1 else 0) := by cases i <;> rfl
  have limit := wickVertexDyadic_energyCuts_tendsto E (by norm_num : (0:ℝ) < 1)
  refine tendsto_nhds_unique (limit (H i m j v)) ((limit ((D i).row m v)).congr' ?_)
  filter_upwards [growth.eventually (read i),growth.eventually_ge_atTop (d + 3*(d/1000))]
    with l hRead hLarge
  obtain ⟨U,hU,hSum⟩ := hRead
  let P := E.P (Iic (e l))
  have hP : P v = v := by
    have hCut : newtonColourBand d 3 ⊆ Iic (e l) := fun _ hx => hx.2.trans hLarge
    have h := outer_projection_of_subset E measurableSet_Icc measurableSet_Iic hCut v
    change P (E.P (newtonColourBand d 3) v) = E.P (newtonColourBand d 3) v at h
    rwa [show E.P (newtonColourBand d 3) v = v from hBand] at h
  let T (n : ℕ) := wickVertexDyadic_projectedShell completedSectors c.hbar (w.C₁/R n) (w.C₂/(R n)^2)
    (U n + (U n).adjoint) v
  have hSum' := hSum m v hv hP
  rw [← hc] at hSum'
  refine tendsto_nhds_unique (newton_ray_compression rotation i m v hv (e l) hP U hU)
    (newton_ray_hasSum w.d colour T (P (H i m j v)) (fun n => (r j)^(2/3:ℝ) ≤ R n) hSum' ?_)
  intro n hn hOmit
  exact newton_ray_omitted Z colour k n (hk.trans hc.symm) hn
    (lt_of_not_ge hOmit) (hScale.trans hr) (e l) (U n) (hU n) hVac

end QG.Scalar.Laboratory
