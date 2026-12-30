import QG.Scalar.Dynamics.Radiation.Profiles.BroadOmittedPrice
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadRawGroup
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadInnerZero

/-! The global colour comparison against the full registered local
generator, including the entire omitted lower edge. -/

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
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a)

variable {L R D : ℕ → ℝ} {y : ℕ → Amp} {j i : ℕ → ℕ}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy


private theorem broad_replace_local {H : Hilbert} (S U : Unitary H H)
    {x z w p : H.E} {l R D : ℝ} (hl : 1 ≤ l) (hR : 1 ≤ R) (hD : 0 ≤ D)
    (hp : ‖x - U (S.symm z) - U p‖ ≤ l^(-93/100:ℝ)*R^(3/2:ℝ)*D)
    (hw : ‖w - z‖ ≤ l^(-96/100:ℝ)*R^(3/2:ℝ)*D) :
    ‖x - U (S.symm w) - U p‖ ≤ 2*(l^(-93/100:ℝ)*R^(3/2:ℝ)*D) := by
  have eq : x - U (S.symm w) - U p = x - U (S.symm z) - U p - U (S.symm (w - z)) := by
    rw [map_sub, map_sub]
    abel
  have hR' := zero_le_one.trans hR
  rw [eq,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add hp ?_)
  rw [U.norm_map,S.symm.norm_map]
  exact hw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hl (by norm_num)) (Real.rpow_nonneg hR' _)) hD)

/-- The raw masked row is compared to the same local colour that
occurs in the inner rotation, on the whole scaled incident column.
Only membership of the fourth number domain is used. -/
theorem BroadInputs.localComparison {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    {v : ℕ → EnergyCore}
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W₀ L y)
    (hw : ∀ᶠ n in atTop, BroadInfrared (L n) (toAmp c (y n)))
    (h : BroadInputs (base c) L R D (fun n => (v n).1))
    (hjL : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ L n^(102/100:ℝ)) :
    ∀ᶠ n in atTop, (v n).1 ∈ ((base c).F.number.power 4).domain →
      ∀ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))) (b : Bool) (P : Module.End ℂ EnergyCore),
        BroadContactSum cube Z.window δ a (j n) b hl hf P →
      ∀ G : BroadRawGroup Y true b (j n),
      let S := completedSectors.scaling (L n)
      let U := (completedSectors.displacement (L n • toAmp c (y n))).trans S
      ∃ x z : completedHilbert.E,
        Graph G.generator.operator (U (v n).1) x ∧
        Graph (F b).generator.operator (S (v n).1) z ∧
        ‖x - U (S.symm z) - U (P (v n)).1‖ ≤ 2*(L n^(-93/100:ℝ)*R n^(3/2:ℝ)*D n) := by
  filter_upwards [h.1, hjL, BroadInputs.raw Y (v := v) hL hj hδ ha hy hI hw h,
    BroadInputs.rawLimits Y (v := v) hL hδ ha hy hw h,
    BroadInputs.omittedLimit Y hL h] with n hR hjL raw limits omitted
  intro hN hl hf b P hP G S U
  obtain ⟨x,z,hx,hz,hPrice⟩ := raw hN hl hf b P hP
  obtain ⟨_,w,_,hw⟩ := limits hN 0 b
  exact ⟨x,w,G.limit _ _ hx,broad_inner_zero Y hF b _ _ hw,
    broad_replace_local S U hl hR.1 ((norm_nonneg _).trans hR.2.2) hPrice
      (omitted (j n) hjL b hw hz)⟩

end QG.Scalar.Dynamics.Radiation
