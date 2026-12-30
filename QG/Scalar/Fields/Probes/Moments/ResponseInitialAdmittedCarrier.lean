import QG.Scalar.Fields.Probes.Moments.ResponseWeightedSuffix
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockPlacement
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedEmissionCopies

/-! The initial admitted sine rows and their maximal graph images have
disjoint coefficient carriers across distinct physical dyads. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Spectral
open QG.Boson QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Live)
open QG.Canonical.PolygonView (Occupied)
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open QG.Scalar.Microscopic
open RadialEmissionBank (PhysicalSources)
open private supportedSpace supportedSpace_closed from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighRestTransfer
open private inner_eq_zero_of_wave_products from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonInstalledGram

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b}
  (A : PhysicalStationaryOpening.Family B)

/-- The original occupied polygon coefficients of live keys at the given dyad.
The test depends on the full momentum and spin tuple of the Fock coefficient. -/
def responseAdmittedCarrier (j n : ℕ) (k : Shell n) (σ : Spins n) : Prop :=
  ∃ q : Live B, q.val.1 = j ∧ Occupied (A.table.atKey q).polygonChart c k σ

theorem response_admitted_carriers_disjoint {j j' n : ℕ} (hjj' : j ≠ j')
    {k : Shell n} {σ : Spins n} (h : responseAdmittedCarrier A j n k σ) :
    ¬ responseAdmittedCarrier A j' n k σ := by
  rintro ⟨q', hq', ho'⟩
  obtain ⟨q, hq, ho⟩ := h
  have hne : q ≠ q' := by
    intro he
    exact hjj' (hq.symm.trans ((congrArg (fun t : Live B => t.val.1) he).trans hq'))
  exact PhysicalPolygonFocusSeparation.not_occupied_of_separated _ _
    (A.readsTT q) (A.readsTT q') (PhysicalAdmittedSignedGram.separated_of_keys A hne) ho ho'

variable (G : ∀ s : Live B, Feed p (A.table.atKey s))
  (windows : ∀ s : Live B, PhysicalPolygonResidualSupport.Windows s.val (G s).bodies.C)

theorem response_admitted_space_supported {d j : ℕ} {v : x.H.E}
    (hv : v ∈ PhysicalAdmittedDepths.space (PhysicalPolygonCopyShift.copies A G windows) d j) :
    BodyPlacement.Supported x v (responseAdmittedCarrier A j) := by
  refine (show PhysicalAdmittedDepths.space (PhysicalPolygonCopyShift.copies A G windows) d j ≤
    supportedSpace x (responseAdmittedCarrier A j) from ?_) hv
  apply Submodule.topologicalClosure_minimal _ _ (supportedSpace_closed (x := x) _)
  apply Submodule.span_le.mpr
  rintro u ⟨q, hq, _, _, _, _, _, hPlaced⟩
  change BodyPlacement.Supported x u (responseAdmittedCarrier A j)
  intro n
  filter_upwards [hPlaced.1 n] with k hk σ hne
  exact ⟨q, hq, hk σ hne⟩

theorem response_admitted_carrier_inner {j k : ℕ} (hjk : j ≠ k) {v u : x.H.E}
    (hv : BodyPlacement.Supported x v (responseAdmittedCarrier A j))
    (hu : BodyPlacement.Supported x u (responseAdmittedCarrier A k)) :
    ⟪v, u⟫_ℂ = 0 := by
  apply inner_eq_zero_of_wave_products
  intro n
  filter_upwards [hv n, hu n] with p hp hq σ
  by_cases h : x.F.wave n v p σ = 0
  · exact Or.inl h
  · exact Or.inr (not_ne_iff.mp fun h' =>
      response_admitted_carriers_disjoint A hjk (hp σ h) (hq σ h'))

private theorem response_carrier_of_wave_multiplier (rows : Sectors x.H)
    (hF : x.F = rows.fock c.hbar) {v u : x.H.E}
    {test : ∀ n, Shell n → Spins n → Prop} (hv : BodyPlacement.Supported x v test)
    (g : ∀ n, Shell n → ℂ)
    (hg : ∀ n, ∀ᵐ k ∂volume, rows.wave n u k = g n k • rows.wave n v k) :
    BodyPlacement.Supported x u test := by
  intro n
  have hs := hv n
  rw [hF] at hs ⊢
  filter_upwards [hs, hg n] with k hk hw σ hne
  apply hk σ
  intro hzero
  apply hne
  change rows.wave n v k σ = 0 at hzero
  change rows.wave n u k σ = 0
  simpa only [Pi.smul_apply, hzero, smul_zero] using congrFun hw σ

/-- Full depth-zero projections and both graph images are orthogonal on
separate polygon dyads. The projected input may vary with the dyad. -/
theorem response_admitted_level_graph_orthogonality
    (rows : Sectors x.H) (hF : x.F = rows.fock c.hbar) (u z m : ℕ → x.H.E)
    (hZ : ∀ j, Graph ((rows.fock c.hbar).energy.power (1 / 2))
      (PhysicalAdmittedDepths.level (PhysicalPolygonCopyShift.copies A G windows) 0 j (u j)) (z j))
    (hM : ∀ j, ResponseMomentGraph rows 2
      (PhysicalAdmittedDepths.level (PhysicalPolygonCopyShift.copies A G windows) 0 j (u j)) (m j)) :
    (Pairwise fun j k => ⟪PhysicalAdmittedDepths.level (PhysicalPolygonCopyShift.copies A G windows) 0 j (u j),
      PhysicalAdmittedDepths.level (PhysicalPolygonCopyShift.copies A G windows) 0 k (u k)⟫_ℂ = 0) ∧
    (Pairwise fun j k => ⟪z j, z k⟫_ℂ = 0) ∧
    (Pairwise fun j k => ⟪m j, m k⟫_ℂ = 0) := by
  let D := PhysicalPolygonCopyShift.copies A G windows
  let v j := PhysicalAdmittedDepths.level D 0 j (u j)
  have hV (j : ℕ) : BodyPlacement.Supported x (v j) (responseAdmittedCarrier A j) :=
    response_admitted_space_supported A G windows (Submodule.starProjection_apply_mem _ (u j))
  have hz (j : ℕ) : BodyPlacement.Supported x (z j) (responseAdmittedCarrier A j) :=
    response_carrier_of_wave_multiplier rows hF (hV j) (fun _ k =>
      powerSymbol (1 / 2) (freeTotal c.hbar k).1)
      ((rows.energy_graph (powerMeas (1 / 2)) _ _).mp (hZ j))
  have hm (j : ℕ) : BodyPlacement.Supported x (m j) (responseAdmittedCarrier A j) :=
    response_carrier_of_wave_multiplier rows hF (hV j)
      (fun _ k => (responseMomentSector 2 k : ℂ)) (hM j)
  exact ⟨fun j k h => response_admitted_carrier_inner A h (hV j) (hV k),
    fun j k h => response_admitted_carrier_inner A h (hz j) (hz k),
    fun j k h => response_admitted_carrier_inner A h (hm j) (hm k)⟩

variable (src : PhysicalSources x)
  (actions : (PhysicalSelectedEmissionCopies.source A G windows src).PhysicalIntertwining)
  (clock : PhysicalClockFactor.Inputs (PhysicalSelectedEmissionCopies.factorInputs
    A G windows src actions) f)

/-- The literal admitted term of the completed initial sine column belongs to
the depth-zero physical carrier, uniformly over the incoming vector. -/
theorem response_initial_admitted_supported (shifts : PhysicalClockFactor.ShiftInputs clock)
    (j : ℕ) (v : x.H.E) :
    BodyPlacement.Supported x
      ((clock.defect j).admitted (PhysicalClockFactor.sine clock j v))
      (responseAdmittedCarrier A j) := by
  let u := (clock.defect j).admitted (PhysicalClockFactor.sine clock j v)
  have hf := DFunLike.congr_fun (shifts.clockHead j) (PhysicalClockFactor.sine clock j v)
  change PhysicalAdmittedDepths.level (PhysicalPolygonCopyShift.copies A G windows) 0 j u = u at hf
  exact response_admitted_space_supported A G windows
    ((PhysicalAdmittedDepths.level_fixed_iff _ 0 j u).mp hf)

/-- The unweighted rows and both maximal graph images are pairwise
orthogonal on the original Cartesian shell measures, even when the
incident vector varies across the dyads. -/
theorem response_initial_admitted_graph_orthogonality
    (shifts : PhysicalClockFactor.ShiftInputs clock) (rows : Sectors x.H)
    (hF : x.F = rows.fock c.hbar) (u z m : ℕ → x.H.E)
    (hZ : ∀ j, Graph ((rows.fock c.hbar).energy.power (1 / 2))
      ((clock.defect j).admitted (PhysicalClockFactor.sine clock j (u j))) (z j))
    (hM : ∀ j, ResponseMomentGraph rows 2
      ((clock.defect j).admitted (PhysicalClockFactor.sine clock j (u j))) (m j)) :
    (Pairwise fun j k => ⟪(clock.defect j).admitted (PhysicalClockFactor.sine clock j (u j)),
      (clock.defect k).admitted (PhysicalClockFactor.sine clock k (u k))⟫_ℂ = 0) ∧
    (Pairwise fun j k => ⟪z j, z k⟫_ℂ = 0) ∧
    (Pairwise fun j k => ⟪m j, m k⟫_ℂ = 0) := by
  let v j := (clock.defect j).admitted (PhysicalClockFactor.sine clock j (u j))
  have hv (j : ℕ) : PhysicalAdmittedDepths.level (PhysicalPolygonCopyShift.copies A G windows)
      0 j (v j) = v j :=
    DFunLike.congr_fun (shifts.clockHead j) (PhysicalClockFactor.sine clock j (u j))
  have h := response_admitted_level_graph_orthogonality A G windows rows hF v z m
    (fun j => (hv j).symm ▸ hZ j) (fun j => (hv j).symm ▸ hM j)
  simpa only [hv, v] using h

end QG.Scalar.Fields
