import QG.Scalar.Integration.Placement.RegisteredCutHard
import QG.Scalar.Integration.Placement.RegisteredCutMount
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalParityHighBodyGraph

/-! The mounted parity interior uses the preselected hard family and tail. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation
open Canonical.BH.IdleLaw (Live Opening)
open Canonical.BodyPlacement (Hard Large InteriorGraph)
open QG.Scalar.Microscopic.PhysicalFillingOpening (HighLevel)
open QG.Scalar.Microscopic.PhysicalHighBodyInstalled (StoredInput)
open QG.Scalar.Microscopic.PhysicalInstalledParityFilling (MountedLevel MountedMesh Installed eventually_mounted_number_graph)
open QG.Scalar.Microscopic.PhysicalHighBodyRates (eventually_join_budget eventually_mass_at_dyad_levels
  mass_rate_to_dyad stored_card dyad_one_le)
open QG.Scalar.Microscopic.PhysicalStoredInteriorBlocks (interior_of_blocks)
open QG.Scalar.Microscopic.PhysicalHighBodyFactorTails (masked_test_of_graph test_radius_mono)
open QG.Scalar.Microscopic.PhysicalFillingWindowTransfer (restore_supported)
open QG.Scalar.Microscopic.PhysicalFillingRestored (integrable_of_energy)
open QG.Scalar.Microscopic.PhysicalMaskedFillingCutGraph (length_pos)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (test)
open private hard_energy from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighBodyInstalled
open private sum_supported from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighBodyInterior
open private mountedFactors Installed.occupied_support from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalParityHighBodyGraph
open private eventually_stored_test_uniform from QG.Scalar.Integration.Placement.RegisteredCutHard
open private mountedOnElementary from QG.Scalar.Integration.Placement.RegisteredCutMount

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {b : Radius}

/-- Both mounted branches have the same body graph tail, with the actual
mounted degree used in the bound on the occupied sectors. -/
private theorem exists_cut_mounted_body_graph (c : Constants) (p : Body.Calibration b)
    {τ C rate count ext M : ℝ} {bound : ℕ → ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1/8) (hC : 0 < C) (hCount : 0 ≤ count)
    (hExt : 0 < ext) (hInside : ext < dagger b.b) (hM : 0 < M) :
    ∃ hard : ℝ → completedHilbert.E, (∀ m > 0, Hard (elementaryInputs c).witness b m τ C (hard m)) ∧
      ∀ N > (0:ℝ), ∀ l : ℕ, ∀ᶠ m : ℝ in atTop,
        ∀ {axes : WeightedAxes} {degrees : ℕ → ℕ}
          (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes degrees)
          (o : OperatingData completedHilbert) {ρ : ℝ} (hs : 0 < ρ)
          (hr : ρ ≤ (finalCut F plan o).Q.cutoff.chart.radius),
          let x := ChartRestriction.cut (finalCut F plan o) hs hr
          ∀ {w : Field x} {f : Factors x} {J : ℝ} {H : Barrier}
            {B : Canonical.BH.System w f J H} {s : IdleLaw.Setting}
            (P : Opening B s), ∀ (hm : 0 < m),
            threshold s ≤ m → m ≤ M*r s.1 →
            ∀ {d : ℕ} {axis : Fin d → x.H.E} (I : Large x p s P.d.partner m τ C axis),
              I.hard = hard m → QG.Scalar.Microscopic.LargeBodyReads.Separation s m C →
              ∀ (V : MountedLevel (x := x) p m τ rate count ext bound d),
                I.filling = V.vector → StoredInput P m τ C hm I.partner →
                InteriorGraph x axis (dagger b.b*m) ((r s.1)^(1/4:ℝ)) ((r s.1)^(-N)) l := by
  let x₀ := (elementaryInputs c).witness
  obtain ⟨hard, hHard, hHardTail⟩ :=
    QG.Scalar.Microscopic.PhysicalHighBodyFactorTails.exists_hard_test_family x₀ b hτ (hτ'.trans_lt (by norm_num)) hC
  obtain ⟨η, hη, hCollar⟩ := Canonical.ReferenceShell.collarInside b
  refine ⟨hard, hHard, fun N hN l => ?_⟩
  let K : ℝ := N + ((2*(l+15)+6:ℕ):ℝ) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hMasked := eventually_mounted_number_graph (x := x₀) (p := p) (rate := rate) (bound := bound)
    hτ hτ' hCount hExt hInside hK 0
  have hStored := eventually_stored_test_uniform c (C := C) (hExt.trans hInside) hτ
    (hτ'.trans (by norm_num)) (N := 2*K)
  filter_upwards [hMasked, hStored, hHardTail η (2*K) hη (by positivity),
    eventually_join_budget (N := N) (show 0 ≤ count+3 by positivity) hM l,
    eventually_ge_atTop (1 : ℝ)] with m hFill hStore hHardTest hBudget hm₁
  intro axes degrees F plan o ρ hs hr x w f J H B s P hm ht hTop d axis I hHardEq hSep V hFillEq S
  let data := mountedFactors I V hFillEq S hSep
  have hMassRate : m^(-(2*K)) ≤ (r s.1)^(-K) := by
    simpa only [neg_mul] using mass_rate_to_dyad hK.le ht
  have hEps : 0 ≤ (r s.1)^(-K) := Real.rpow_nonneg (zero_le_one.trans (dyad_one_le s)) _
  apply QG.Scalar.Microscopic.PhysicalHighBodyInterior.interiorGraph data hEps l
  · intro X hX a ha
    have hSupp := restore_supported x (sum_supported a V.support) X
    have hV : InteriorGraph x V.vector (dagger b.b*m) ((r s.1)^(1/4:ℝ)) ((r s.1)^(-K)) 0 :=
      hFill (mountedOnElementary F plan o hs hr V) s ht
    change ‖test x (length_pos x) (dagger b.b*m) V.degree
      (restore x 0 X (∑ j, a j • I.filling j))‖ ≤ _
    rw [hFillEq]
    exact masked_test_of_graph x (by unfold MountedLevel.degree; omega) hEps
      (fun n => (hSupp n).mono fun _ hk σ hnz => (hk σ hnz).2)
      (by simpa only [QG.Scalar.Microscopic.PhysicalFillingExterior.exteriorShell] using hV X hX a ha)
  · intro X hX
    have hSupport := restore_supported x (hard_energy I.phased) X
    have hInt : ∀ σ : Spins 8, Integrable (fun k => x.F.wave 8 (restore x 0 X I.hard) k σ) :=
      integrable_of_energy x ((hSupport 8).mono fun _ hk σ hnz => (hk σ hnz).2)
    refine (test_radius_mono x (mul_le_mul_of_nonneg_right hCollar.le hm.le) hInt).trans ?_
    rw [hHardEq]
    exact (hHardTest s ht X hX).trans hMassRate
  · intro X hX i
    exact (hStore P P.partnerFrame P.frame.uniform S.port_margin S.mesh_margin hm ht i (S.column i)
      (S.read i) X hX).trans hMassRate
  · exact hBudget s hTop _ _ (V.degree_le hm₁) (stored_card P.partnerFrame P.frame.uniform ht)

/-- The actual parity-installed angular axes have the full interior graph
on a common dyad tail chosen before the restricted cut. -/
theorem exists_cut_parity_interior (c : Constants) (p : Body.Calibration b)
    {τ C rate count ext : ℝ} {bound : ℕ → ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) (hC : 0 < C) (hCount : 0 ≤ count)
    (hExt : 0 < ext) (hInside : ext < dagger b.b) :
    ∃ hard : ℝ → completedHilbert.E, (∀ m > 0, Hard (elementaryInputs c).witness b m τ C (hard m)) ∧
      ∀ σ > (0:ℝ), ∀ N > (0:ℝ), ∀ l : ℕ, ∀ᶠ j : ℕ in atTop,
        ∀ {axes : WeightedAxes} {m : ℕ → ℕ}
          (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes m)
          (o : OperatingData completedHilbert) {ρ : ℝ} (hs : 0 < ρ)
          (hr : ρ ≤ (finalCut F plan o).Q.cutoff.chart.radius),
          let x := ChartRestriction.cut (finalCut F plan o) hs hr
          ∀ {w : Field x} {f : Factors x} {J : ℝ} {H : Barrier}
            (B : Canonical.BH.System w f J H),
            ∀ s : Live B, s.val.1 = j → ∀ k : ℕ,
              σ*r j ≤ mass s.val k → ∀ _hh : threshold s.val < mass s.val k,
              mass s.val k ≤ 2*s.val.2.1 →
              ∀ (P : Opening B s.val) {Cf : ℝ}
                (M : MountedMesh p P τ Cf rate count ext bound)
                (hf : Assigned x f) (hr : 1 < C ∧ τ ∈ Ioc 0 (1/2048))
                (U : Installed M hf hr hard),
                U.assembly.install.interior k (dagger b.b*mass s.val k) (r j^(1/4:ℝ)) (r j^(-N)) l := by
  have hτ₈ := hτ'.trans (by norm_num : (1/2048:ℝ) ≤ 1/8)
  obtain ⟨hard, hHard, hBody⟩ := exists_cut_mounted_body_graph c p
    (rate := rate) (bound := bound) hτ hτ₈ hC hCount hExt hInside (M := 21/5) (by norm_num)
  refine ⟨hard, hHard, fun σ hσ N hN l => ?_⟩
  let K : ℝ := N + ((2*(l+15)+6:ℕ):ℝ) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hAt := (hBody K hK 0).and
    (eventually_join_budget (N := N) (show 0 ≤ count+3 by positivity) (M := 21/5) (by norm_num) l)
  filter_upwards [eventually_mass_at_dyad_levels hAt hσ] with j hj
  intro axes m F plan o ρ hs hr x w f J H B s hs' k hk hh hTop P Cf M hf hRange U
  have hPositive : 0 < mass s.val k :=
    (mul_pos hσ (by unfold r; positivity)).trans_le hk
  have hMass : mass s.val k ≤ (21/5 : ℝ)*r s.val.1 := by
    linarith only [hTop, s.property.2.1.2]
  obtain ⟨hOne, hBudget⟩ := hj _ hk
  let i : HighLevel s.val := ⟨k, hh⟩
  let ε := r s.val.1^(-K)
  have hε : 0 ≤ ε := Real.rpow_nonneg (zero_le_one.trans (dyad_one_le s.val)) _
  have hBlock (a : P.partnerFrame.Index) :
      InteriorGraph x (fun j => U.assembly.axis i.1 j a)
        (dagger b.b*mass s.val i.1) (r s.val.1^(1/4:ℝ)) ε 0 := by
    let A := U.assembly.inputs i a
    let L := QG.Scalar.Microscopic.PhysicalLargeBodyProduct.large A hPositive.le U.assembly.narrow
    have h := hOne F plan o hs hr P hPositive hh.le hMass L (U.hard_eq i) A.separation
      (M.atLevel i) (U.level_filling_eq i) (U.stored.withIndex i a)
    simpa only [U.assembly.axis_high i] using h
  have hCost := hBudget s.val hMass _ _ ((M.atLevel i).degree_le (M.mass_ge_one i))
    (stored_card P.partnerFrame P.frame.uniform hh.le)
  have hA : 1 ≤ (1+(((M.atLevel i).degree+15:ℕ):ℝ))^15 :=
    one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hLoss : ε ≤ 3*(1+(((M.atLevel i).degree+15:ℕ):ℝ))^15*ε :=
    le_mul_of_one_le_left hε (by linarith only [hA])
  have hRate : (1+(((M.atLevel i).degree+15:ℕ):ℝ))^l *
      ((Fintype.card P.partnerFrame.Index : ℝ)*ε) ≤ r s.val.1^(-N)/2 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLoss (Nat.cast_nonneg _))
      (by positivity)).trans hCost
  have hInterior :
      U.assembly.install.interior i.1 (dagger b.b*mass s.val i.1)
        (r s.val.1^(1/4:ℝ)) (r s.val.1^(-N)) l :=
    interior_of_blocks (fun j a => U.assembly.axis i.1 j a) (fun a => a.2.2) hε l
      (Installed.occupied_support U i) hBlock hRate
  simpa only [hs'] using hInterior

end QG.Scalar.Integration.RegisteredEmission
