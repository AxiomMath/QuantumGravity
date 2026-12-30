import QG.Scalar.Integration.Shapes.RegisteredNativeCopies
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalInstalledStoredInterior

/-! The ordinary hard family and the stored interior tail before registration. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation
open Canonical.BH.IdleLaw (Live Opening)
open Canonical.BodyPlacement (Hard Large InteriorGraph)
open QG.Scalar.Microscopic.PhysicalFillingOpening (HighLevel)
open QG.Scalar.Microscopic.PhysicalInstalledPartnerBody (level)
open QG.Scalar.Microscopic.PhysicalHighBodyInstalled (FillingInput StoredInput)
open QG.Scalar.Microscopic.PhysicalHighBodyRates (eventually_join_budget eventually_mass_at_dyad_levels
  mass_rate_to_dyad stored_card dyad_one_le)
open QG.Scalar.Microscopic.PhysicalStoredInteriorBlocks (interior_of_blocks)
open QG.Scalar.Microscopic.PhysicalHighBodyFactorTails (masked_test_of_graph test_radius_mono)
open QG.Scalar.Microscopic.PhysicalFillingWindowTransfer (restore_supported)
open QG.Scalar.Microscopic.PhysicalFillingRestored (integrable_of_energy)
open QG.Scalar.Microscopic.PhysicalMaskedFillingCutGraph (length_pos)
open QG.Scalar.Microscopic.PhysicalLocalizedFillingPrice (FillingShell)
open QG.Scalar.Microscopic.StoredPartnerColumns (count)
open QG.Scalar.Microscopic.StoredAngularEnvelopeJets (envelope)
open QG.Scalar.Microscopic.StoredAngularProfiles (profile wave)
open QG.Scalar.Microscopic.PhysicalHighBodyFactorTails (stored_position_test)
open QG.Scalar.Binding (vacancyScalarSector)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (test)
open QG.Scalar.Laboratory (oneDateMarkerRadius_strict_eventually)
open private common_displacement_small from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellInterior
open private eventual_reference from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalCopyTrueMarkerInterior
open private factors filling_energy hard_energy from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighBodyInstalled
open private occupied_support from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalInstalledStoredInterior

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- The mass tail for the installed stored columns depends only on their
analytical profile, so the carrier can be supplied after that tail. -/
private theorem eventually_stored_test_uniform (c : Constants) {C η τ N : ℝ}
    (hη : 0 < η) (hτ : 0 < τ) (hτ' : τ ≤ 7/36) :
    ∀ᶠ m : ℝ in atTop, ∀ {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {H : Barrier}
      {B : Canonical.BH.System w f J H} {s : IdleLaw.Setting} {μ : Measure Mat3}
      (P : Opening B s) (D : Canonical.PartnerFrame.Data s μ),
      ∀ (_hμ : uniformFrames μ) (hp : 7*P.ports.C < C) (hd : P.d.C < C) (hm : 0 < m),
      threshold s ≤ m → ∀ (j : D.Index) (v : x.H.E),
      x.F.wave (count j.2.2) v =ᵐ[volume]
        vacancyScalarSector (wave D (envelope (τ := τ) P hp hd hm j.2.2).envelope (j.1,j.2.1)) →
      ∀ X : Space3, ‖X‖ ≤ (r s.1)^(1/4:ℝ) →
      ‖test x (length_pos x) (η*m) (count j.2.2) (restore x 0 X v)‖ ≤ m^(-N) := by
  choose K _hK hTail using fun odd =>
    QG.Scalar.Microscopic.StoredAngularFourierTail.haar_wave_exterior_rapid c odd C (η/2) τ (2*N+1)
      (half_pos hη) hτ hτ'
  filter_upwards [common_displacement_small η hη,
    eventually_ge_atTop (max (K false) (K true))] with m hShift hmK
  intro x w f J H B s μ P D hμ hp hd hm ht j v hv X hX
  let E := fun odd => (envelope (τ := τ) P hp hd hm odd).envelope
  let G := profile D (E j.2.2) (QG.Scalar.Microscopic.StoredAngularUniformCut.fixedWeights_smooth j.2.2) hμ (j.1,j.2.1)
  have hK' : K j.2.2 ≤ m := by
    cases j.2.2
    · exact (le_max_left _ _).trans hmK
    · exact (le_max_right _ _).trans hmK
  refine stored_position_test x G hv X (R₀ := (η/2)*m) (by positivity) ?_ ?_
  · linarith [hX.trans (hShift s ht)]
  · have ht' := hTail j.2.2 P D hμ hp hd hm ht (j.1,j.2.1)
    rw [mul_assoc] at ht'
    refine ht'.trans ?_
    calc
      _ ≤ m * m^(-(2*N+1)) := mul_le_mul_of_nonneg_right hK' (by positivity)
      _ = (m^(-N))^2 := by
        nth_rw 1 [← Real.rpow_one m]
        rw [← Real.rpow_add hm, ← Real.rpow_natCast, ← Real.rpow_mul hm.le]
        norm_num
        congr 1
        ring

variable {b : Radius}

/-- The body graph uses the actual filling and stored columns. Only the hard
family and the mass thresholds are chosen on the elementary Fock space. -/
private theorem exists_cut_body_graph (c : Constants) (p : Body.Calibration b)
    {τ C rate nCount ext M : ℝ} {bd : ℕ → ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1/8) (hC : 0 < C) (hCount : 0 ≤ nCount)
    (hExt : 0 < ext) (hInside : ext < dagger b.b) (hM : 0 < M) :
    ∃ hard : ℝ → completedHilbert.E, (∀ m > 0, Hard (elementaryInputs c).witness b m τ C (hard m)) ∧
      ∀ N > (0 : ℝ), ∀ l : ℕ, ∀ᶠ m : ℝ in atTop,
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
              FillingInput I.filling p m τ rate nCount ext bd →
              StoredInput P m τ C hm I.partner →
              InteriorGraph x axis (dagger b.b*m) ((r s.1)^(1/4:ℝ)) ((r s.1)^(-N)) l := by
  let x₀ := (elementaryInputs c).witness
  obtain ⟨hard, hHard, hHardTail⟩ :=
    QG.Scalar.Microscopic.PhysicalHighBodyFactorTails.exists_hard_test_family x₀ b hτ (hτ'.trans_lt (by norm_num)) hC
  obtain ⟨η, hη, hCollar⟩ := Canonical.ReferenceShell.collarInside b
  refine ⟨hard, hHard, fun N hN l => ?_⟩
  let K : ℝ := N + ((2*(l+15)+6:ℕ):ℝ) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hMasked := QG.Scalar.Microscopic.PhysicalHighBodyMaskedMass.eventually_masked_mass_number_graph x₀ p hτ hτ'
    (rate := rate) (bound := bd) hCount hExt hInside (B := 8) (by norm_num) hK 0
  have hStored := eventually_stored_test_uniform c (C := C) (hExt.trans hInside) hτ
    (hτ'.trans (by norm_num)) (N := 2*K)
  filter_upwards [hMasked, hStored, hHardTail η (2*K) hη (by positivity),
    eventually_join_budget (N := N) hCount hM l,
    eventual_reference (oneDateMarkerRadius_strict_eventually hτ')] with m hFill hStore hHardTest hBudget hReference
  intro axes degrees F plan o ρ hs hr x w f J H B s P hm ht hTop d axis I hEq hSep A S
  obtain ⟨_, _, hGuard⟩ := hReference A.q A.scale_eq
  let data := factors I A S hSep hτ' hGuard.le
  have hMassRate : m^(-(2*K)) ≤ (r s.1)^(-K) := by
    simpa only [neg_mul] using mass_rate_to_dyad hK.le ht
  have hEps : 0 ≤ (r s.1)^(-K) := Real.rpow_nonneg (zero_le_one.trans (dyad_one_le s)) _
  apply QG.Scalar.Microscopic.PhysicalHighBodyInterior.interiorGraph data hEps l
  · intro X hX a ha
    obtain ⟨u, hu, hf, he⟩ := A.synthesis a ha
    have hSupp := restore_supported x (filling_energy A hτ' hGuard.le a ha) X
    let W : FillingShell x₀ p m τ rate nCount ext bd := { A.shell with }
    have hGraph := hFill W A.q A.bands A.scale_eq A.marker A.marker_norm A.marker_wave
      A.marker_off u hu hf A.marker_in (8 : ℂ) (by norm_num) s ht X hX
    change ‖test x (length_pos x) (dagger b.b*m) (A.shell.degree+3)
      (restore x 0 X (∑ j, a j • I.filling j))‖ ≤ _
    refine masked_test_of_graph x (by omega) hEps
      (fun n => (hSupp n).mono fun _ hk σ hnz => (hk σ hnz).2) ?_
    rw [he]
    exact hGraph
  · intro X hX
    have hSupport := restore_supported x (hard_energy I.phased) X
    have hInt : ∀ σ : Spins 8, Integrable (fun k => x.F.wave 8 (restore x 0 X I.hard) k σ) :=
      integrable_of_energy x ((hSupport 8).mono fun _ hk σ hnz => (hk σ hnz).2)
    refine (test_radius_mono x (mul_le_mul_of_nonneg_right hCollar.le hm.le) hInt).trans ?_
    rw [hEq]
    exact (hHardTest s ht X hX).trans hMassRate
  · intro X hX i
    exact (hStore P P.partnerFrame P.frame.uniform S.port_margin S.mesh_margin hm ht i (S.column i)
      (S.read i) X hX).trans hMassRate
  · have hNCount : ((A.shell.degree+3:ℕ):ℝ) ≤ nCount*m^2 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using A.shell.count_with_marker
    exact hBudget s hTop _ _ hNCount (stored_card P.partnerFrame P.frame.uniform ht)

/-- One elementary hard family and one eventual dyad tail serve every
restricted registered cut with its original installed partner axes. -/
theorem exists_cut_hard_interior (c : Constants) (p : Body.Calibration b)
    {τ C rate nCount ext : ℝ} {bd : ℕ → ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) (hC : 0 < C) (hCount : 0 ≤ nCount)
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
              σ*r j ≤ mass s.val k → threshold s.val < mass s.val k → mass s.val k ≤ 2*s.val.2.1 →
              ∀ (P : Opening B s.val)
                (U : QG.Scalar.Microscopic.PhysicalInstalledStoredInterior.Stage p P τ C rate nCount ext bd hard),
                U.assembly.install.interior k (dagger b.b*mass s.val k) (r j^(1/4:ℝ)) (r j^(-N)) l := by
  have hτ₈ := hτ'.trans (by norm_num : (1/2048:ℝ) ≤ 1/8)
  obtain ⟨hard, hHard, hBody⟩ := exists_cut_body_graph c p (rate := rate) (bd := bd)
    hτ hτ₈ hC hCount hExt hInside (M := 21/5) (by norm_num)
  refine ⟨hard, hHard, fun σ hσ N hN l => ?_⟩
  let K : ℝ := N + ((2*(l+15)+6:ℕ):ℝ) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hAt := (hBody K hK 0).and
    ((eventually_join_budget (N := N) hCount (M := 21/5) (by norm_num) l).and
      (eventual_reference (oneDateMarkerRadius_strict_eventually hτ₈)))
  filter_upwards [eventually_mass_at_dyad_levels hAt hσ] with j hj
  intro axes m F plan o ρ hs hr x w f J H B s hs' k hk ht hTop P U
  have hPositive : 0 < mass s.val k :=
    (mul_pos hσ (by unfold r; positivity)).trans_le hk
  have hMass : mass s.val k ≤ (21/5 : ℝ)*r s.val.1 := by
    linarith only [hTop, s.property.2.1.2]
  obtain ⟨hOne, hBudget, hRef⟩ := hj _ hk
  let i : HighLevel s.val := ⟨k, ht⟩
  have hInterior :
      U.assembly.install.interior i.1 (dagger b.b*mass s.val i.1)
        (r s.val.1^(1/4:ℝ)) (r s.val.1^(-N)) l := by
    obtain ⟨W, hWT, hWC, T, Cf, G, VAll, hHAll⟩ := U
    subst τ C
    let V := VAll i
    obtain ⟨_, _, hGuard⟩ := hRef V.q V.scale_eq
    let ε := r s.val.1^(-K)
    have hε : 0 ≤ ε := Real.rpow_nonneg (zero_le_one.trans (dyad_one_le s.val)) _
    have hBlock (a : P.partnerFrame.Index) : InteriorGraph x
        (fun j => G.axis i.1 j a) (dagger b.b*mass s.val i.1) (r s.val.1^(1/4:ℝ)) ε 0 := by
      let A := G.inputs i a
      let L := QG.Scalar.Microscopic.PhysicalLargeBodyProduct.large A hPositive.le G.narrow
      have h := hOne F plan o hs hr P hPositive ht.le hMass L (hHAll i) A.separation V (T.withIndex i a)
      simpa only [G.axis_high i] using h
    have hNC : ((V.shell.degree+3:ℕ):ℝ) ≤ nCount*(mass s.val i.1)^2 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using V.shell.count_with_marker
    have hCost := hBudget s.val hMass _ _ hNC (stored_card P.partnerFrame P.frame.uniform ht.le)
    have hA : 1 ≤ (1+((V.shell.degree+3+15:ℕ):ℝ))^15 :=
      one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have hLoss : ε ≤ 3*(1+((V.shell.degree+3+15:ℕ):ℝ))^15*ε :=
      le_mul_of_one_le_left hε (by linarith only [hA])
    have hRate : (1+((V.shell.degree+3+15:ℕ):ℝ))^l * ((Fintype.card P.partnerFrame.Index : ℝ)*ε) ≤
        r s.val.1^(-N)/2 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLoss (Nat.cast_nonneg _))
        (by positivity)).trans hCost
    exact interior_of_blocks (fun j a => G.axis i.1 j a) (fun a => a.2.2) hε l
      (occupied_support G i V hτ₈ hGuard.le) hBlock hRate
  simpa only [hs'] using hInterior

end QG.Scalar.Integration.RegisteredEmission
