import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighBodyInterior
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighBodyRates
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighBodyMaskedMass
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeBodyProduct

/-! The exterior graph of the original installed high-body opening. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalHighBodyInstalled

open BodyPlacement (InteriorGraph Supported Large Hard Partner nearestScale)
open BandFockProduct (InRegion join eq_of_coherent join_coherent)
open PhysicalFillingGeometry (Bands scale)
open PhysicalLocalizedFillingPrice (FillingShell momentumBudget windowWidth)
open PhysicalFillingCentreCut (cut cut_wave)
open PhysicalMaskedFillingInterior (markerRegion markerRegion_measurable)
open PhysicalMaskedFillingProduct (join_energy_support)
open PhysicalMaskedFillingMarker (marker_energy)
open PhysicalCopyTrueMarker (referenceRadius referenceScale)
open PhysicalFillingWindowTransfer (restore_supported)
open PhysicalMaskedFillingCutGraph (length_pos)
open PhysicalFillingRestored (integrable_of_energy)
open FlatMarkerPhysical (coefficient)
open StoredAngularEnvelopeJets (envelope)
open StoredAngularProfiles (profile wave)
open StoredAngularUniformCut (fixedWeights_smooth)
open StoredPartnerColumns (count)
open QG.Scalar.Binding (vacancyScalarSector)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (test)
open PhysicalHighBodyFactorTails (stored_single_sector masked_test_of_graph test_radius_mono)
open PhysicalHighBodyRates (mass_rate_to_dyad stored_card)
open private eventual_reference from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalCopyTrueMarkerInterior
open private hardMeas partnerMeas soft_region hard_region partner_region outside
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeBodyProduct
open private weighted_norm_sum_sq from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictIncidentGram
open QG.Scalar.Laboratory (oneDateMarkerRadius_strict_eventually)

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {s : IdleLaw.Setting} {m τ C : ℝ} {d : ℕ}

/-- The original normalized coherent filling synthesis and copy-true marker. -/
structure FillingInput (filling : Fin d → x.H.E) (p : Body.Calibration b)
    (m τ rate count exteriorRadius : ℝ) (bound : ℕ → ℝ) where
  shell : FillingShell x p m τ rate count exteriorRadius bound
  q : ℕ
  bands : Bands q
  scale_eq : scale q = nearestScale m
  marker : x.H.E
  marker_norm : ‖marker‖ = 1
  marker_wave : x.F.wave 3 marker =ᵐ[volume] coefficient c bands.pos τ
  marker_off : ∀ n, n ≠ 3 → x.F.wave n marker =ᵐ[volume] 0
  marker_in : InRegion x (markerRegion (c := c) m) marker
  gram : Orthonormal ℂ filling
  synthesis : ∀ a : Fin d → ℂ, (∑ j, ‖a j‖^2) ≤ 1 →
    ∃ (u : shell.coefficients) (_ : ‖u‖ ≤ 1)
      (hf : InRegion x (markerRegion (c := c) m)ᶜ (shell.install u)),
      (∑ j, a j • filling j) = (8 : ℂ) • cut x (momentumBudget q τ)
        (join (markerRegion_measurable m) hf marker_in)

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F}

/-- The actual stored factors expanded in the original, already installed angular frame. -/
structure StoredInput (P : QG.Canonical.BH.IdleLaw.Opening B s) (m τ C : ℝ)
    (hm : 0 < m) (stored : Fin d → x.H.E) where
  port_margin : 7*P.ports.C < C
  mesh_margin : P.d.C < C
  column : P.partnerFrame.Index → x.H.E
  carries : PartnerFrame.Carries P.partnerFrame x column
  placed : ∀ i, Partner x s P.d.partner m τ C (column i)
  read : ∀ i, x.F.wave (count i.2.2) (column i) =ᵐ[volume]
    vacancyScalarSector (wave P.partnerFrame
      (envelope (τ := τ) P port_margin mesh_margin hm i.2.2).envelope (i.1,i.2.1))
  coordinates : Fin d → P.partnerFrame.Index → ℂ
  expansion : ∀ j, stored j = ∑ i, coordinates j i • column i

private theorem norm_sum_sq {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : ι → E} (hv : Orthonormal ℂ v) (a : ι → ℂ) : ‖∑ i, a i • v i‖^2 = ∑ i, ‖a i‖^2 := by
  rw [weighted_norm_sum_sq _ a]
  · simp only [hv.norm_eq_one, one_pow, mul_one]
  · intro i j h
    rw [orthonormal_iff_ite.mp hv, ite_eq_right h]

/-- Columnwise identities for the normalized cut extend to the entire
coherent unit ball by linearity of the physical join with a fixed marker. -/
theorem FillingInput.of_columns {filling : Fin d → x.H.E} {rate nCount ext : ℝ} {bd : ℕ → ℝ}
    (W : FillingShell x p m τ rate nCount ext bd) (q : ℕ) (bands : Bands q)
    (hq : scale q = nearestScale m) (T : x.H.E) (hT : ‖T‖ = 1)
    (hw : x.F.wave 3 T =ᵐ[volume] coefficient c bands.pos τ)
    (hz : ∀ n, n ≠ 3 → x.F.wave n T =ᵐ[volume] 0)
    (hTi : InRegion x (markerRegion (c := c) m) T)
    (hSep : Disjoint (Body.filling (nearestScale m)) (BodyPlacement.markerBand (nearestScale m)))
    (v : Fin d → W.coefficients) (hv : Orthonormal ℂ v) (hg : Orthonormal ℂ filling)
    (hColumn : ∀ j, ∃ hf : InRegion x (markerRegion (c := c) m)ᶜ (W.install (v j)),
      filling j = (8 : ℂ) • cut x (momentumBudget q τ) (join (markerRegion_measurable m) hf hTi)) :
    Nonempty (FillingInput filling p m τ rate nCount ext bd) := by
  have hf (u : W.coefficients) : InRegion x (markerRegion (c := c) m)ᶜ (W.install u) :=
    fun n => (W.support u n).mono fun _ hk σ hnz j => Set.disjoint_left.mp hSep ((hk σ hnz).2.1 j)
  let L (u : W.coefficients) := join (markerRegion_measurable m) (hf u) hTi
  refine ⟨⟨W, q, bands, hq, T, hT, hw, hz, hTi, hg, ?_⟩⟩
  intro a ha
  let u := ∑ j, a j • v j
  have hu : ‖u‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    dsimp only [u]
    rwa [norm_sum_sq hv, one_pow]
  have hJoin : L u = ∑ j, a j • L (v j) := by
    apply eq_of_coherent
    intro g hg'
    simp only [L, join_coherent _ _ _ hg', u, map_sum, map_smul, inner_sum, inner_smul_right,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hZ (j : Fin d) : filling j = (8 : ℂ) • cut x (momentumBudget q τ) (L (v j)) := by
    obtain ⟨_, h⟩ := hColumn j
    exact h
  refine ⟨u, hu, hf u, ?_⟩
  change _ = (8 : ℂ) • cut x (momentumBudget q τ) (L u)
  rw [hJoin, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hZ j, map_smul, smul_comm]

private theorem energy_bound {E e k : ℝ} {p : Space3}
    (h : |E-e| + ‖p‖ ≤ k) : E ≤ e+k := by
  linarith [le_abs_self (E-e), norm_nonneg p]

private theorem hard_energy {v : x.H.E} (h : Hard x b m τ C v) :
    Supported x v (fun n k _ => n = 8 ∧ Body.energy c k ≤ m+C*m^(-1+τ)) :=
  fun n => (LargeBodyReads.hard_support h n).mono fun _ hk σ hnz =>
    ⟨(hk σ hnz).1, energy_bound (hk σ hnz).2.2⟩

variable {P : QG.Canonical.BH.IdleLaw.Opening B s} {hm : 0 < m}
  {stored fill : Fin d → x.H.E} {rate nCount ext : ℝ} {bd : ℕ → ℝ}

private theorem stored_energy (S : StoredInput P m τ C hm stored) (i : P.partnerFrame.Index) :
    Supported x (S.column i) (fun n k _ => n = count i.2.2 ∧
      Body.energy c k ≤ P.d.partner+C*m^(-1+τ)) := by
  let G := profile P.partnerFrame (envelope (τ := τ) P S.port_margin S.mesh_margin hm i.2.2).envelope
      (fixedWeights_smooth i.2.2) P.frame.uniform (i.1,i.2.1)
  have hOff := stored_single_sector x G (S.placed i).1 (S.read i)
  intro n
  by_cases hn : n = count i.2.2
  · exact (LargeBodyReads.partner_support (S.placed i) n).mono fun _ hk σ hnz =>
      ⟨hn, energy_bound (hk σ hnz).2.2⟩
  · filter_upwards [hOff n hn] with k hk σ hnz
    exact (hnz (congrFun hk σ)).elim

private def fillingEnergy (A : FillingInput fill p m τ rate nCount ext bd) : ℝ :=
  (PhysicalLargeFilling.target p m + windowWidth m τ) + 3 * (scale A.q)^(-2/5:ℝ)

private theorem filling_energy (A : FillingInput fill p m τ rate nCount ext bd)
    (hτ : τ ≤ 1/8) (hMarker : referenceRadius A.q τ ≤ (20*referenceScale A.q^(3/4:ℝ))⁻¹)
    (a : Fin d → ℂ) (ha : (∑ j, ‖a j‖^2) ≤ 1) :
    Supported x (∑ j, a j • fill j) (fun n k _ =>
      n = A.shell.degree+3 ∧ Body.energy c k ≤ fillingEnergy A) := by
  obtain ⟨u, _, hf, he⟩ := A.synthesis a ha
  rw [he]
  have hF : Supported x (A.shell.install u) (fun n k _ =>
      n = A.shell.degree ∧ Body.energy c k ≤ PhysicalLargeFilling.target p m + windowWidth m τ) :=
    fun n => (A.shell.support u n).mono fun _ hk σ hnz =>
      ⟨(hk σ hnz).1, by linarith [lt_of_abs_lt (hk σ hnz).2.2.1]⟩
  have hT := marker_energy x A.bands hτ A.marker_wave A.marker_off hMarker
  have hV := join_energy_support (markerRegion_measurable m) hf A.marker_in hF hT
  let v := join (markerRegion_measurable m) hf A.marker_in
  let z := cut x (momentumBudget A.q τ) v
  intro n
  filter_upwards [hV n, cut_wave x (momentumBudget A.q τ) n v,
    (visitSectors x).wave_smul n (8 : ℂ) z] with k hk hcut hsmul σ hnz
  change x.F.wave n ((8 : ℂ) • z) k σ ≠ 0 at hnz
  rw [show x.F.wave n ((8 : ℂ) • z) k σ = (8 : ℂ) * x.F.wave n z k σ from congrFun hsmul σ,
    show x.F.wave n z k σ = PhysicalFillingCentreCut.unitMask
      ((momentumBudget A.q τ)⁻¹ • Body.momentum c k) * x.F.wave n v k σ from congrFun hcut σ] at hnz
  exact hk σ (right_ne_zero_of_mul (right_ne_zero_of_mul hnz))

private def factors {axis : Fin d → x.H.E} (I : Large x p s P.d.partner m τ C axis)
    (A : FillingInput I.filling p m τ rate nCount ext bd)
    (S : StoredInput P m τ C hm I.partner) (hSep : LargeBodyReads.Separation s m C)
    (hτ : τ ≤ 1/8) (hMarker : referenceRadius A.q τ ≤ (20*referenceScale A.q^(3/4:ℝ))⁻¹) :
    PhysicalHighBodyInterior.Factors (ι := P.partnerFrame.Index) x axis (A.shell.degree+3) where
  filling := I.filling
  hard := I.hard
  partner := S.column
  odd := fun i => i.2.2
  coefficients := S.coordinates
  coefficient_bound j i := by
    have hS : Orthonormal ℂ S.column := orthonormal_iff_ite.mpr S.carries.1
    have h := norm_sum_sq hS (S.coordinates j)
    rw [← S.expansion j, (I.stored j).1, one_pow] at h
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow, h]
    exact Finset.single_le_sum (f := fun k => ‖S.coordinates j k‖^2)
      (fun k _ => sq_nonneg ‖S.coordinates j k‖) (Finset.mem_univ i)
  hardBand := frequency c ⁻¹' Body.hardBand m
  storedBand := frequency c ⁻¹' BodyPlacement.partnerBand s C
  hardBand_measurable := hardMeas m
  storedBand_measurable := partnerMeas s C
  filling_outside_hard j := outside (soft_region (I.filled j)) hSep.soft_hard
  filling_outside_stored j := outside (soft_region (I.filled j)) hSep.soft_partner
  hard_in := hard_region I.phased
  hard_outside_stored := outside (hard_region I.phased) hSep.hard_partner
  partner_in i := partner_region (S.placed i)
  filling_energy := fillingEnergy A
  hard_energy := m+C*m^(-1+τ)
  partner_energy := P.d.partner+C*m^(-1+τ)
  filling_support j := by
    let a : Fin d → ℂ := fun k => if k = j then 1 else 0
    have ha : (∑ k, ‖a k‖^2) ≤ 1 := by simp [a, apply_ite norm, apply_ite (·^2)]
    simpa [a, apply_ite (fun z : ℂ => z • I.filling _)] using filling_energy A hτ hMarker a ha
  hard_support := hard_energy I.phased
  partner_support := stored_energy S
  filling_bound a ha := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rwa [norm_sum_sq A.gram, one_pow]
  hard_bound := I.phased.2.1.le
  partner_bound i := (S.placed i).1.le
  product j := by simpa only [← S.expansion j] using I.product j

/-- Choose the single physical hard family before fixing the graph order or decay power.
The conclusion concerns the exact opening axes, and uses the aperture at the actual mass. -/
theorem exists_hard_with_eventually_interior (x : Realized c) (p : Body.Calibration b)
    {τ C rate nCount ext M : ℝ} {bd : ℕ → ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1/8) (hC : 0 < C) (hCount : 0 ≤ nCount)
    (hExt : 0 < ext) (hInside : ext < dagger b.b) (hM : 0 < M) :
    ∃ hard : ℝ → x.H.E, (∀ m > 0, Hard x b m τ C (hard m)) ∧
      ∀ N > (0 : ℝ), ∀ l : ℕ, ∀ᶠ m : ℝ in atTop,
        ∀ {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
          {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
          (P : QG.Canonical.BH.IdleLaw.Opening B s), ∀ (hm : 0 < m),
          threshold s ≤ m → m ≤ M*r s.1 →
          ∀ {d : ℕ} {axis : Fin d → x.H.E} (I : Large x p s P.d.partner m τ C axis),
            I.hard = hard m → LargeBodyReads.Separation s m C →
            FillingInput I.filling p m τ rate nCount ext bd →
            StoredInput P m τ C hm I.partner →
            InteriorGraph x axis (dagger b.b*m) ((r s.1)^(1/4:ℝ)) ((r s.1)^(-N)) l := by
  obtain ⟨hard, hHard, hHardTail⟩ :=
    PhysicalHighBodyFactorTails.exists_hard_test_family x b hτ (hτ'.trans_lt (by norm_num)) hC
  obtain ⟨η, hη, hCollar⟩ := ReferenceShell.collarInside b
  refine ⟨hard, hHard, fun N hN l => ?_⟩
  let K : ℝ := N + ((2*(l+15)+6:ℕ):ℝ) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hStoredRadius := hExt.trans hInside
  have hMasked := PhysicalHighBodyMaskedMass.eventually_masked_mass_number_graph x p hτ hτ'
    (rate := rate) (bound := bd) hCount hExt hInside (B := 8) (by norm_num) hK 0
  have hStored := PhysicalHighBodyRates.eventually_stored_test x (C := C) hStoredRadius hτ
    (hτ'.trans (by norm_num)) (N := 2*K)
  filter_upwards [hMasked, hStored, hHardTail η (2*K) hη (by positivity),
    PhysicalHighBodyRates.eventually_join_budget (N := N) hCount hM l,
    eventual_reference (oneDateMarkerRadius_strict_eventually hτ')] with m hFill hStore hHardTest hBudget hReference
  intro w f J F B s P hm ht hTop d axis I hEq hSep A S
  obtain ⟨_, _, hGuard⟩ := hReference A.q A.scale_eq
  let data := factors I A S hSep hτ' hGuard.le
  have hMassRate : m^(-(2*K)) ≤ (r s.1)^(-K) := by
    simpa only [neg_mul] using mass_rate_to_dyad hK.le ht
  have hEps : 0 ≤ (r s.1)^(-K) :=
    Real.rpow_nonneg (zero_le_one.trans (PhysicalHighBodyRates.dyad_one_le s)) _
  apply PhysicalHighBodyInterior.interiorGraph data hEps l
  · intro X hX a ha
    obtain ⟨u, hu, hf, he⟩ := A.synthesis a ha
    have hSupp := restore_supported x (filling_energy A hτ' hGuard.le a ha) X
    have hGraph := hFill A.shell A.q A.bands A.scale_eq A.marker A.marker_norm A.marker_wave
      A.marker_off u hu hf A.marker_in (8 : ℂ) (by norm_num) s ht X hX
    change ‖test x (length_pos x) (dagger b.b*m) (A.shell.degree+3)
      (restore x 0 X (∑ j, a j • I.filling j))‖ ≤ _
    exact masked_test_of_graph x (by omega) hEps
      (fun n => (hSupp n).mono fun _ hk σ hnz => (hk σ hnz).2) (by simpa only [he] using hGraph)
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

end QG.Scalar.Microscopic.PhysicalHighBodyInstalled
