import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalParityFillingInstall

/-! The full high-body graph using the mounted parity-selected degree. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalInstalledParityFilling

open QG.Canonical.BH.IdleLaw (Feed Live)
open BodyPlacement (InteriorGraph Supported Large Hard nearestScale)
open PhysicalFillingGeometry (scale)
open PhysicalLocalizedFillingPrice (windowWidth)
open PhysicalHighBodyInstalled (StoredInput)
open PhysicalHighBodyFactorTails (masked_test_of_graph test_radius_mono)
open PhysicalHighBodyRates (mass_rate_to_dyad stored_card eventually_join_budget
  eventually_live_mass_levels dyad_one_le)
open PhysicalFillingWindowTransfer (restore_supported)
open PhysicalFillingRestored (integrable_of_energy)
open PhysicalMaskedFillingCutGraph (length_pos)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (test)
open PhysicalFillingOpening (HighLevel)
open PhysicalInstalledPartnerBody (level)
open PhysicalInstalledStoredFrame (mass_pos)
open PhysicalStoredInteriorBlocks (interior_of_blocks)
open private hardMeas partnerMeas soft_region hard_region partner_region outside softHard_outside
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeBodyProduct
open private norm_sum_sq hard_energy stored_energy from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighBodyInstalled
open private sum_supported join_energy_support from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighBodyInterior
open private scalar_support from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalMaskedFillingCutGraph

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {s : IdleLaw.Setting}
  {P : QG.Canonical.BH.IdleLaw.Opening B s} {m τ C Cf rate count ext : ℝ}
  {bound : ℕ → ℝ} {d : ℕ} {hm : 0 < m}

def MountedLevel.energy (V : MountedLevel (x := x) p m τ rate count ext bound d) : ℝ :=
  PhysicalLargeFilling.target p m + windowWidth m τ +
    3*((nearestScale m)^(-3/5:ℝ) + (nearestScale m)^(-3/5:ℝ)/30) +
    3*(scale V.compressed.input.q)^(-2/5:ℝ)

theorem MountedLevel.support (V : MountedLevel (x := x) p m τ rate count ext bound d) (j : Fin d) :
    Supported x (V.vector j) (fun n k _ => n = V.degree ∧ Body.energy c k ≤ V.energy) := by
  let L := V.compressed
  by_cases h : V.even = true
  · rw [V.even_column h]
    simpa only [MountedLevel.degree, MountedLevel.energy, ite_eq_left h,
      PhysicalDoubleMarkerMount.column] using scalar_support x
        (PhysicalDoubleMarkerMount.cut_energy L.input V.room V.secondary (L.coefficients (ket j))) 8
  · rw [V.odd_column (Bool.eq_false_of_not_eq_true h)]
    intro n
    refine (L.input.raw_reads (L.coefficients (ket j)) V.room.τ_le L.guard n).mono fun k hk σ hnz => ?_
    obtain ⟨hN, _, _, hPrice, _, hCap⟩ := hk σ hnz
    refine ⟨by simpa only [MountedLevel.degree, ite_eq_right h, add_zero] using hN, ?_⟩
    have hS : 0 ≤ (nearestScale m)^(-3/5:ℝ) :=
      Real.rpow_nonneg (L.input.scale_eq ▸ pow_nonneg (Nat.cast_nonneg L.input.q) _) _
    unfold MountedLevel.energy
    change |Body.bandSum c k (Body.filling (scale L.input.q)) - PhysicalLargeFilling.target p m| <
      windowWidth m τ at hPrice
    linarith [(abs_lt.mp hPrice).2]

private def mountedFactors {axis : Fin d → x.H.E} (I : Large x p s P.d.partner m τ C axis)
    (V : MountedLevel (x := x) p m τ rate count ext bound d) (hFill : I.filling = V.vector)
    (S : StoredInput P m τ C hm I.partner) (hSep : LargeBodyReads.Separation s m C) :
    PhysicalHighBodyInterior.Factors (ι := P.partnerFrame.Index) x axis V.degree where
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
  filling_energy := V.energy
  hard_energy := m+C*m^(-1+τ)
  partner_energy := P.d.partner+C*m^(-1+τ)
  filling_support j := by rw [hFill]; exact V.support j
  hard_support := hard_energy I.phased
  partner_support := stored_energy S
  filling_bound a ha := by
    rw [hFill]
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rwa [norm_sum_sq (orthonormal_iff_ite.mpr V.gram), one_pow]
  hard_bound := I.phased.2.1.le
  partner_bound i := (S.placed i).1.le
  product j := by simpa only [← S.expansion j] using I.product j

/-- The same chosen hard family works for both mounted particle degrees;
all rate thresholds are chosen after the hard family and before the level. -/
theorem exists_hard_with_eventually_body_graph (x : Realized c) (p : Body.Calibration b)
    {τ C rate count ext M : ℝ} {bound : ℕ → ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1/8) (hC : 0 < C) (hCount : 0 ≤ count)
    (hExt : 0 < ext) (hInside : ext < dagger b.b) (hM : 0 < M) :
    ∃ hard : ℝ → x.H.E, (∀ m > 0, Hard x b m τ C (hard m)) ∧
      ∀ N > (0:ℝ), ∀ l : ℕ, ∀ᶠ m : ℝ in atTop,
        ∀ {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
          {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
          (P : QG.Canonical.BH.IdleLaw.Opening B s), ∀ (hm : 0 < m),
          threshold s ≤ m → m ≤ M*r s.1 →
          ∀ {d : ℕ} {axis : Fin d → x.H.E} (I : Large x p s P.d.partner m τ C axis),
          I.hard = hard m → LargeBodyReads.Separation s m C →
          ∀ (V : MountedLevel (x := x) p m τ rate count ext bound d),
          I.filling = V.vector → StoredInput P m τ C hm I.partner →
          InteriorGraph x axis (dagger b.b*m) ((r s.1)^(1/4:ℝ)) ((r s.1)^(-N)) l := by
  obtain ⟨hard, hHard, hHardTail⟩ :=
    PhysicalHighBodyFactorTails.exists_hard_test_family x b hτ (hτ'.trans_lt (by norm_num)) hC
  obtain ⟨η, hη, hCollar⟩ := ReferenceShell.collarInside b
  refine ⟨hard, hHard, fun N hN l => ?_⟩
  let K : ℝ := N + ((2*(l+15)+6:ℕ):ℝ) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hStoredRadius := hExt.trans hInside
  have hMasked := eventually_mounted_number_graph (x := x) (p := p) (rate := rate) (bound := bound)
    hτ hτ' hCount hExt hInside hK 0
  have hStored := PhysicalHighBodyRates.eventually_stored_test x (C := C) hStoredRadius hτ
    (hτ'.trans (by norm_num)) (N := 2*K)
  filter_upwards [hMasked, hStored, hHardTail η (2*K) hη (by positivity),
    eventually_join_budget (N := N) (show 0 ≤ count+3 by positivity) hM l,
    eventually_ge_atTop (1 : ℝ)] with m hFill hStore hHardTest hBudget hm₁
  intro w f J F B s P hm ht hTop d axis I hHardEq hSep V hFillEq S
  let data := mountedFactors I V hFillEq S hSep
  have hMassRate : m^(-(2*K)) ≤ (r s.1)^(-K) := by
    simpa only [neg_mul] using mass_rate_to_dyad hK.le ht
  have hEps : 0 ≤ (r s.1)^(-K) :=
    Real.rpow_nonneg (zero_le_one.trans (dyad_one_le s)) _
  apply PhysicalHighBodyInterior.interiorGraph data hEps l
  · intro X hX a ha
    have hSupp := restore_supported x (sum_supported a V.support) X
    have hGraph := hFill V s ht X hX a ha
    change ‖test x (length_pos x) (dagger b.b*m) V.degree
      (restore x 0 X (∑ j, a j • I.filling j))‖ ≤ _
    rw [hFillEq]
    exact masked_test_of_graph x (by unfold MountedLevel.degree; omega) hEps
      (fun n => (hSupp n).mono fun _ hk σ hnz => (hk σ hnz).2)
      (by simpa only [PhysicalFillingExterior.exteriorShell] using hGraph)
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

variable {M : MountedMesh p P τ Cf rate count ext bound}
  {hf : Assigned x f} {hr : 1 < C ∧ τ ∈ Ioc 0 (1/2048)} {hard : ℝ → x.H.E}
  (I : Installed M hf hr hard)

theorem Installed.level_filling_eq (i : HighLevel s) :
    (level (PhysicalLowBodyRotation.bodies P I.large hf hr) i).filling = (M.atLevel i).vector :=
  funext fun j => I.bodies_filling_eq i.1 _ i.2 j

/-- Transfer the assembled angular graph along the literal equality of the
feed's partner axes at the same level. -/
theorem Installed.feed_interior (G : Feed p P) {m : ℕ} {R shift δ : ℝ} {l : ℕ}
    (hAxes : ∀ j a, G.partner.axis m j a = I.assembly.install.axis m j a)
    (h : I.assembly.install.interior m R shift δ l) :
    G.partner.interior m R shift δ l := by
  simpa only [QG.Canonical.PartnerBody.Data.interior, hAxes] using h

private theorem Installed.occupied_support (i : HighLevel s) (j : Fin (dimension P.d i.1))
    (a : P.partnerFrame.Index) :
    Supported x (I.assembly.axis i.1 j a) (fun n k _ =>
      n = (M.atLevel i).degree+8+StoredPartnerColumns.count a.2.2 ∧
        Body.energy c k ≤ (M.atLevel i).energy + (mass s i.1 + C*(mass s i.1)^(-1+τ)) +
          (P.d.partner + C*(mass s i.1)^(-1+τ))) := by
  let U := I.assembly.inputs i a
  let S := I.stored.withIndex (d := dimension P.d i.1) i a
  rw [I.assembly.axis_high i j, PhysicalLargeBodyProduct.column]
  have hFill : U.filling = (M.atLevel i).vector := I.level_filling_eq i
  have hPartner (j : Fin (dimension P.d i.1)) : U.partner j = S.column a := rfl
  exact join_energy_support (partnerMeas s C) (softHard_outside U j) (partner_region (U.stored j))
    (join_energy_support (hardMeas (mass s i.1))
      (outside (soft_region (U.filled j)) U.separation.soft_hard) (hard_region U.phased)
      (by rw [hFill]; exact (M.atLevel i).support j) (hard_energy U.phased))
    (by rw [hPartner]; exact stored_energy S a)

/-- The installed angular family on the original live aperture, with the
actual parity-selected filling counted in every occupied sector. -/
theorem exists_hard_with_live_interior (p : Body.Calibration b)
    {τ C rate count ext : ℝ} {bound : ℕ → ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) (hC : 0 < C) (hCount : 0 ≤ count)
    (hExt : 0 < ext) (hInside : ext < dagger b.b) :
    ∃ hard : ℝ → x.H.E, (∀ m > 0, Hard x b m τ C (hard m)) ∧
      ∀ σ > (0:ℝ), ∀ N > (0:ℝ), ∀ l : ℕ, ∀ᶠ j : ℕ in atTop,
        ∀ s : Live B, s.val.1 = j → ∀ k : ℕ,
          σ*r j ≤ mass s.val k → ∀ _hh : threshold s.val < mass s.val k,
          mass s.val k ≤ 2*s.val.2.1 →
          ∀ (P : QG.Canonical.BH.IdleLaw.Opening B s.val) {Cf : ℝ}
            (M : MountedMesh p P τ Cf rate count ext bound)
            (hf : Assigned x f) (hr : 1 < C ∧ τ ∈ Ioc 0 (1/2048))
            (U : Installed M hf hr hard),
            U.assembly.install.interior k (dagger b.b*mass s.val k) (r j^(1/4:ℝ)) (r j^(-N)) l := by
  have hτ₈ := hτ'.trans (by norm_num : (1/2048:ℝ) ≤ 1/8)
  obtain ⟨hard, hHard, hBody⟩ := exists_hard_with_eventually_body_graph x p
    (rate := rate) (bound := bound) hτ hτ₈ hC hCount hExt hInside (M := 21/5) (by norm_num)
  refine ⟨hard, hHard, fun σ hσ N hN l => ?_⟩
  let K : ℝ := N + ((2*(l+15)+6:ℕ):ℝ) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let A (s : IdleLaw.Setting) (m : ℝ) : Prop :=
    ∀ (P : QG.Canonical.BH.IdleLaw.Opening B s) {Cf : ℝ}
      (M : MountedMesh p P τ Cf rate count ext bound)
      (hf : Assigned x f) (hr : 1 < C ∧ τ ∈ Ioc 0 (1/2048))
      (U : Installed M hf hr hard) (i : HighLevel s), mass s i.1 = m →
      U.assembly.install.interior i.1 (dagger b.b*m) (r s.1^(1/4:ℝ)) (r s.1^(-N)) l
  have hAt : ∀ᶠ m : ℝ in atTop, ∀ s : IdleLaw.Setting,
      0 < m → threshold s ≤ m → m ≤ (21/5:ℝ)*r s.1 → A s m := by
    filter_upwards [hBody K hK 0, eventually_join_budget (N := N) (show 0 ≤ count+3 by positivity)
      (M := 21/5) (by norm_num) l] with m hOne hBudget
    intro s hm ht hM P Cf M hf hr U i hi
    subst m
    let ε := r s.1^(-K)
    have hε : 0 ≤ ε := Real.rpow_nonneg (zero_le_one.trans (dyad_one_le s)) _
    have hBlock (a : P.partnerFrame.Index) : InteriorGraph x (fun j => U.assembly.axis i.1 j a)
        (dagger b.b*mass s i.1) (r s.1^(1/4:ℝ)) ε 0 := by
      let I := U.assembly.inputs i a
      let L := PhysicalLargeBodyProduct.large I hm.le U.assembly.narrow
      have H := hOne P hm ht hM L (U.hard_eq i) I.separation (M.atLevel i)
        (U.level_filling_eq i) (U.stored.withIndex i a)
      simpa only [U.assembly.axis_high i] using H
    have hCost := hBudget s hM _ _ ((M.atLevel i).degree_le (M.mass_ge_one i))
      (stored_card P.partnerFrame P.frame.uniform ht)
    have hA : 1 ≤ (1+(((M.atLevel i).degree+15:ℕ):ℝ))^15 :=
      one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have hLoss : ε ≤ 3*(1+(((M.atLevel i).degree+15:ℕ):ℝ))^15*ε :=
      le_mul_of_one_le_left hε (by linarith only [hA])
    have hRate : (1+(((M.atLevel i).degree+15:ℕ):ℝ))^l *
        ((Fintype.card P.partnerFrame.Index : ℝ)*ε) ≤ r s.1^(-N)/2 := calc
      _ ≤ (1+(((M.atLevel i).degree+15:ℕ):ℝ))^l *
          ((Fintype.card P.partnerFrame.Index : ℝ)*(3*(1+(((M.atLevel i).degree+15:ℕ):ℝ))^15*ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLoss (Nat.cast_nonneg _)) (by positivity)
      _ ≤ _ := hCost
    exact interior_of_blocks (fun j a => U.assembly.axis i.1 j a) (fun a => a.2.2) hε l
      (U.occupied_support i) hBlock hRate
  filter_upwards [eventually_live_mass_levels x (B := B) hAt hσ] with j hj s hs k hk hh hTop P Cf M hf hr U
  simpa only [hs] using hj s hs k hk hh hTop P M hf hr U ⟨k, hh⟩ rfl

end QG.Scalar.Microscopic.PhysicalInstalledParityFilling
