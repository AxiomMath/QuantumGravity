import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourLocalContact

/-! The zero-spectator contact lives on two adjacent counts and a bounded energy window. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Removal Scattering Fields
open private idealColourContact_cartesian from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourSymbolBlocks
open private cartesianShellContact cartesianShellContact_supported from QG.Scalar.Fields.Returns.Closing.RareReturnMaximalOpeningGraph
open private datedGap_pair_raw_ae datedGap_single_raw_ae datedGap_contact_congr from QG.Scalar.Scattering.DatedPackets.DatedGapSpectator
open private wickVertexCubeKernelWave from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeKernel
open private countNumberSector countNumberSector_adjoint from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert} {c : Constants} {N : ℕ}

private theorem idealColourContact_energy_compression
    (P : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (n : ℕ) {d : ℝ}
    (hd : 2*c.hbar/idealColourCutRadius w n ≤ d) (x y : H.E) :
    let Q := (S.fock c.hbar).energy.P (Iic d)
    idealColourContact P R ρ w S 0 n (Q x) (Q y) = idealColourContact P R ρ w S 0 n x y := by
  intro Q
  let r := idealColourCutRadius w n
  let ℓ := wickVertexDyadicStageLength (w.J n)
  have hr : 0 < r := zero_lt_one.trans_le (idealColourCut_radius_one w n)
  have hℓ : 0 < ℓ := zero_lt_one.trans_le (idealColourCut_stage w n).1
  let u : Sector 2 := fun k => if (freeTotal c.hbar k).1 ≤ d then S.wave 2 x k else 0
  let v : Sector 1 := fun k => if (freeTotal c.hbar k).1 ≤ d then S.wave 1 y k else 0
  have hU : S.wave 2 (Q x) =ᵐ[volume] u :=
    (ShellObservable.charge c.hbar).spectral_event S (Prod.fst ⁻¹' Iic d)
      (measurable_fst measurableSet_Iic) 2 x
  have hV : S.wave 1 (Q y) =ᵐ[volume] v :=
    (ShellObservable.charge c.hbar).spectral_event S (Prod.fst ⁻¹' Iic d)
      (measurable_fst measurableSet_Iic) 1 y
  rw [idealColourContact_cartesian P R ρ hρ₀ hρ₁, idealColourContact_cartesian P R ρ hρ₀ hρ₁]
  apply integral_congr_ae
  filter_upwards [datedGap_pair_raw_ae hU, datedGap_single_raw_ae hV] with p hp hq
  let q := wickVertexContactMomenta p
  change cartesianShellContact c R ρ ℓ r (S.wave 2 (Q x)) (S.wave 1 (Q y)) p =
    cartesianShellContact c R ρ ℓ r (S.wave 2 x) (S.wave 1 y) p
  by_cases hc : relativeEntry_wickShellGapCutoff R ρ c.hbar ℓ 1 (r • q) = 0
  · simp only [cartesianShellContact, show wickVertexContactMomenta p = q from rfl, hc,
      Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]
  have hLeg (j : Fin 3) : ‖wickVertexMomenta q j‖ ≤ r⁻¹ :=
    (cartesianShellContact_supported c R ρ hρ₀ hρ₁ hℓ hr q hc j).2
  have hPair : (freeTotal c.hbar (join (regularPairChart p.2) p.1).1).1 ≤ d := by
    rw [freeTotal_time, Fin.sum_univ_two]
    change c.hbar*‖wickVertexMomenta q 0‖ + c.hbar*‖wickVertexMomenta q 1‖ ≤ d
    calc
      _ ≤ c.hbar*r⁻¹ + c.hbar*r⁻¹ := add_le_add
        (mul_le_mul_of_nonneg_left (hLeg 0) c.quantum.le)
        (mul_le_mul_of_nonneg_left (hLeg 1) c.quantum.le)
      _ = 2*c.hbar/r := by rw [div_eq_mul_inv]; ring
      _ ≤ d := hd
  have hSingle (i : Spins 1) :
      (freeTotal c.hbar (join ((fun _ => p.2.1), i) p.1).1).1 ≤ d := by
    rw [freeTotal_time, Fin.sum_univ_one]
    change c.hbar*‖wickVertexMomenta q 2‖ ≤ d
    calc
      _ ≤ c.hbar*r⁻¹ := mul_le_mul_of_nonneg_left (hLeg 2) c.quantum.le
      _ ≤ 2*c.hbar/r := by rw [div_eq_mul_inv]; nlinarith [mul_nonneg c.quantum.le (inv_nonneg.mpr hr.le)]
      _ ≤ d := hd
  have hPairRaw : raw u (regularPairChart p.2) p.1 = raw (S.wave 2 x) (regularPairChart p.2) p.1 := by
    unfold raw u
    rw [ite_eq_left hPair]
  have hSingleRaw (i : Spins 1) :
      raw v ((fun _ => p.2.1), i) p.1 = raw (S.wave 1 y) ((fun _ => p.2.1), i) p.1 := by
    unfold raw v
    rw [ite_eq_left (hSingle i)]
  simp only [cartesianShellContact, wickVertexCubeKernelWave, hp, hq, hPairRaw, hSingleRaw]

private theorem idealColourContact_count_compression
    (P : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (n a b : ℕ) (x y : H.E) :
    idealColourContact P R ρ w S 0 n (countNumberSector S a x) (countNumberSector S b y) =
      if a = 2 ∧ b = 1 then idealColourContact P R ρ w S 0 n x y else 0 := by
  have hWave (j k : ℕ) (z : H.E) :
      S.wave j (countNumberSector S k z) =ᵐ[volume] if k = j then S.wave j z else 0 := by
    filter_upwards [ShellObservable.number.spectral_event S {(k : ℝ)}
      (measurableSet_singleton _) j z] with q hq
    by_cases h : j = k
    · subst k
      simpa [countNumberSector, ShellObservable.number] using hq
    · have h' : k ≠ j := Ne.symm h
      simpa [countNumberSector, ShellObservable.number, h, h'] using hq
  rcases em (a = 2 ∧ b = 1) with ⟨rfl, rfl⟩ | hab
  · rw [ite_eq_left ⟨rfl, rfl⟩, idealColourContact_cartesian P R ρ hρ₀ hρ₁,
      idealColourContact_cartesian P R ρ hρ₀ hρ₁]
    exact integral_congr_ae (datedGap_contact_congr c R ρ _ _
      (by simpa using hWave 2 2 x) (by simpa using hWave 1 1 y))
  · rw [ite_eq_right hab, idealColourContact_cartesian P R ρ hρ₀ hρ₁]
    apply datedGap_spectator_zero
    by_cases ha : a = 2
    · exact Or.inr (by simpa only [ite_eq_right (fun hb => hab ⟨ha, hb⟩)] using hWave 1 b y)
    · exact Or.inl (by simpa only [ite_eq_right ha] using hWave 2 a x)

private theorem idealColourContact_operator_compressions
    (P : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (n : ℕ) {d : ℝ}
    (hd : 2*c.hbar/idealColourCutRadius w n ≤ d) (B : Op H)
    (hB : ∀ x y : H.E, ⟪x, B y⟫_ℂ = (Real.sqrt (idealColourCutRadius w n) : ℂ) *
      (idealColourContact P R ρ w S 0 n x y + conj (idealColourContact P R ρ w S 0 n y x))) :
    let A := wickVertexDyadic_physicalSymmetry S B
    let Q := (S.fock c.hbar).energy.P (Iic d)
    let P₁ := countNumberSector S 1
    let P₂ := countNumberSector S 2
    Q.comp (A.comp Q) = A ∧ P₂.comp (A.comp P₁) + P₁.comp (A.comp P₂) = A := by
  intro A Q P₁ P₂
  constructor
  · have hQ : Q.comp (B.comp Q) = B := by
      ext y
      apply ext_inner_left ℂ
      intro x
      simp only [ContinuousLinearMap.comp_apply]
      have hAdj : Q.adjoint = Q := (S.fock c.hbar).energy.symm _ measurableSet_Iic
      rw [← ContinuousLinearMap.adjoint_inner_left, hAdj,
        hB, hB, idealColourContact_energy_compression P R ρ hρ₀ hρ₁ w S n hd,
        idealColourContact_energy_compression P R ρ hρ₀ hρ₁ w S n hd]
    have hRadial (k : ℕ) (x y : Shell k) (h : ∀ j, ‖x j‖ = ‖y j‖) :
        (ShellObservable.charge c.hbar).value k x ∈ Prod.fst ⁻¹' Iic d ↔
          (ShellObservable.charge c.hbar).value k y ∈ Prod.fst ⁻¹' Iic d := by
      change (freeTotal c.hbar x).1 ∈ Iic d ↔ (freeTotal c.hbar y).1 ∈ Iic d
      simp only [freeTotal_time, h]
    have hSym := wickVertexDyadic_physicalSymmetry_compression S (ShellObservable.charge c.hbar)
      (ShellObservable.charge c.hbar) (measurable_fst measurableSet_Iic)
      (measurable_fst measurableSet_Iic) hRadial hRadial B
    change Q.comp (A.comp Q) = wickVertexDyadic_physicalSymmetry S (Q.comp (B.comp Q)) at hSym
    exact hSym.trans (congrArg (wickVertexDyadic_physicalSymmetry S) hQ)
  · have hBlocks : P₂.comp (B.comp P₁) + P₁.comp (B.comp P₂) = B := by
      ext y
      apply ext_inner_left ℂ
      intro x
      simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_right]
      rw [← ContinuousLinearMap.adjoint_inner_left, countNumberSector_adjoint,
        ← ContinuousLinearMap.adjoint_inner_left (A := P₁), countNumberSector_adjoint]
      simp only [hB, P₁, P₂, idealColourContact_count_compression P R ρ hρ₀ hρ₁ w S n]
      simp [mul_add]
    have hCount (a b : ℕ) :
        (countNumberSector S a).comp (A.comp (countNumberSector S b)) =
          wickVertexDyadic_physicalSymmetry S ((countNumberSector S a).comp (B.comp (countNumberSector S b))) :=
      wickVertexDyadic_physicalSymmetry_compression S ShellObservable.number ShellObservable.number
        (measurableSet_singleton (a : ℝ)) (measurableSet_singleton (b : ℝ))
        (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) B
    have hZero : wickVertexDyadic_physicalSymmetry S 0 = 0 := by
      simpa only [sub_self] using wickVertexDyadic_physicalSymmetry_sub S B B
    have hAdd (U V : Op H) : wickVertexDyadic_physicalSymmetry S (U+V) =
        wickVertexDyadic_physicalSymmetry S U + wickVertexDyadic_physicalSymmetry S V := by
      have hn : wickVertexDyadic_physicalSymmetry S (-V) = -wickVertexDyadic_physicalSymmetry S V := by
        rw [← zero_sub V, wickVertexDyadic_physicalSymmetry_sub, hZero, zero_sub]
      rw [← sub_neg_eq_add, wickVertexDyadic_physicalSymmetry_sub, hn, sub_neg_eq_add]
    change (countNumberSector S 2).comp (A.comp (countNumberSector S 1)) +
      (countNumberSector S 1).comp (A.comp (countNumberSector S 2)) = A
    rw [hCount 2 1, hCount 1 2, ← hAdd, hBlocks]

end QG.Scalar.Dynamics.Radiation
