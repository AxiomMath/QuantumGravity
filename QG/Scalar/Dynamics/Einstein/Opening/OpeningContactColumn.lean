import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadJointGenerator

/-! Joint approximation of the scaled physical opening contact sum. -/

noncomputable section

open Filter
open scoped Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral Radiation
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open private broad_defect_choose from QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadJointDefect

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {c : Constants} {N : ℕ} {L : ℕ → ℝ} {y : ℕ → Amp}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ (movingEnergyCore (completedSectors.fock c.hbar).energy)

/-- The scaled contact is the controlled sandwich minus the scaled defect. -/
private theorem opening_contact_sandwich {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {i : ℕ → ℕ} {M : ℕ → EndJ} {F : ℕ → EndE} {H : ℕ → Op completedHilbert}
    (hL : Tendsto L atTop atTop) (hM : BroadJointCubic C w i L y M)
    (hSandwich : BroadJointSandwich c L y H M F)
    (v : ℕ → CoreJ) (hv : JointColumn Jc L (fun n => (v n).1)) :
    BroadApproxColumn Jc L
      (fun n => (L n : ℂ)⁻¹^2 • (F n (newtonJointToFree completedSectors c (v n))).1) := by
  obtain ⟨B, hB, _, hDefect⟩ := hSandwich 2 le_rfl
  let s (n : ℕ) := (L n : ℂ)⁻¹^2
  let q (n : ℕ) := (L n : ℂ)⁻¹^3
  let a (n : ℕ) := (((B n * M n * B n) (v n)).1 : completedHilbert.E)
  let f (n : ℕ) := ((F n (newtonJointToFree completedSectors c (v n))).1 : completedHilbert.E)
  have hProduct : JointColumn Jc L (fun n => s n • a n) := by
    have h := (hB.mul (hM.controlled.mul hB)) v hv
    simpa only [s, a, Module.End.mul_apply, LinearMap.smul_apply, Submodule.coe_smul_of_tower,
      map_smul] using h
  have hBound : ∀ᶠ n in atTop, ‖q n‖ ≤ 1 := by
    filter_upwards [hL.eventually_ge_atTop (1 : ℝ)] with n hn
    dsimp only [q]
    rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hn)]
    exact pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hn)) (inv_le_one_of_one_le₀ hn)
  have hScaled := (hDefect v hv).smul (q := q) zero_le_one hBound
  intro p _
  refine ⟨_, hProduct.sub hScaled, ?_⟩
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ)] with n hn
  have hLn := zero_lt_one.trans_le hn
  have hScale : q n * (L n : ℂ) = s n := by
    dsimp only [q, s]
    rw [pow_succ, mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hLn.ne'), mul_one]
  change ‖s n • f n - (s n • a n - q n • ((L n : ℂ) • (a n - f n)))‖ ≤ L n^(-p)
  rw [smul_smul, hScale, smul_sub, sub_sub_cancel, sub_self, norm_zero]
  exact Real.rpow_nonneg hLn.le _

private theorem opening_contact_zero {F : ℕ → EndE} (hL : Tendsto L atTop atTop)
    (hF : ∀ᶠ n in atTop, F n = 0) (v : ℕ → CoreJ) :
    BroadApproxColumn Jc L
      (fun n => (L n : ℂ)⁻¹^2 • (F n (newtonJointToFree completedSectors c (v n))).1) := by
  apply broad_approx_of_rapid
  intro p _
  filter_upwards [hF, hL.eventually_ge_atTop (1 : ℝ)] with n hF hLn
  simp only [hF, LinearMap.zero_apply, Submodule.coe_zero, smul_zero, norm_zero]
  exact Real.rpow_nonneg (zero_le_one.trans hLn) _

private theorem opening_contact_single (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {δ a : ℝ} {j i : ℕ → ℕ} (hL : Tendsto L atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (hp : BroadPrices w L y)
    {F : ℕ → EndE} (hF : ∀ᶠ n in atTop, ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
      BroadJointContact C w δ a (j n) (i n) hl hf (F n))
    (v : ℕ → CoreJ) (hv : JointColumn Jc L (fun n => (v n).1)) :
    BroadApproxColumn Jc L
      (fun n => (L n : ℂ)⁻¹^2 • (F n (newtonJointToFree completedSectors c (v n))).1) := by
  let s (n : ℕ) := r (w.d+i n)
  let missed n := s n ≤ L n^(98/100 : ℝ) ∧ F n = 0
  let near n := L n^(98/100 : ℝ) ≤ s n ∧ s n ≤ L n^32 ∧
    ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
      BroadTaylorRow C w (i n) δ a (r (j n)) hl hf (F n)
  let low n := L n^(102/100 : ℝ) ≤ s n ∧ s n ≤ L n^32 ∧
    ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))), BroadLowRow C w (i n) hl hf (F n)
  let high n := L n^32 ≤ s n ∧ F n = 0
  have hFour : ∀ᶠ n in atTop, missed n ∨ near n ∨ low n ∨ high n := by
    filter_upwards [hF] with n hn
    obtain ⟨hl, hf, h⟩ := hn
    rcases h with h | ⟨h₁, h₂, h⟩ | ⟨h₁, h₂, h⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨h₁, h₂, hl, hf, h⟩)
    · exact .inr (.inr (.inl ⟨h₁, h₂, hl, hf, h⟩))
    · exact .inr (.inr (.inr h))
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  apply BroadApproxColumn.cases hJ hL missed near low high hFour
  · intro φ hφ h
    exact opening_contact_zero (hL.comp hφ) (F := F ∘ φ) (.of_forall fun n => (h n).2) (v ∘ φ)
  · intro φ hφ h
    have hScale := hL.comp hφ
    obtain ⟨A, R, B, S, V, Q, hR, hS, hQ⟩ := broad_joint_coefficients C w hScale
      (hy.comp hφ) (j ∘ φ) (i ∘ φ)
    obtain ⟨M, hM, hSandwich⟩ := broad_near_sandwich C w hScale (hp.comp hφ)
      (i := i ∘ φ) (.of_forall fun n => (h n).2.1) hQ (F := F ∘ φ) (d := r ∘ j ∘ φ)
      hδ ha hR hS (.of_forall fun n => (h n).2.2)
    exact opening_contact_sandwich hScale hM hSandwich (v ∘ φ) (broad_joint_select hv hφ)
  · intro φ hφ h
    have hScale := hL.comp hφ
    obtain ⟨_, _, _, _, V, Q, _, _, hQ⟩ := broad_joint_coefficients C w hScale
      (hy.comp hφ) (j ∘ φ) (i ∘ φ)
    obtain ⟨M, hM, hSandwich⟩ := broad_low_sandwich C w hScale (hp.comp hφ)
      (i := i ∘ φ) (.of_forall fun n => (h n).2.1) hQ (F := F ∘ φ)
      (.of_forall fun n => (h n).2.2)
    exact opening_contact_sandwich hScale hM hSandwich (v ∘ φ) (broad_joint_select hv hφ)
  · intro φ hφ h
    exact opening_contact_zero (hL.comp hφ) (F := F ∘ φ) (.of_forall fun n => (h n).2) (v ∘ φ)

/-- The physical contact sum divided by the quadratic scale admits
arbitrary-order approximation by joint columns. -/
theorem opening_contact_column (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {δ a : ℝ} {j : ℕ → ℕ} {b : Bool} (hL : Tendsto L atTop atTop)
    (hδ : 0 < δ) (ha : 0 < a) (hy : BroadLabels c L y) (hp : BroadPrices w L y)
    {P : ℕ → EndE} (hP : ∀ᶠ n in atTop, ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
      BroadContactSum C w δ a (j n) b hl hf (P n))
    (v : ℕ → CoreJ) (hv : JointColumn Jc L (fun n => (v n).1)) :
    BroadApproxColumn Jc L
      (fun n => (L n : ℂ)⁻¹^2 • (P n (newtonJointToFree completedSectors c (v n))).1) := by
  have hRows : ∀ᶠ n in atTop, ∃ R : Finset ℕ × (ℕ → EndE),
      (∀ i ∈ R.1, r (w.d+i) ≤ (L n^1)^32) ∧ P n = (∑ i ∈ R.1, R.2 i) ∧
        ∀ i ∈ R.1, ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
          BroadJointContact C w δ a (j n) i hl hf (R.2 i) := by
    filter_upwards [hP] with n hn
    obtain ⟨hl, hf, hContact⟩ := hn
    have hContactIndices := hContact
    obtain ⟨I, hI, _⟩ := hContactIndices
    have hIndex : ∀ i, i ∈ I ↔ newtonRawKeep w.d b (j n) i ∧ r (w.d+i) ≤ (L n^1)^32 := by
      simpa only [pow_one] using hI
    obtain ⟨F, hSum, hF⟩ := hContact.extend (k := 1) le_rfl hIndex
    exact ⟨(I, F), fun i hi => ((hIndex i).mp hi).2, hSum, fun i hi => ⟨hl, hf, hF i hi⟩⟩
  obtain ⟨rows, hRows⟩ := broad_defect_choose (∅, 0) hRows
  let I n := (rows n).1
  let F n := (rows n).2
  let u (n i : ℕ) : completedHilbert.E :=
    (L n : ℂ)⁻¹^2 • (F n i (newtonJointToFree completedSectors c (v n))).1
  have hCard := broad_precision_card hL w.d (k := 1) le_rfl (I := I)
    (hRows.mono fun _ hn => hn.1)
  have hSum : BroadApproxColumn Jc L (fun n => ∑ i ∈ I n, u n i) := by
    apply BroadApproxColumn.sum (completedSectors.joint_nonnegative c.quantum zero_le_one)
      hL hCard (v := u)
    intro φ hφ i hi
    exact opening_contact_single C w (j := j ∘ φ) (i := i) (hL.comp hφ) hδ ha
      (hy.comp hφ) (hp.comp hφ) (F := fun n => F (φ n) (i n))
      ((hφ.eventually hRows).mono fun n hn => hn.2.2 _ (hi n))
      (v ∘ φ) (broad_joint_select hv hφ)
  apply hSum.congr
  filter_upwards [hRows] with n hn
  rw [hn.2.1]
  simp only [u, I, F, LinearMap.sum_apply, Submodule.coe_sum, Finset.smul_sum]

end QG.Scalar.Dynamics.Einstein
