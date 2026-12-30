import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellConversion
import QG.Scalar.Dynamics.Einstein.MarkedWords.ClippedCaps
import QG.Scalar.Dynamics.Einstein.MarkedWords.ConversionExclusion
import QG.Scalar.Integration.LocalTests.RegisteredVisibleSum

/-! Clipped square cap transfer across the installed conversion. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical.BodyPlacement
open QG.Scalar.Scattering (fock_energy_bounded_wave boundedEnergy_iff)
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredConversionGate QG.Scalar.Integration.RegisteredConversionRow
open QG.Scalar.Integration.RegisteredConversionWindow QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Integration.RegisteredSpeciesBlocks QG.Scalar.Integration.RegisteredSpeciesCompression

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private row_zero_of_rightGate from QG.Scalar.Integration.Splitting.RegisteredConversionRow
open private shell_conversion_window_dyad
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellConversion
open private project_union from QG.Scalar.Integration.LocalTests.RegisteredVisibleSum

private theorem conversion_fixed_of_gate_exclusion
    {c : Constants} {D : PairDyads} {s : Schedule} {stage : ℕ → ℕ}
    {a : ℝ} {ha : 0 < a} {L : ℕ → Op completedHilbert} {B : ℝ} {first : ℕ}
    {V : Unitary completedHilbert completedHilbert}
    (h : Installed D c s stage ha L B first V) (hB : 0 < B)
    {test : ∀ n, Shell n → Prop}
    (hExclude : ∀ {n : ℕ} (k : Shell n), test n k →
      ∀ j, r j / 4 ≤ Body.energy c k → Body.energy c k ≤ 4 * r j →
      ∀ price, ¬ eligible c (r j) price k)
    (v : completedHilbert.E) (hv : Supported (base c) v (fun n k _ => test n k)) :
    V v = v ∧ V.symm v = v := by
  have hProject {A : Set ℝ} (hA : MeasurableSet A)
      {u : completedHilbert.E} (hu : Supported (base c) u (fun n k _ => test n k)) :
      Supported (base c) ((base c).F.energy.P A u) (fun n k _ => test n k) := by
    intro n
    filter_upwards [hu n, energy_wave (base c) hA n u] with k hk hw σ hσ
    apply hk σ
    intro hz
    apply hσ
    rw [hw]
    split
    · exact hz
    · rfl
  have hRow (j : ℕ) (Lj Kj : Op completedHilbert) {u : completedHilbert.E}
      (hu : Supported (base c) u (fun n k _ => test n k)) :
      row c s stage j Lj Kj u = 0 := by
    let price := (stage j : ℝ)^(-(3/4) : ℝ)
    have hZero {g : ℝ → ℂ} (hg : IsBoundedBorel g)
        (hWindow : ∀ e, g (c.mass * e) ≠ 0 → r j / 4 ≤ e ∧ e ≤ 4 * r j) :
        gate c (r j) price ((base c).F.energy.bounded g u) = 0 := by
      apply completedSectors.ext
      intro n
      filter_upwards [gate_wave c (r j) price n ((base c).F.energy.bounded g u),
        fock_energy_bounded_wave (base c).F hg n u, hu n, wave_zero completedSectors n]
        with k hGate hgk hk hzero
      rw [hGate, hzero]
      split
      · rename_i hEligible
        refine hgk.trans ?_
        funext σ
        change g (freeTotal c.hbar k).1 • (base c).F.wave n u k σ = 0
        rw [shell_impulse_physical_energy]
        by_cases hσ : (base c).F.wave n u k σ = 0
        · rw [hσ, smul_zero]
        by_cases hh : g (c.mass * Body.energy c k) = 0
        · rw [hh, zero_smul]
        obtain ⟨hLo, hHi⟩ := hWindow _ hh
        exact (hExclude k (hk σ hσ) j hLo hHi _ hEligible).elim
      · rfl
    apply row_zero_of_rightGate
    · exact hZero (wide_borel c j) (fun e he => shell_conversion_window_dyad c s j e (Or.inl he))
    · exact hZero (bbMul (narrow_borel c s j) (narrow_borel c s j))
        (fun e he => shell_conversion_window_dyad c s j e
          (Or.inr (fun h' => he (by rw [h', zero_mul]))))
  obtain ⟨G,U,W,hU,rfl,hGraph,hOff,hOn⟩ := h
  have hCompress {A : Set ℝ} (hA : MeasurableSet A) (last' : ℕ)
      (u : completedHilbert.E) (hu : Supported (base c) u (fun n k _ => test n k)) :
      compression D c s stage ha L A first last' u = 0 := by
    rw [compression_apply, Finset.sum_eq_zero, map_zero]
    exact fun j _ => hRow j _ _ (hProject hA hu)
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  refine outerDyadic_fixed_of_bounded hB (Kslab D c s stage ha L B first)
    (Kfull D c s stage ha L B first) (Kdiag D c s stage ha L B first)
    hU (-1/c.hbar) hGraph hOff hOn v ?_ ?_ ?_
  · exact fun j => hCompress (hI j) _ _ (hProject (hI j) hv)
  · exact fun j => hCompress (hJ j) _ _ (hProject (hJ j) hv)
  · intro j
    have hPart i := hCompress ((hJ j).inter (hI i)) (last c B first j) _ (hProject (hJ j) hv)
    exact (add_apply ..).trans ((congrArg₂ (· + ·) (hPart j) (hPart (j+1))).trans (zero_add _))

/-- Under the shell exclusion, the large clipped-square projection of each
bounded converted column is fixed by both signs. Its inner product with the
input vanishes, so the conversion preserves the original cap. -/
theorem conversion_square_fixed
    {c : Constants} {D : PairDyads} {s : Schedule} {stage : ℕ → ℕ}
    {a : ℝ} {ha : 0 < a} {L : ℕ → Op completedHilbert} {B : ℝ} {first : ℕ}
    {V : Unitary completedHilbert completedHilbert}
    (h : Installed D c s stage ha L B first V) (hB : 0 < B)
    (hBands : OuterBands c B 3 V) {K : ℝ} (hK : 1 ≤ K) :
    ∀ᶠ d : ℝ in atTop, ∀ v : completedHilbert.E,
      ShiftCap c (K * d) v → SquareCap c (K * d^(17/20 : ℝ)) v →
      SquareCap c (K * d^(17/20 : ℝ)) (V v) ∧
        SquareCap c (K * d^(17/20 : ℝ)) (V.symm v) := by
  have hK₀ := zero_lt_one.trans_le hK
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    conversion_square_exclusion c (mul_pos (by norm_num : 0 < (3 : ℝ)) hK₀)]
    with d hd hExclude
  intro v hv hSquare
  let A := K * d^(17/20 : ℝ)
  let S := clippedSquareSpectrum completedSectors c.hbar
  let P := S.P (Ioi A)
  have hLarge : d^(17/20 : ℝ) ≤ A :=
    le_mul_of_one_le_left (Real.rpow_nonneg hd.le _) hK
  have hFix (u : completedHilbert.E) (hu : ShiftCap c (3 * (K * d)) u) :
      V (P u) = P u ∧ V.symm (P u) = P u := by
    refine conversion_fixed_of_gate_exclusion h hB
      (test := fun n k => (freeTotal c.hbar k).1 ≤ (3 * K) * d ∧
        d^(17/20 : ℝ) < (clippedSquare c.hbar).value n k)
      (fun k hk => hExclude k hk.1 hk.2) _ ?_
    have hEnergy := (boundedEnergy_iff (x := base c) (3 * (K * d)) u).mp hu
    intro n
    filter_upwards [hEnergy n, (clippedSquare c.hbar).spectral_event completedSectors
      (Ioi A) measurableSet_Ioi n u] with k hCap hRead σ hσ
    change completedSectors.wave n (P u) k σ ≠ 0 at hσ
    change completedSectors.wave n (P u) k =
      (if (clippedSquare c.hbar).value n k ∈ Ioi A then completedSectors.wave n u k else 0) at hRead
    rw [hRead] at hσ
    have hAbove : A < (clippedSquare c.hbar).value n k := by
      by_contra! hBelow
      have hOutside : (clippedSquare c.hbar).value n k ∉ Ioi A := not_lt_of_ge hBelow
      exact hσ (by rw [ite_eq_right hOutside]; rfl)
    have hEnergyCap : (freeTotal c.hbar k).1 ≤ 3 * (K * d) := by
      by_contra! hOver
      have hZero := hCap hOver
      change completedSectors.wave n u k = 0 at hZero
      exact hσ (by rw [hZero, ite_self]; rfl)
    exact ⟨by rw [mul_assoc]; exact hEnergyCap, hLarge.trans_lt hAbove⟩
  have hSplit (u : completedHilbert.E) : u = S.P (Iic A) u + P u := by
    have hApart : Disjoint (Iic A) (Ioi A) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge (mem_Iic.mp h₁)) (mem_Ioi.mp h₂)
    have hSum := project_union S measurableSet_Iic measurableSet_Ioi hApart u
    rwa [Iic_union_Ioi, S.unit, one_apply_eq_self] at hSum
  have hPv : P v = 0 := by
    have h := hSplit v
    change S.P (Iic A) v = v at hSquare
    rw [hSquare] at h
    exact add_left_cancel (h.symm.trans (add_zero v).symm)
  have hAdj : P.adjoint = P := (S.symm _ measurableSet_Ioi).adjoint_eq
  have hId (u : completedHilbert.E) : P (P u) = P u := by
    have h := S.inter (Ioi A) (Ioi A) measurableSet_Ioi measurableSet_Ioi
    rw [inter_self] at h
    exact DFunLike.congr_fun h.symm u
  have hNoBad (U : Unitary completedHilbert completedHilbert)
      (hFixed : U.symm (P (U v)) = P (U v)) : SquareCap c A (U v) := by
    let w := P (U v)
    have hInner : ⟪w, w⟫_ℂ = 0 := by
      calc
        ⟪w, w⟫_ℂ = ⟪w, U v⟫_ℂ := by
          change ⟪w, P (U v)⟫_ℂ = ⟪w, U v⟫_ℂ
          rw [← P.adjoint_inner_left, hAdj, show P w = w from hId (U v)]
        _ = ⟪w, v⟫_ℂ := by
          rw [← U.symm.inner_map_map w (U v), U.symm_apply_apply, show U.symm w = w from hFixed]
        _ = 0 := by
          change ⟪P (U v), v⟫_ℂ = 0
          rw [← P.adjoint_inner_right, hAdj, hPv, inner_zero_right]
    have hw : P (U v) = 0 := inner_self_eq_zero.mp hInner
    have h := hSplit (U v)
    rw [hw, add_zero] at h
    exact h.symm
  have hOut := hBands.transfer (K * d) (mul_pos hK₀ hd) v hv
  exact ⟨hNoBad V (hFix (V v) hOut.1).2,
    hNoBad V.symm (by simpa only [LinearIsometryEquiv.symm_symm] using (hFix (V.symm v) hOut.2).1)⟩

end QG.Scalar.Dynamics.Radiation
