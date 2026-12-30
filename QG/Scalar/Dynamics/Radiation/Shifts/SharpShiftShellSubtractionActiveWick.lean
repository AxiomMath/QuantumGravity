import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionActiveContact
import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenContact
import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenCoherent
import QG.Scalar.Fields.Newton.Profiles.NewtonColourWindows
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourHardSymmetry

/-! The literal upward Wick windows and both signed physical averages
commute with exterior spin events. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Microscopic.BandFockProduct
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open private conversion_spin_energy_commutes from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionHard

private theorem shell_subtraction_window_contact_event
    {c : Constants} {V : Set Space3} (hV : MeasurableSet V)
    {Y : Type} [MeasurableSpace Y] (O : SpinShellObservable Y) (hO : O.ignoresActive V)
    {F₀ : Set Y} (hF₀ : MeasurableSet F₀) {N : ℕ} (C : WickVertexCubeFamily N)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    {I : Finset (WickVertexShellCell N)}
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    (hAnn : {k : Space3 | ‖k‖ ∈ Icc (1 / (24 * s * ℓ)) (6 / s)} ⊆ V)
    (t : WickVertexShellIndex I) (n : Fin 9 → ℕ) (m cap : ℕ) (F : ℕ → ℝ)
    (T : Op completedHilbert)
    (hT : ∀ u v, ⟪u,T v⟫_ℂ = wickVertexCubeTranslatedForm C
      (wickVertexCubeCoefficientLabels (fun j => (t.1 j).val.1)
        (fun j => (t.1 j).val.2) t.2.1 n) completedSectors c.hbar m cap F u v) :
    Commute ((O.spectral completedSectors).P F₀) T := by
  let d (j : Fin 3) := (t.1 j).val.1
  let i (j : Fin 3) := (t.1 j).val.2
  let labels := wickVertexCubeCoefficientLabels d i t.2.1 n
  have hCube (j : Fin 3) :
      wickVertexHalfOpenCube ((2 : ℝ)^(labels j).ring * (1 / (N : ℝ)))
        (labels j).cell.val ⊆ V := by
    obtain ⟨p, hp, hp'⟩ := hI (t.1 j).val (t.1 j).property
    exact (wickVertexPlateauPhysical_enlargedBand C.positive (zero_lt_one.trans_le hℓ)
      hs (d j) (i j) hp hp').trans hAnn
  have hModes (j : Fin 3) : ∀ᵐ p ∂volume, p ∉ V → C.mode (labels j) p = 0 :=
    ae_of_all _ fun p hp => wickVertexCubeMode_zero_off C (labels j) (fun hm => hp (hCube j hm))
  let e := wickVertexCubeModes C labels
  have he (j : Fin (wickVertexCubeDimension labels)) : Amplitude (e j) := C.amplitude _
  have hSupport (j : Fin (wickVertexCubeDimension labels)) : ∀ᵐ p ∂volume, p ∉ V → e j p = 0 := by
    obtain ⟨j, rfl⟩ := wickVertexCubeSlot_surjective labels j
    simpa only [e, wickVertexCubeModes_slot] using hModes j
  obtain ⟨K, hK⟩ := newton_hidden_middle_bandLift c e he (wickVertexCubeModes_pair C labels)
    hV hSupport cap (wickVertexCubeSlot labels 1) F
  have hMiddle :
      relativeEntry_countMiddle (wickVertexCubeColumns C labels completedSectors)
        cap (wickVertexCubeSlot labels 1) F = bandLift c hV K := hK
  apply shell_subtraction_contact_event (c := c) hV O hO hF₀ T
    (fun k l v z => if k = l ∧ l ≤ m then
      wickVertexCubeTranslatedForm C labels completedSectors c.hbar (m-l) cap F v z else 0)
  intro u v w z hu hv hw hz k l hk hl
  rw [hT]
  exact (newton_hidden_contact hV K C labels cap F hMiddle (hModes 0) (hModes 2)
    hu hv hw hz hk hl c.quantum.ne' m).trans (by split_ifs <;> simp)

theorem shell_subtraction_wick_window_event
    {c : Constants} {V : Set Space3} (hV : MeasurableSet V)
    {Y : Type} [MeasurableSpace Y] (O : SpinShellObservable Y) (hO : O.ignoresActive V)
    {F₀ : Set Y} (hF₀ : MeasurableSet F₀) {N : ℕ} (C : WickVertexCubeFamily N)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    (hCover : ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
      ∃! t, t ∈ I ∧ k ∈ t.region)
    (hAnn : {k : Space3 | ‖k‖ ∈ Icc (1 / (24 * s * ℓ)) (6 / s)} ⊆ V)
    (cap : ℕ) (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0)
    (D : ℝ) (U : Op completedHilbert)
    (hU : ∀ u v, ⟪u,U v⟫_ℂ =
      wickVertexDyadic_windowForm C c R ρ s ℓ I completedSectors cap F D u v) :
    Commute ((O.spectral completedSectors).P F₀) U := by
  let A := (O.spectral completedSectors).P F₀
  let Q : Op completedHilbert := (base c).F.energy.P (Iic D)
  have hA : A.adjoint = A := (O.spectral completedSectors).symm F₀ hF₀
  have hQ : Commute A Q := by
    change Commute A ((base c).F.energy.P (Iic D))
    rw [← boundedInd _ measurableSet_Iic]
    exact conversion_spin_energy_commutes O hF₀ (indBB measurableSet_Iic)
  have hb (m : ℕ) : ∃ B : WickVertexShellIndex I → (Fin 9 → ℕ) → Op completedHilbert,
      ∀ t n u v, ⟪u, B t n v⟫_ℂ = wickVertexCubeTranslatedForm C
        (wickVertexCubeCoefficientLabels (fun j => (t.1 j).val.1)
          (fun j => (t.1 j).val.2) t.2.1 n) completedSectors c.hbar m cap F u v := by
    obtain ⟨B, _, _, _, _, _, _, hB, _⟩ :=
      wickVertexPhysicalShell_assembled C c R hρ hρ₀ hρ₁ hs hℓ I hI hCover
        completedSectors m cap F hF hCap 0
        (fun a ha => False.elim ((Nat.cast_nonneg a).not_gt ha))
        (C₁ := 2*c.hbar) (C₂ := 2*c.hbar^2) le_rfl le_rfl
    exact ⟨B, hB⟩
  choose B hB using hb
  have hComm (t : WickVertexShellIndex I) (n : Fin 9 → ℕ) (m : ℕ) :
      Commute A (B m t n) :=
    shell_subtraction_window_contact_event hV O hO hF₀ C hs hℓ hI hAnn t n m cap F
      (B m t n) (hB m t n)
  apply ContinuousLinearMap.ext
  intro v
  change A (U v) = U (A v)
  apply ext_inner_left ℂ
  intro u
  rw [← ContinuousLinearMap.adjoint_inner_left A, hA, hU, hU]
  unfold wickVertexDyadic_windowForm
  refine Finset.sum_congr rfl fun t _ => tsum_congr fun n => tsum_congr fun m => ?_
  let d (j : Fin 3) := (t.1 j).val.1
  let i (j : Fin 3) := (t.1 j).val.2
  let labels := wickVertexCubeCoefficientLabels d i t.2.1 n
  let q := (Real.sqrt s : ℂ) * wickVertexDyadic_shellCoefficient C c R ρ s ℓ t n
  change q * wickVertexCubeTranslatedForm C labels completedSectors c.hbar m cap F (Q (A u)) (Q v) =
    q * wickVertexCubeTranslatedForm C labels completedSectors c.hbar m cap F (Q u) (Q (A v))
  apply congrArg (q * ·)
  have hc (w : completedHilbert.E) : Q (A w) = A (Q w) :=
    DFunLike.congr_fun hQ.symm.eq w
  calc
    _ = ⟪Q (A u), B m t n (Q v)⟫_ℂ := (hB m t n _ _).symm
    _ = ⟪Q u, B m t n (Q (A v))⟫_ℂ := by
      have hMove := ContinuousLinearMap.adjoint_inner_left A (B m t n (Q v)) (Q u)
      rw [hA] at hMove
      rw [hc u, hc v, hMove]
      exact congrArg (fun z => ⟪Q u,z⟫_ℂ) (DFunLike.congr_fun (hComm t n m).eq (Q v))
    _ = _ := hB m t n _ _

theorem shell_subtraction_dated_event
    {c : Constants} {V : Set Space3} (hV : MeasurableSet V)
    {Y : Type} [MeasurableSpace Y] (O : SpinShellObservable Y) (hO : O.ignoresActive V)
    (hOrth : colourOrthogonalSpecies O) {F : Set Y} (hF : MeasurableSet F)
    {N : ℕ} {C : WickVertexCubeFamily N} {R : WickShellRamp} {ρ : ℝ → ℝ}
    {w : SplittingWindows N c} {U : ℝ → ℕ → Op completedHilbert}
    (hU : NewtonColourWindows C R ρ w U)
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (i : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hAnn : {k : Space3 | ‖k‖ ∈ Icc
      (1 / (24 * r (w.d+i) * wickVertexDyadicStageLength (w.J i))) (6 / r (w.d+i))} ⊆ V) :
    Commute ((O.spectral completedSectors).P F) (w.datedShell completedSectors (U D) i) := by
  let P := (O.spectral completedSectors).P F
  let s := r (w.d+i)
  have hs : 0 < s := pow_pos (by norm_num) _
  have hℓ : 1 ≤ wickVertexDyadicStageLength (w.J i) :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage i).1 (w.stage i).2).1
  have hRaw : Commute P (U D i) :=
    shell_subtraction_wick_window_event hV O hO hF C R hρ hρ₀ hρ₁ hs hℓ
      (w.I i) (w.meets i) (w.covers i) hAnn (w.cap i) (w.F i) (w.bounded i) (w.cutoff i)
      D (U D i) (hU D hD i)
  have hAdj : Commute P (U D i).adjoint := by
    have hSelf : star P = P := ((O.spectral completedSectors).symm F hF).star_eq
    have h := congrArg star hRaw.eq
    rw [star_mul, star_mul, hSelf] at h
    exact h.symm
  exact (colour_projectedShell_spin_event completedSectors O hOrth c.hbar (w.C₁/s) (w.C₂/s^2)
    hF (U D i + (U D i).adjoint) (hRaw.add_right hAdj).symm.eq).symm

end QG.Scalar.Dynamics.Radiation
