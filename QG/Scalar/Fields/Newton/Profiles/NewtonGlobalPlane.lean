import QG.Scalar.Fields.Newton.Profiles.NewtonProfilePlane
import QG.Scalar.Integration.LocalTests.RegisteredVisibleEvent

/-! The radial additive transfer of the actual surviving shell. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Removal Scattering Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Scattering.RadialRegistration (base)
open private wickShellPairChart_preserving wickShellFibreChart_preserving from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellMeasure
open private wickShell_sum_join wickShell_singleChart_preserving from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellPhase
open private wickVertexCubeKernelWave from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeKernel
open private wickVertexDyadic_observable_event_comp from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector
open private project_add_compl from QG.Scalar.Integration.LocalTests.RegisteredVisibleEvent
open private orderedCount_wave_same from QG.Scalar.Scattering.Products.OrderedPower

set_option autoImplicit false

private theorem globalPlane_raw_event {H : Hilbert} (S : Sectors H)
    (B : ShellObservable ℝ) {g : Space3 → ℝ}
    (hB : ∀ n (k : Shell n), B.value n k = ∑ j, g (k j))
    {V : Set ℝ} (hV : MeasurableSet V) (d m : ℕ) (u : H.E) :
    ∀ᵐ p : Modes d × Modes m ∂(dm d).prod (dm m),
      raw (S.wave (d+m) ((B.spectral S).P V u)) p.1 p.2 =
        if (∑ j, g (p.1.1 j)) + (∑ j, g (p.2.1 j)) ∈ V
          then raw (S.wave (d+m) u) p.1 p.2 else 0 := by
  filter_upwards [ae_join (B.spectral_event S V hV (d+m) u)] with p hp
  simp only [hB, wickShell_sum_join] at hp
  unfold Removal.raw
  rw [hp]
  split <;> simp only [Pi.zero_apply, mul_zero]

private theorem globalPlane_framed_zero {N m : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (ℓ s : ℝ) (I : Finset (WickVertexShellCell N))
    (u : Sector (2+m)) (v : Sector (1+m)) (p : RegularWickShellCoordinates m)
    (h : ∀ σ, wickVertexCubeKernelWave u v σ p = 0) :
    wickVertexShellFramedKernel C c R ρ ℓ s I u v p = 0 := by
  unfold wickVertexShellFramedKernel
  split
  · split
    · apply Finset.sum_eq_zero
      intro b _
      apply Finset.sum_eq_zero
      intro a _
      simp [wickVertexShellBlockKernel, wickVertexCubeSymbolKernel, wickVertexCubeKernelWeight,
        wickVertexCubeContactWeight, h]
    · rfl
  · rfl

private theorem globalPlane_contact_zero {N m : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (ℓ s : ℝ) (I : Finset (WickVertexShellCell N))
    {H : Hilbert} (S : Sectors H) (B : ShellObservable ℝ) {g : Space3 → ℝ}
    (hB : ∀ n (k : Shell n), B.value n k = ∑ j, g (k j))
    {V W : Set ℝ} (hV : MeasurableSet V) (hW : MeasurableSet W)
    (hSep : ∀ a b k : Space3, ∀ z : ℝ, a ∈ wickVertexPhysicalShell s ℓ →
      b ∈ wickVertexPhysicalShell s ℓ → k ∈ wickVertexPhysicalShell s ℓ →
      g a + g b + z ∈ V → g k + z ∉ W) (u v : H.E) :
    (∫ p, wickVertexShellFramedKernel C c R ρ ℓ s I
      (S.wave (2+m) ((B.spectral S).P V u)) (S.wave (1+m) ((B.spectral S).P W v)) p
        ∂relativeEntry_wickShellMeasure m) = 0 := by
  have hLeft := (wickShellPairChart_preserving m).quasiMeasurePreserving.ae
    (globalPlane_raw_event S B hB hV 2 m u)
  have hRight := ((Measure.quasiMeasurePreserving_fst (μ := (dm m).prod volume)
      (ν := regularPairFibreMeasure)).comp (wickShellFibreChart_preserving m).quasiMeasurePreserving).ae
    (Measure.ae_ae_of_ae_prod ((wickShell_singleChart_preserving m).quasiMeasurePreserving.ae
      (globalPlane_raw_event S B hB hW 1 m v)))
  rw [← integral_zero (μ := relativeEntry_wickShellMeasure m) (G := ℂ)]
  apply integral_congr_ae
  filter_upwards [hLeft, hRight] with p hL hR
  by_cases hp : ∀ j, wickVertexMomenta (wickVertexContactMomenta p) j ∈ wickVertexPhysicalShell s ℓ
  · apply globalPlane_framed_zero
    intro σ
    have hσ := Measure.ae_count_iff.mp hR σ
    change raw (S.wave (2+m) ((B.spectral S).P V u)) (regularPairChart p.2) p.1 =
      if (∑ j, g ((regularPairChart p.2).1 j)) + (∑ j, g (p.1.1 j)) ∈ V
        then raw (S.wave (2+m) u) (regularPairChart p.2) p.1 else 0 at hL
    change raw (S.wave (1+m) ((B.spectral S).P W v)) ((fun _ => p.2.1), σ) p.1 =
      if (∑ _ : Fin 1, g p.2.1) + (∑ j, g (p.1.1 j)) ∈ W
        then raw (S.wave (1+m) v) ((fun _ => p.2.1), σ) p.1 else 0 at hσ
    simp only [Fin.sum_univ_two] at hL
    simp only [Fin.sum_univ_one] at hσ
    have hSep' := hSep ((regularPairChart p.2).1 0) ((regularPairChart p.2).1 1) p.2.1
      (∑ j, g (p.1.1 j)) (hp 0) (hp 1) (hp 2)
    unfold wickVertexCubeKernelWave
    rw [hL, hσ]
    split
    · rename_i h
      rw [ite_eq_right (hSep' h), mul_zero]
    · rw [map_zero, zero_mul]
  · simp only [wickVertexShellFramedKernel, ite_eq_right hp]

private theorem globalPlane_symmetry_block {N m : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (ℓ : ℝ) {s : ℝ} (hs : 0 < s)
    (I : Finset (WickVertexShellCell N)) {H : Hilbert} (S : Sectors H)
    (B : ShellObservable ℝ) {g : Space3 → ℝ}
    (hB : ∀ n (k : Shell n), B.value n k = ∑ j, g (k j))
    (hRad : ∀ k l, ‖k‖ = ‖l‖ → g k = g l) (hNonneg : ∀ k, 0 ≤ g k)
    {M : ℝ} (hSmall : ∀ k, ‖k‖ ≤ 6/s → g k ≤ M) (t : ℝ)
    (T : Op H)
    (hT : ∀ u v : H.E,
      let K (x y : H.E) := ∫ p, wickVertexShellFramedKernel C c R ρ ℓ s I
        (S.wave (2+m) x) (S.wave (1+m) y) p ∂relativeEntry_wickShellMeasure m
      ⟪u,T v⟫_ℂ = (Real.sqrt s : ℂ) * (K u v + conj (K v u))) :
    (B.spectral S).P (Ioi (t+2*M)) * wickVertexDyadic_physicalSymmetry S T *
      (B.spectral S).P (Iic t) = 0 := by
  let P := (B.spectral S).P (Ioi (t+2*M))
  let Q := (B.spectral S).P (Iic t)
  have hAbs (k : Space3) (hk : k ∈ wickVertexPhysicalShell s ℓ) : g k ≤ M := by
    apply hSmall
    exact hk.2.trans (by rw [div_eq_mul_inv]; linarith [inv_nonneg.mpr hs.le])
  have hM : 0 ≤ M := (hNonneg 0).trans (hSmall 0 (by simpa only [norm_zero] using (by positivity : 0 ≤ 6/s)))
  have hUp (a b k : Space3) (z : ℝ) (ha : a ∈ wickVertexPhysicalShell s ℓ)
      (hb : b ∈ wickVertexPhysicalShell s ℓ) (_ : k ∈ wickVertexPhysicalShell s ℓ) :
      g a + g b + z ∈ Ioi (t+2*M) → g k + z ∉ Iic t := by
    simp only [mem_Ioi, mem_Iic, not_le]
    intro h
    linarith [hAbs a ha, hAbs b hb, hNonneg k]
  have hDown (a b k : Space3) (z : ℝ) (_ : a ∈ wickVertexPhysicalShell s ℓ)
      (_ : b ∈ wickVertexPhysicalShell s ℓ) (hk : k ∈ wickVertexPhysicalShell s ℓ) :
      g a + g b + z ∈ Iic t → g k + z ∉ Ioi (t+2*M) := by
    simp only [mem_Iic, mem_Ioi, not_lt]
    intro h
    linarith [hNonneg a, hNonneg b, hAbs k hk]
  have hZero : P.comp (T.comp Q) = 0 := by
    ext v
    apply ext_inner_left ℂ
    intro u
    change ⟪u,P (T (Q v))⟫_ℂ = ⟪u,(0 : H.E)⟫_ℂ
    have hP : P.adjoint = P := (B.spectral S).symm _ measurableSet_Ioi
    rw [← ContinuousLinearMap.adjoint_inner_left P, hP, hT]
    dsimp only
    rw [globalPlane_contact_zero C c R ρ ℓ s I S B hB measurableSet_Ioi measurableSet_Iic hUp,
      globalPlane_contact_zero C c R ρ ℓ s I S B hB measurableSet_Iic measurableSet_Ioi hDown]
    simp
  have hEvent (E : Set ℝ) (n : ℕ) (k l : Shell n) (h : ∀ j, ‖k j‖ = ‖l j‖) :
      B.value n k ∈ E ↔ B.value n l ∈ E := by
    rw [hB, hB, Finset.sum_congr rfl (fun j _ => hRad _ _ (h j))]
  change P * wickVertexDyadic_physicalSymmetry S T * Q = 0
  rw [mul_assoc]
  exact wickVertexDyadic_physicalSymmetry_radialBlock S B measurableSet_Ioi (hEvent _)
    B measurableSet_Iic (hEvent _) T hZero

variable {N : ℕ} {c : Constants} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {R : WickShellRamp} {ρ : ℝ → ℝ} {U : ℝ → ℕ → Op completedHilbert} {W : Windows} {j₀ : ℕ}

/-- On every surviving dated shell at ceiling `2*d`, a nonnegative radial additive
observable can gain at most twice its bound on a single active momentum.
The stage threshold precedes the observable, thresholds and finite occupation. -/
theorem newton_global_plane (hW : Scheduled W j₀ w) (hU : NewtonColourWindows C R ρ w U)
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {A : ℝ} (hA : 0 < A) :
    ∃ jmin : ℝ, ∀ i, jmin ≤ w.J i →
      ∀ L ≥ (1 : ℝ), ∀ d ∈ Icc (0 : ℝ) (A*L), L*(w.J i)^32 ≤ r (w.d+i) →
      ∀ (B : ShellObservable ℝ) (g : Space3 → ℝ),
        (∀ n (k : Shell n), B.value n k = ∑ j, g (k j)) →
        (∀ k l, ‖k‖ = ‖l‖ → g k = g l) → (∀ k, 0 ≤ g k) →
        ∀ M : ℝ, (∀ k, ‖k‖ ≤ 6 / r (w.d+i) → g k ≤ M) →
        ∀ (t : ℝ) (n : ℕ) (v : completedHilbert.E), finiteCount (base c) n v →
          (B.spectral completedSectors).P (Iic t) v = v →
          let F := w.datedShell completedSectors (U (2*d)) i
          (B.spectral completedSectors).P (Iic (t+2*M)) (F v) = F v := by
  obtain ⟨jmin, hPlane⟩ := newton_profile_plane hW hU hρ hρ₀ hρ₁ hA
  refine ⟨jmin, ?_⟩
  intro i hi L hL d hd hs B g hB hRad hNonneg M hSmall t n v hv hIn F
  let S := completedSectors
  let s := r (w.d+i)
  let ℓ := wickVertexDyadicStageLength (w.J i)
  let Q : Op completedHilbert := (base c).F.energy.P (Iic (2*d))
  let E (a : ℕ) : Op completedHilbert := orderedCount S a
  let P := (B.spectral S).P (Iic t)
  let X := (B.spectral S).P (Ioi (t+2*M))
  have hs₀ : 0 < s := by change 0 < (2 : ℝ) ^ (w.d+i); positivity
  have hN (a : ℕ) : Commute X (E a) :=
    wickVertexDyadic_observable_event_comp S B ShellObservable.number measurableSet_Ioi (measurableSet_singleton _)
  have hN' (a : ℕ) : Commute (E a) P :=
    wickVertexDyadic_observable_event_comp S ShellObservable.number B (measurableSet_singleton _) measurableSet_Iic
  have hQ : Commute X Q :=
    wickVertexDyadic_observable_event_comp S B (ShellObservable.charge c.hbar)
      measurableSet_Ioi (measurable_fst measurableSet_Iic)
  have hQ' : Commute Q P :=
    wickVertexDyadic_observable_event_comp S (ShellObservable.charge c.hbar) B
      (measurable_fst measurableSet_Iic) measurableSet_Iic
  have hBlocks (a b : ℕ) : X * (E a * F * E b) * P = 0 := by
    by_cases hab : ∃ m : ℕ, (a = 2+m ∧ b = 1+m) ∨ (a = 1+m ∧ b = 2+m)
    · obtain ⟨m, hm⟩ := hab
      obtain ⟨T, hT, hBlock⟩ := hPlane i hi L hL d hd hs m
      let V := wickVertexDyadic_physicalSymmetry S T
      have hZero : X * V * P = 0 :=
        globalPlane_symmetry_block (m := m) C c R ρ ℓ hs₀ (w.I i) S B hB hRad hNonneg hSmall t T hT
      have hEq : E a * F * E b = E a * (Q * V * Q) * E b := hBlock a b hm
      rw [hEq]
      calc
        _ = (X * (E a * Q)) * V * ((Q * E b) * P) := by simp only [mul_assoc]
        _ = (E a * Q) * (X * V * P) * (Q * E b) := by
          rw [((hN a).mul_right hQ).eq, (hQ'.mul_left (hN' b)).eq]
          simp only [mul_assoc]
        _ = 0 := by rw [hZero, mul_zero, zero_mul]
    · have hZero : E a * F * E b = 0 := by
        rw [mul_assoc]
        change (E a).comp (F.comp (E b)) = 0
        exact wickVertexDyadic_projectedWindow_nonadjacent C c R ρ s ℓ (w.I i) S
            (w.cap i) (w.F i) (2*d) (w.C₁/s) (w.C₂/s^2) (U (2*d) i)
            (hU (2*d) (mul_nonneg (by norm_num) hd.1) i) hab
      rw [hZero, mul_zero, zero_mul]
  have hLow : v ∈ orderedLow S n := (field_count_iff (x := base c) S rfl).mpr hv
  have hAll (a : ℕ) : E a (X (F v)) = 0 := by
    have hComm : E a (X (F v)) = X (E a (F v)) :=
      DFunLike.congr_fun (hN a).eq.symm (F v)
    rw [hComm]
    have hSum : ∑ b ∈ Finset.range (n+1), E b (P v) = v := by
      rw [show P v = v from hIn]
      exact orderedLow_sum S hLow
    calc
      X (E a (F v)) = X (E a (F (∑ b ∈ Finset.range (n+1), E b (P v)))) := by rw [hSum]
      _ = 0 := by
        simp only [map_sum]
        apply Finset.sum_eq_zero
        intro b _
        exact DFunLike.congr_fun (hBlocks a b) v
  have hOut : X (F v) = 0 := by
    apply S.ext
    intro a
    have hWave := orderedCount_wave_same S a (X (F v))
    rw [show orderedCount S a (X (F v)) = 0 from hAll a] at hWave
    exact hWave.symm
  have hCompl := project_add_compl B (U := Iic (t+2*M)) measurableSet_Iic (F v)
  rw [compl_Iic, show (B.spectral completedSectors).P (Ioi (t+2*M)) (F v) = 0 from hOut, add_zero] at hCompl
  exact hCompl

end QG.Scalar.Fields
