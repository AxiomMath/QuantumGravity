import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedDefect
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicFiniteWindow
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedWindow
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowPrice
import QG.Scalar.Scattering.Products.PoleRotation
import QG.Scalar.Scattering.RadialRegistration

/-! Count truncation and the input energy floor for the physical projected shell. -/

noncomputable section

open Set MeasureTheory
open scoped Classical ContDiff InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Scattering Fields
open Scattering.RadialRegistration (base)
open private countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

set_option autoImplicit false

/-- Restrict the profile to the finite input count without changing the
projected shell on that input subspace. -/
theorem tiny_shell_truncate {c : Constants} {N : ℕ}
    (C : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (n : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (U : Op completedHilbert) (m : ℕ) :
    let r := (2 : ℝ)^(w.d+n)
    let ℓ := wickVertexDyadicStageLength (w.J n)
    let M (V : Op completedHilbert) :=
      wickVertexDyadic_projectedShell completedSectors c.hbar (w.C₁/r) (w.C₂/r^2) (V + V.adjoint)
    let Form (a : ℕ) (F : ℕ → ℝ) (V : Op completedHilbert) := ∀ u v,
      ⟪u, V v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ r ℓ (w.I n) completedSectors a F D u v
    Form (w.cap n) (w.F n) U →
    ∃ (F : ℕ → ℝ) (V : Op completedHilbert), (∀ a, |F a| ≤ 1) ∧ Form m F V ∧
      ∀ v : completedHilbert.E, finiteCount (base c) m v → M U v = M V v := by
  intro r ℓ M Form hU
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hr₀ := zero_lt_one.trans_le hr
  have hℓ : 1 ≤ ℓ := (wickVertexDyadic_stagePrice hr (w.stage n).1 (w.stage n).2).1
  let G (a : ℕ) := if a ≤ m then w.F n a else 0
  have hG (a : ℕ) : |G a| ≤ 1 := by
    by_cases ha : a ≤ m
    · simpa only [G, ite_eq_left ha] using w.bounded n a
    · simp [G, ha]
  have hRef (a : ℕ) (ha : m < a) : G a = 0 := by
    simp [G, ha.not_ge]
  have hEqual (a : ℕ) (ha : (a : ℝ) < (m : ℝ)) : w.F n a = G a := by
    have ha' : a < m := Nat.cast_lt.mp ha
    simp [G, ha'.le]
  obtain ⟨_, _, hWindow⟩ := wickVertexDyadic_projectedWindowOperator C c R hρ hρ₀ hρ₁
  obtain ⟨V, _, hV, _⟩ := hWindow hr₀ hℓ (w.I n) (w.meets n) (w.covers n)
    completedSectors hD m G hG hRef (div_le_div_of_nonneg_right w.energy hr₀.le)
    (div_le_div_of_nonneg_right w.square (sq_nonneg r))
  refine ⟨G, V, hG, hV, ?_⟩
  intro v hv
  let ann := {k : Space3 | ‖k‖ ∈ Icc (1 / (24*r*ℓ)) (6/r)}
  have hAnn : MeasurableSet ann := measurableSet_Icc.preimage continuous_norm.measurable
  let A := relativeEntry_countBandNumber ann hAnn
  let P := (A.spectral completedSectors).P (Iio ((m : ℝ)+1))
  have hFix : P v = v := by
    apply completedSectors.ext
    intro p
    have hEvent := A.spectral_event completedSectors (Iio ((m : ℝ)+1)) measurableSet_Iio p v
    by_cases hp : p ≤ m
    · filter_upwards [hEvent] with k hk
      have hCount : A.value p k ≤ (p : ℝ) := by
        simp only [A, relativeEntry_countBandNumber]
        calc
          _ ≤ ∑ _ : Fin p, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split <;> norm_num
          _ = _ := by simp
      have hMem : A.value p k ∈ Iio ((m : ℝ)+1) :=
        (hCount.trans (Nat.cast_le.mpr hp)).trans_lt (lt_add_one _)
      exact hk.trans (ite_eq_left hMem)
    · have hZero := (finiteCount_iff (x := base c) m v).mp hv p (lt_of_not_ge hp)
      change completedSectors.wave p v =ᵐ[volume] 0 at hZero
      filter_upwards [hEvent, hZero] with k hk hz
      change completedSectors.wave p v k = (0 : Spins p → ℂ) at hz
      rw [hk, hz, ite_self]
  have hComp : (M U - M V).comp P = 0 :=
    (wickVertexDyadic_projectedWindowDefect C c R ρ hr₀ hℓ (w.I n) (w.meets n)
      completedSectors (w.cap n) m (w.F n) G (w.bounded n) hG (w.cutoff n) hRef
      hEqual D (w.C₁/r) (w.C₂/r^2) U V hU hV).1
  have h := DFunLike.congr_fun hComp v
  change (M U - M V) (P v) = 0 at h
  rw [hFix] at h
  exact sub_eq_zero.mp h

/-- The projected shell annihilates every vector with free energy
bounded strictly below the first active-annulus energy. -/
theorem tiny_shell_floor {c : Constants} {N : ℕ}
    (C : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (w : SplittingWindows N c) (n : ℕ) (D : ℝ) (U : Op completedHilbert) :
    let r := (2 : ℝ)^(w.d+n)
    let ℓ := wickVertexDyadicStageLength (w.J n)
    let M (V : Op completedHilbert) :=
      wickVertexDyadic_projectedShell completedSectors c.hbar (w.C₁/r) (w.C₂/r^2) (V + V.adjoint)
    let Form (a : ℕ) (F : ℕ → ℝ) (V : Op completedHilbert) := ∀ u v,
      ⟪u, V v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ r ℓ (w.I n) completedSectors a F D u v
    Form (w.cap n) (w.F n) U →
      ∀ {B : ℝ} {v : completedHilbert.E}, boundedEnergy (base c) B v →
        B < c.hbar/(24*r*ℓ) → M U v = 0 := by
  intro r ℓ M Form hU B v hv hB
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hℓ : 1 ≤ ℓ := (wickVertexDyadic_stagePrice hr (w.stage n).1 (w.stage n).2).1
  have hZero : Form 0 (fun _ => 0) 0 := by
    intro u z
    simp [wickVertexDyadic_windowForm, wickVertexDyadic_shellContact, wickVertexCubeTranslatedForm,
      relativeEntry_countMiddle, countMiddleTranslate]
  have hProjZero : wickVertexDyadic_projectedShell completedSectors c.hbar (w.C₁/r) (w.C₂/r^2) 0 = 0 := by
    simpa only [sub_self] using wickVertexDyadic_projectedShell_sub completedSectors c.hbar
      (w.C₁/r) (w.C₂/r^2) U U
  have hMZero : M 0 = 0 := by simp only [M, map_zero, add_zero, hProjZero]
  let E := (completedSectors.fock c.hbar).energy
  have hComp : (M U - M 0).comp (E.P (Iio (c.hbar/(24*r*ℓ)))) = 0 := by
    obtain ⟨_, _, hFloor, _⟩ := wickVertexDyadic_projectedWindowDefect C c R ρ
      (zero_lt_one.trans_le hr) hℓ (w.I n) (w.meets n) completedSectors
      (w.cap n) 0 (w.F n) (fun _ => 0) (w.bounded n) (fun _ => by norm_num) (w.cutoff n)
      (fun _ _ => rfl) (threshold := 0) (fun a ha => ((Nat.cast_nonneg (α := ℝ) a).not_gt ha).elim)
      D (w.C₁/r) (w.C₂/r^2) U 0 hU hZero
    change (M U - M 0).comp (E.P (Iio (c.hbar/(24*r*ℓ)*(0+1)))) = 0 at hFloor
    simpa only [zero_add, mul_one] using hFloor
  rw [hMZero, sub_zero] at hComp
  have hCut := wickVertexDyadic_zero_energy_window E (M U) hB hComp
  change E.P (Iic B) v = v at hv
  have h := DFunLike.congr_fun hCut v
  change M U (E.P (Iic B) v) = 0 at h
  rwa [hv] at h

end QG.Scalar.Dynamics.Einstein
