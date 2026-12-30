import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutFloors
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedReference
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedPlane

/-! The uncut reference on the same projected physical shell and energy window. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Scalar.Fields
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {c : Constants} {N : ℕ} {H : Hilbert}

def idealColourCutReferenceCap (w : SplittingWindows N c) (d : ℝ) (n : ℕ) : ℕ :=
  max ⌈d / idealColourCutEdge w n⌉₊ (idealColourCutCount w n)

def idealColourCutReferenceProfile (w : SplittingWindows N c) (d : ℝ) (n a : ℕ) : ℝ :=
  if a ≤ idealColourCutReferenceCap w d n then 1 else 0

theorem idealColourCut_reference_bounded (w : SplittingWindows N c) (d : ℝ) (n a : ℕ) :
    |idealColourCutReferenceProfile w d n a| ≤ 1 := by
  unfold idealColourCutReferenceProfile
  split <;> simp

theorem idealColourCut_reference_cutoff (w : SplittingWindows N c) (d : ℝ) (n a : ℕ)
    (ha : idealColourCutReferenceCap w d n < a) : idealColourCutReferenceProfile w d n a = 0 :=
  ite_eq_right (not_le.mpr ha)

theorem idealColourCut_reference_one (w : SplittingWindows N c) (d : ℝ) (n a : ℕ)
    (ha : (a : ℝ) < (idealColourCutReferenceCap w d n : ℝ)+1) :
    idealColourCutReferenceProfile w d n a = 1 := by
  have h : a < idealColourCutReferenceCap w d n + 1 := by exact_mod_cast ha
  exact ite_eq_left (Nat.lt_succ_iff.mp h)

theorem idealColourCut_reference_floor (w : SplittingWindows N c) (d : ℝ) (n : ℕ) :
    d < idealColourCutEdge w n * ((idealColourCutReferenceCap w d n : ℝ)+2) := by
  have hCeil : d / idealColourCutEdge w n ≤ (idealColourCutReferenceCap w d n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
  rw [mul_comm]
  exact (div_lt_iff₀ (idealColourCut_edge_pos w n)).mp (hCeil.trans_lt (by linarith))

def idealColourCutShell (w : SplittingWindows N c) (S : Sectors H) (n : ℕ) (U : Op H) : Op H :=
  wickVertexDyadic_projectedShell S c.hbar (w.C₁/idealColourCutRadius w n)
    (w.C₂/(idealColourCutRadius w n)^2) (U + U.adjoint)

def IdealColourCutRow (P : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (w : SplittingWindows N c) (S : Sectors H) (d : ℝ) (n cap : ℕ) (F : ℕ → ℝ) (U : Op H) : Prop :=
  ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm P c R ρ (idealColourCutRadius w n)
    (wickVertexDyadicStageLength (w.J n)) (w.I n) S cap F d u v

/-- The auxiliary reference at a larger compression restricts to the
reference at the smaller compression on both sides. -/
theorem idealColourCut_reference_compatibility
    (P : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (w : SplittingWindows N c) (S : Sectors H) (n : ℕ) {d d' : ℝ} (hd : d ≤ d')
    (V V' : Op H)
    (hV : IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
      (idealColourCutReferenceProfile w d n) V)
    (hV' : IdealColourCutRow P R ρ w S d' n (idealColourCutReferenceCap w d' n)
      (idealColourCutReferenceProfile w d' n) V') :
    let Q := (S.fock c.hbar).energy.P (Iic d)
    Q.comp ((idealColourCutShell w S n V').comp Q) = idealColourCutShell w S n V := by
  let k := ⌈d / idealColourCutEdge w n⌉₊
  have hk : k ≤ idealColourCutReferenceCap w d n := le_max_left _ _
  have hMono : idealColourCutReferenceCap w d n ≤ idealColourCutReferenceCap w d' n :=
    max_le_max_right (idealColourCutCount w n)
      (Nat.ceil_mono (div_le_div_of_nonneg_right hd (idealColourCut_edge_pos w n).le))
  have hAgree (a : ℕ) (ha : (a : ℝ) < (k : ℝ)+1) :
      idealColourCutReferenceProfile w d n a = idealColourCutReferenceProfile w d' n a := by
    have ha' : a < k+1 := by exact_mod_cast ha
    have hSmall := (Nat.lt_succ_iff.mp ha').trans hk
    simp only [idealColourCutReferenceProfile, ite_eq_left hSmall, ite_eq_left (hSmall.trans hMono)]
  have hFloor : d < idealColourCutEdge w n * ((k : ℝ)+1+1) := by
    rw [mul_comm]
    exact (div_lt_iff₀ (idealColourCut_edge_pos w n)).mp
      ((Nat.le_ceil (d / idealColourCutEdge w n)).trans_lt (by linarith))
  exact wickVertexDyadic_projectedReferenceCompatibility P c R ρ
    (zero_lt_one.trans_le (idealColourCut_radius_one w n)) (idealColourCut_stage w n).1
    (w.I n) (w.meets n) S _ _ _ _
    (idealColourCut_reference_bounded w d n) (idealColourCut_reference_cutoff w d n)
    (idealColourCut_reference_bounded w d' n) (idealColourCut_reference_cutoff w d' n)
    hAgree _ _ hd hFloor V V' hV hV'

/-- Both projections kill the actual count-cut defect shellwise at the
original cutoff threshold, with the same cells and the actual finite cap. -/
theorem idealColourCut_shell_floors (P : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (w : SplittingWindows N c) (S : Sectors H)
    (hOne : ∀ n a : ℕ, (a : ℝ) < idealColourCutCount w n → w.F n a = 1)
    (d : ℝ) (n : ℕ) (U V : Op H)
    (hU : IdealColourCutRow P R ρ w S d n (w.cap n) (w.F n) U)
    (hV : IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
      (idealColourCutReferenceProfile w d n) V) :
    let Δ := idealColourCutShell w S n U - idealColourCutShell w S n V
    Δ.comp ((S.fock c.hbar).energy.P (Iio (idealColourCutEdge w n * ((idealColourCutCount w n : ℝ)+1)))) = 0 ∧
    Δ.comp (((relativeEntry_countSquareEnergy c.hbar).spectral S).P
      (Iio ((idealColourCutEdge w n)^2 * ((idealColourCutCount w n : ℝ)+1)))) = 0 := by
  have hEqual (a : ℕ) (ha : (a : ℝ) < idealColourCutCount w n) :
      w.F n a = idealColourCutReferenceProfile w d n a := by
    have ha' : a ≤ idealColourCutCount w n := Nat.cast_le.mp ha.le
    have hRef : a ≤ idealColourCutReferenceCap w d n := ha'.trans (le_max_right _ _)
    rw [hOne n a ha, idealColourCutReferenceProfile, ite_eq_left hRef]
  obtain ⟨_, _, hE, hSq⟩ := wickVertexDyadic_projectedWindowDefect P c R ρ
    (zero_lt_one.trans_le (idealColourCut_radius_one w n)) (idealColourCut_stage w n).1
    (w.I n) (w.meets n) S (w.cap n) (idealColourCutReferenceCap w d n) (w.F n)
    (idealColourCutReferenceProfile w d n) (w.bounded n) (idealColourCut_reference_bounded w d n)
    (w.cutoff n) (idealColourCut_reference_cutoff w d n) hEqual d
    (w.C₁/idealColourCutRadius w n) (w.C₂/(idealColourCutRadius w n)^2) U V hU hV
  exact ⟨hE, hSq⟩

/-- Exact uncut adjacent-sector contact for the auxiliary plateau covering
the entire energy compression of the original projected shell. -/
theorem idealColourCut_reference_plane (P : WickVertexCubeFamily N) (R : WickShellRamp)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (d : ℝ) (n m : ℕ) (V : Op H)
    (hV : IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
      (idealColourCutReferenceProfile w d n) V) :
    let Q := (S.fock c.hbar).energy.P (Iic d)
    ∃ L : Op H,
      (∀ u v : H.E,
        let K (x y : H.E) := ∫ p, wickVertexShellFramedKernel P c R ρ (wickVertexDyadicStageLength (w.J n))
          (idealColourCutRadius w n) (w.I n) (S.wave (2+m) x) (S.wave (1+m) y) p ∂relativeEntry_wickShellMeasure m
        ⟪u, L v⟫_ℂ = (Real.sqrt (idealColourCutRadius w n) : ℂ) * (K u v + conj (K v u))) ∧
      ∀ (a b : ℕ), (a = 2+m ∧ b = 1+m) ∨ (a = 1+m ∧ b = 2+m) →
        (countNumberSector S a).comp ((idealColourCutShell w S n V).comp (countNumberSector S b)) =
          (countNumberSector S a).comp
            ((Q.comp ((wickVertexDyadic_physicalSymmetry S L).comp Q)).comp (countNumberSector S b)) := by
  have hFloor := idealColourCut_reference_floor w d n
  rw [show (2 : ℝ) = 1+1 by norm_num, ← add_assoc] at hFloor
  exact wickVertexDyadic_projectedReferencePlane P c R hρ hρ₀ hρ₁
    (zero_lt_one.trans_le (idealColourCut_radius_one w n)) (idealColourCut_stage w n).1
    (w.I n) (w.meets n) (w.covers n) S m (idealColourCutReferenceCap w d n)
    (idealColourCutReferenceProfile w d n) (idealColourCut_reference_bounded w d n)
    (idealColourCut_reference_cutoff w d n) _ (idealColourCut_reference_one w d n)
    w.energy w.square d hFloor V hV

/-- The installed compressed shell and its reference agree on the joint
low-energy and low-square-energy input, uniformly in the window width. -/
theorem idealColourCut_shell_agrees (P : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (w : SplittingWindows N c) (S : Sectors H)
    (hOne : ∀ n a : ℕ, (a : ℝ) < idealColourCutCount w n → w.F n a = 1) :
    ∀ᶠ L : ℝ in atTop, ∀ (d : ℝ) (n : ℕ) (U V : Op H),
      IdealColourCutRow P R ρ w S d n (w.cap n) (w.F n) U →
      IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
        (idealColourCutReferenceProfile w d n) V →
      ∀ v : H.E, (S.fock c.hbar).energy.P (Iic (L^(1/1000 : ℝ))) v = v →
      ((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Iio (L^(-1/8 : ℝ))) v = v →
      idealColourCutShell w S n U v = idealColourCutShell w S n V v := by
  filter_upwards [idealColourCut_floors_eventually w] with L hFloor d n U V hU hV v hE hSq
  let Δ := idealColourCutShell w S n U - idealColourCutShell w S n V
  obtain ⟨hZE, hZSq⟩ := idealColourCut_shell_floors P R ρ w S hOne d n U V hU hV
  have hZero : Δ v = 0 := by
    rcases hFloor n with h | h
    · have hz := wickVertexDyadic_zero_energy_window (S.fock c.hbar).energy Δ h hZE
      have hEval := congrArg (fun D : Op H => D v) hz
      change Δ ((S.fock c.hbar).energy.P (Iic (L^(1/1000 : ℝ))) v) = 0 at hEval
      rwa [hE] at hEval
    · let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral S
      let Q := Sq.P (Iio (L^(-1/8 : ℝ)))
      let J := Sq.P (Iio ((idealColourCutEdge w n)^2 * ((idealColourCutCount w n : ℝ)+1)))
      have hQ : J.comp Q = Q := by
        change J * Q = Q
        rw [← Sq.inter _ _ measurableSet_Iio measurableSet_Iio,
          inter_eq_right.mpr (Iio_subset_Iio h.le)]
      have hz : Δ.comp Q = 0 := by
        rw [← hQ, ← ContinuousLinearMap.comp_assoc, hZSq, ContinuousLinearMap.zero_comp]
      have hEval := congrArg (fun D : Op H => D v) hz
      change Δ (Q v) = 0 at hEval
      rwa [hSq] at hEval
  exact sub_eq_zero.mp hZero

end QG.Scalar.Dynamics.Radiation
