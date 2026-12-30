import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFieldBridge

/-! Measurable hard-energy and centre-momentum cuts before Fock attachment. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base
open scoped Classical ENNReal

namespace QG.Scalar.Binding.OccupiedBaseCut

open MovingCellCoefficients (State raw_admissible ofAdmissible ofAdmissible_raw)
open MovingFieldGenerators (Base Ordered product)

set_option maxHeartbeats 1800000

private def cutRaw {a : Cell} {c : Constants} {first N : ℕ}
    (Z : Set Base) (v : State a c first N) (n : ℕ) (i : Internal) (z : Base) :
    Sector n :=
  if z ∈ Z then MovingCellCoefficients.raw v n i z else 0

private theorem cutRaw_joint {a : Cell} {c : Constants} {first N : ℕ} {Z : Set Base}
    (hZ : MeasurableSet Z) (v : State a c first N) (n : ℕ) (i : Internal) (σ : Spins n) :
    MemLp (fun w : Base × Shell n => cutRaw Z v n i w.1 w.2 σ) 2 volume := by
  have hm : MeasurableSet (Prod.fst ⁻¹' Z : Set (Base × Shell n)) := measurable_fst hZ
  have h := ((raw_admissible v).2.2.1 n i σ).indicator hm.nullMeasurableSet
  convert h using 1
  funext w
  by_cases hw : w.1 ∈ Z <;> simp [cutRaw, hw]

private theorem cutRaw_admissible {a : Cell} {c : Constants} {first N : ℕ} {Z : Set Base}
    (hZ : MeasurableSet Z) (v : State a c first N) :
    Admissible a c first N (cutRaw Z v) := by
  have hv := raw_admissible v
  refine ⟨?_, ?_, cutRaw_joint hZ v, ?_⟩
  · intro n i hi
    funext z
    simp [cutRaw, hv.1 n i hi]
  · intro n i
    filter_upwards [hv.2.1 n i] with z hz
    by_cases hzZ : z ∈ Z
    · simpa only [cutRaw, ite_eq_left hzZ] using hz
    · simp only [cutRaw, ite_eq_right hzZ]
      exact ⟨⟨fun _ => MemLp.zero, fun _ => ae_of_all _ fun _ _ => rfl,
        ae_of_all _ fun k _ j => QG.Boson.screen_zero (k j)⟩,
        ae_of_all _ fun _ _ => rfl⟩
  · refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ hv.2.2.2
    intro q
    refine integral_mono_ae
      (integrable_finsetSum Finset.univ fun σ _ =>
        (cutRaw_joint hZ v q.1 q.2 σ).integrable_norm_pow (by decide))
      (integrable_finsetSum Finset.univ fun σ _ =>
        (hv.2.2.1 q.1 q.2 σ).integrable_norm_pow (by decide)) ?_
    filter_upwards with w
    by_cases hw : w.1 ∈ Z
    · simp only [cutRaw, ite_eq_left hw, le_refl]
    · simp only [cutRaw, ite_eq_right hw, Pi.zero_apply, norm_zero,
        zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Keep the moving-cell state on the measurable hard-energy and centre-momentum event. -/
def input {a : Cell} {c : Constants} {first N : ℕ} {Z : Set Base}
    (hZ : MeasurableSet Z) (v : State a c first N) : State a c first N :=
  ofAdmissible (cutRaw_admissible hZ v)

theorem input_raw {a : Cell} {c : Constants} {first N : ℕ} {Z : Set Base}
    (hZ : MeasurableSet Z) (v : State a c first N) (n : ℕ) (i : Internal) (σ : Spins n) :
    (fun w : Base × Shell n => MovingCellCoefficients.raw (input hZ v) n i w.1 w.2 σ) =ᵐ[volume]
      fun w => if w.1 ∈ Z then MovingCellCoefficients.raw v n i w.1 w.2 σ else 0 := by
  refine (ofAdmissible_raw (cutRaw_admissible hZ v) n i σ).trans (ae_of_all _ fun w => ?_)
  by_cases hw : w.1 ∈ Z <;> simp only [cutRaw, hw, ite_true, ite_false, Pi.zero_apply]

/-- The base event cuts the entire curried internal section. -/
theorem curry_input {a : Cell} {c : Constants} {first N : ℕ} (x : Realized c)
    {Z : Set Base} (hZ : MeasurableSet Z) (v : State a c first N) :
    ∀ᵐ z : Base ∂volume, MovingCellSections.curry x (input hZ v) z =
      if z ∈ Z then MovingCellSections.curry x v z else 0 := by
  have hs (i : MovingCellInternal.Allowed N) (n : ℕ) :
      ∀ᵐ z : Base ∂volume, MovingCellCoefficients.raw (input hZ v) n i.val z =ᵐ[volume]
        if z ∈ Z then MovingCellCoefficients.raw v n i.val z else 0 := by
    filter_upwards [ae_all_iff.mpr fun σ : Spins n =>
      Measure.ae_ae_eq_curry_of_prod (input_raw hZ v n i.val σ)] with z hz
    refine (ae_all_iff.mpr hz).mono fun k hk => funext fun σ => ?_
    by_cases h : z ∈ Z <;> simpa only [Function.curry, h, ite_true, ite_false, Pi.zero_apply] using hk σ
  filter_upwards [MovingSectionSupport.curry_wave_ae x (input hZ v),
    MovingSectionSupport.curry_wave_ae x v,
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun n => hs i n] with z hw hu hz
  by_cases h : z ∈ Z
  · rw [ite_eq_left h]
    apply lp.ext
    funext i
    apply (RowTableSpectrum.sectors x).ext
    intro n
    have hraw : MovingCellCoefficients.raw (input hZ v) n i.val z =ᵐ[volume]
        MovingCellCoefficients.raw v n i.val z := by
      simpa only [ite_eq_left h] using hz i n
    exact (hw i n).trans (hraw.trans (hu i n).symm)
  · rw [ite_eq_right h]
    apply lp.ext
    funext i
    change MovingCellSections.curry x (input hZ v) z i = (0 : x.H.E)
    apply (RowTableSpectrum.sectors x).zero_of_wave
    intro n
    exact (hw i n).trans (by simpa only [ite_eq_right h] using hz i n)

open MovingFillingFamilies
open MovingFieldBridge (bridge physical ae_shell_iff raw_ae)

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b} {C τ : ℝ}
  {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)
  {first : ℕ} (hN : 0 < N (rowCell a))
  (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)

/-- The active graph read carries the same base event as the input section. -/
theorem graph_read_cut {Z : Set Base} (hZ : MeasurableSet Z)
    (v : State a.val c first (N (rowCell a))) :
    let B := bridge (first := first) x F a hN hmargin
    ∀ᵐ ze ∂B.graphMeasure,
      B.read (MovingCellSections.curry x (input hZ v)) ze =
        if ze.1 ∈ Z then B.read (MovingCellSections.curry x v) ze else 0 := by
  let X := product (first := first) x a hN
  let B := bridge (first := first) x F a hN hmargin
  let u : Lp X.internal.E 2 (volume : Measure Base) := MovingCellSections.curry x v
  let w : Lp X.internal.E 2 (volume : Measure Base) := MovingCellSections.curry x (input hZ v)
  let g (ze : Base × Ordered a.val) := if ze.1 ∈ Z then B.read u ze else 0
  have hm : Measurable g :=
    Measurable.ite (measurable_fst hZ)
      (Lp.stronglyMeasurable (B.read u)).measurable measurable_const
  change ∀ᵐ ze ∂B.graphMeasure, B.read w ze = g ze
  apply B.ae_graph (measurableSet_eq_fun (Lp.stronglyMeasurable (B.read w)).measurable hm)
  filter_upwards [B.slices u, B.slices w, curry_input x hZ v] with z hu hw hz
  change w z = (if z ∈ Z then u z else 0) at hz
  by_cases h : z ∈ Z
  · rw [ite_eq_left h] at hz
    filter_upwards [hu, hw] with e h₁ h₂
    change B.read w (z,e) = if z ∈ Z then B.read u (z,e) else 0
    rw [ite_eq_left h, h₂, hz, ← h₁]
  · rw [ite_eq_right h] at hz
    filter_upwards [hw, Lp.coeFn_zero ℂ 2 (occupationMeasure.prod
      ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2))] with e h₂ hzero
    change B.read w (z,e) = if z ∈ Z then B.read u (z,e) else 0
    rw [ite_eq_right h, h₂, hz, map_zero]
    exact hzero

/-- The physical branch sees the hard energy and the hard-plus-filling momentum. -/
theorem raw_cut {Z : Set Base} (hZ : MeasurableSet Z)
    (v : State a.val c first (N (rowCell a))) (n l : ℕ) :
    ∀ᵐ q : Shell n × Shell a.val.hardCount × Shell l
        ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell a.val.hardCount)).prod volume)),
      ∀ t : Spins n, ∀ f : Spins l,
        MovingFieldBridge.raw x F a hN hmargin (input hZ v) n l q t f =
          if (Body.energy c q.2.1, Body.momentum c q.2.1 + Body.momentum c q.2.2) ∈ Z
            then MovingFieldBridge.raw x F a hN hmargin v n l q t f else 0 := by
  let B := bridge (first := first) x F a hN hmargin
  have hg := B.physicalLaw.quasiMeasurePreserving.ae (graph_read_cut x F a hN hmargin hZ v)
  have hbranch := (ae_shell_iff (a := a.val)).mp hg n l
  apply ae_all_iff.mpr
  intro t
  apply ae_all_iff.mpr
  intro f
  filter_upwards [hbranch t f, raw_ae x F a hN hmargin (input hZ v) t f,
    raw_ae x F a hN hmargin v t f] with q hq hL hR
  let e : Ordered a.val := (⟨n,q.1,t⟩,q.2.1,⟨l,q.2.2,f⟩)
  change B.read (MovingCellSections.curry x (input hZ v)) (physical c a.val e) =
    if (Body.energy c q.2.1, Body.momentum c q.2.1 + Body.momentum c q.2.2) ∈ Z
      then B.read (MovingCellSections.curry x v) (physical c a.val e) else 0 at hq
  exact hL.trans (hq.trans (congrArg
    (fun y => if (Body.energy c q.2.1, Body.momentum c q.2.1 + Body.momentum c q.2.2) ∈ Z then y else 0)
    hR.symm))

end QG.Scalar.Binding.OccupiedBaseCut
