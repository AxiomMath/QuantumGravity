import QG.Scalar.Fields.Newton.Cubic.NewtonPlacement
import QG.Scalar.Dynamics.Einstein.Opening.OpeningCentre
import QG.Scalar.Dynamics.Einstein.Opening.OpeningRotation
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSoftFix
import QG.Scalar.Dynamics.Einstein.Opening.OpeningWord

/-! The soft fitted column approximates the physical opening on the radial interval. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Witness Boson Fields Radiation QG.Approximation
open QG.Geometry (freeEnergy)
open QG.Scalar.Geometry (energyData_zero xNorm_zero)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

local notation "X₀" => D.final F p o
local notation "W" => D.field F p o
local notation "E" => D.background F p o

/-- The soft column from the regular rotations agrees with the physical
launch up to the fitted approximation error on a common radial interval. -/
theorem opening_soft_approx
    (hLow : NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    {U V : Unitary completedHilbert completedHilbert} {win : Canonical.RadialDelay.Windows}
    (hReg : (D.factors F p o).regular = U.trans V)
    (hFix : Radiation.PowerPlacementFix X₀ win V)
    {n : ℕ} (z : Fin n → Label) (L b : ℕ → ℝ) (u : ℕ → Label)
    (hL : Tendsto L atTop atTop) (hp : ∀ k, 0 < L k) (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ k, u k ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u k) = 1 ∧
      0 < b k ∧ smallData D.s (b k • u k))
    {y : ℕ → Amp} (hRot : OpeningRotation (lateShear c) hp b u y)
    {w : ℕ → completedHilbert.E} (hw : JointColumn (completedSectors.fock c.hbar).energy L w)
    (hN : ∀ k, ‖w k‖ = 1)
    (hApprox : ∀ᶠ k in atTop, ‖turnLaunch c U (L k) (b k • u k) -
      completedSectors.scaling (L k) (completedSectors.displacement (L k • toAmp c (y k)) (w k))‖ ≤
        (L k)^(-7/8 : ℝ)) :
    ∃ v : ℕ → (X₀).H.E, (∀ k, ‖v k‖ = 1) ∧
      OpeningSoft (D.factors F p o) completedSectors win L b u v ∧
      ∃ r > (0 : ℝ), ∀ᶠ k in atTop, b k ≤ openingRadius win r (L k) →
        ‖launch W (b k • u k) (L k) - v k‖ ≤ (L k)^(-4/5 : ℝ) := by
  let f := D.factors F p o
  let a (k : ℕ) := b k • u k
  let q (k : ℕ) := completedSectors.scaling (L k)
    (completedSectors.displacement (L k • toAmp c (y k)) (w k))
  let v (k : ℕ) := fittedFrame f completedSectors (L k) 1 (y k) (w k)
  have hUnit (k : ℕ) : u k ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u k) = 1 ∧
      0 < b k := ⟨(hu k).1, (hu k).2.1, (hu k).2.2.1⟩
  have hClose := hRot.close z hb hUnit
  obtain ⟨hFitted, A, _, hAmp⟩ := hRot.fitted z hL hb hUnit
  obtain ⟨⟨M, _, hMoments⟩, ⟨K, hK, hPrice⟩, _⟩ :=
    relative_soft_centre c z hb hUnit hFitted.smooth hClose
  have hFock : (X₀).F = completedSectors.fock c.hbar := rfl
  have hw' : JointColumn (X₀).F.energy L w := hw
  obtain ⟨r, hr, hStage⟩ := opening_soft_fix completedSectors hFock hFix hL
    (fun k => (hUnit k).2.2) hFitted.smooth hFitted.valid hMoments hK hPrice hw' hN
  have hAssign : Assigned X₀ f :=
    (F.finalLaws.registeredAssignment p o (QG.Scalar.Integration.registeredFactors F p o) rfl rfl).1.2.2
  refine ⟨v, fun k => (LinearIsometryEquiv.norm_map _ _).trans (hN k), ?_, r, hr, ?_⟩
  · have hSubpower : subpower atTop L (fun _ => A) 0 := by
      intro ε hε
      simpa only [zero_add, Function.comp_def] using
        ((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop |A|
    refine ⟨y, r, fun _ => A, hr, hSubpower, hFitted.smooth, hClose, ?_, ?_⟩
    · filter_upwards [hAmp] with k hk
      exact fun _ => ⟨hFitted.valid k, hk⟩
    · have hRestrict := hw'.restrict_ite (fun k => b k ≤ openingRadius win r (L k))
      have hColumn : (fun k => if b k ≤ openingRadius win r (L k) then
          (fittedFrame f completedSectors (L k) 1 (y k)).symm (v k) else 0) =
          (fun k => if b k ≤ openingRadius win r (L k) then w k else 0) := by
        funext k
        exact congrArg (fun t : (X₀).H.E => if b k ≤ openingRadius win r (L k) then t else 0)
          ((fittedFrame f completedSectors (L k) 1 (y k)).symm_apply_apply (w k))
      exact hColumn.symm ▸ hRestrict
  · let K₀ := insert (0 : Label) (range a)
    have ha (k : ℕ) : a k ∈ K₀ := mem_insert_of_mem _ (mem_range_self k)
    have hCompact : IsCompact K₀ :=
      opening_shrinking_compact z b u hb fun k => ⟨(hu k).1, (hu k).2.1⟩
    have hSpan : K₀ ⊆ Submodule.span ℝ (range z) := by
      intro x hx
      rcases mem_insert_iff.mp hx with rfl | ⟨k, rfl⟩
      · exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (hu k).1
    have hSize : ∀ x ∈ K₀, xNorm 6 (energyData c x) ≤ D.δ := by
      intro x hx
      rcases mem_insert_iff.mp hx with rfl | ⟨k, rfl⟩
      · rw [energyData_zero, xNorm_zero]
        exact D.entranceSize.1.le
      · exact (D.entrance _ (hu k).2.2.2).2.1
    have hGood := opening_goodFamily E z K₀ hCompact hSpan D.entranceSize hSize
    have hBoundary : (X₀).θ.boundary = (lateShear c).boundary completedSectors whiteBasis := rfl
    have hPlace := newton_unplaced_launch hAssign W E (lateShear c) completedSectors whiteBasis
      hBoundary (D.centres F p o le_rfl) hLow K₀ hCompact hGood 1
    let v₀ (k : ℕ) := newtonUnplaced f (lateShear c) completedSectors whiteBasis
      (L k) (a k) completedSectors.vac
    have hUnplaced (k : ℕ) : v₀ k = f.particle (V (turnLaunch c U (L k) (a k))) := by
      have hRegular : f.regular = U.trans V := hReg
      let s : (X₀).H.E :=
        (lateShear c).W completedSectors whiteBasis (L k • dilate (L k) (amplitude c.hbar (a k)))
          (completedSectors.scaling (L k) completedSectors.vac)
      exact congrArg (fun T => f.particle (T s)) hRegular
    have hFrame (k : ℕ) : v k = f.particle (q k) := by
      have hDisplacement := fittedDisplacement_eq_soft (x := X₀) completedSectors
        (u := L k) one_ne_zero (y k)
      exact congrArg (fun T : Unitary (X₀).H (X₀).H => T (w k))
        ((particle_frame_eq f hAssign _).trans (congrArg (fun T => T.trans f.particle) hDisplacement))
    have hGrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/40)).comp hL).eventually_ge_atTop 3
    filter_upwards [hL.eventually hPlace, hApprox, hStage, hL.eventually_ge_atTop (1 : ℝ), hGrow]
      with k hkPlace hkApprox hkStage hkOne hkGrow
    intro hkCap
    have hComparison : ‖launch W (a k) (L k) - v₀ k‖ ≤ (L k)⁻¹ := by
      have h := hkPlace (a k) (ha k)
      rw [pow_one] at h
      exact h
    have hMove : ‖V (turnLaunch c U (L k) (a k)) - q k‖ ≤ (L k)^(-7/8 : ℝ) + (L k)⁻¹ := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (V (q k)) _).trans ?_
      rw [← map_sub, V.norm_map]
      exact add_le_add hkApprox (hkStage hkCap)
    have hInv : (L k)⁻¹ ≤ (L k)^(-7/8 : ℝ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hkOne (by norm_num)
    have hParticle (s t : (X₀).H.E) : ‖f.particle s - f.particle t‖ = ‖s - t‖ := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    have hPhysical : ‖v₀ k - v k‖ = ‖V (turnLaunch c U (L k) (a k)) - q k‖ :=
      (congrArg₂ (fun s t : (X₀).H.E => ‖s - t‖) (hUnplaced k) (hFrame k)).trans (hParticle _ _)
    change ‖launch W (a k) (L k) - v k‖ ≤ _
    calc
      _ ≤ ‖launch W (a k) (L k) - v₀ k‖ + ‖v₀ k - v k‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (L k)⁻¹ + ((L k)^(-7/8 : ℝ) + (L k)⁻¹) :=
        add_le_add hComparison (hPhysical.trans_le hMove)
      _ ≤ 3 * (L k)^(-7/8 : ℝ) := by linarith only [hInv]
      _ ≤ (L k)^(3/40 : ℝ) * (L k)^(-7/8 : ℝ) := mul_le_mul_of_nonneg_right hkGrow (by positivity)
      _ = (L k)^(-4/5 : ℝ) := by rw [← Real.rpow_add (hp k)]; norm_num

end QG.Scalar.Dynamics.Einstein
