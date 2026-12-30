import QG.Scalar.Measurements.NullFaces.Operators.FaceGreenTranslation
import QG.Scalar.Measurements.NullFaces.Charts.SeedVacuumFace
import QG.Scalar.Fields.Slices.WaitGreenSolutions

/-! Signed Green solutions on the whole slab of the original vacuum diamond. -/

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null QG.Canonical.Null
open QG.Scalar.Fields QG.Scalar.Geometry
open private vacuumTensor from QG.Scalar.Measurements.Area.VacuumArea

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}

private theorem flatGreen_restart (t : ℝ) :
    QG.Canonical.restart e [((0 : Label),t)] 0 = 0 := by
  simp [QG.Canonical.restart,QG.Canonical.follow]

private theorem flatGreen_date (t : ℝ) :
    ∃ δ ∈ Ioc (0 : ℝ) e.small, |t| * δ ≤ e.time := by
  let δ := min e.small (e.time / (1 + |t|))
  have hDenom : 0 < (1 + |t|) := by positivity
  have hδ : 0 < δ := lt_min e.positive.2.1 (div_pos e.positive.2.2.1 hDenom)
  refine ⟨δ, ⟨hδ, min_le_left _ _⟩, ?_⟩
  have h := (le_div_iff₀ hDenom).mp (min_le_right e.small (e.time / (1 + |t|)))
  nlinarith only [h, hδ]

private theorem flatGreen_regular (t : ℝ) :
    QG.Canonical.Regular e [((0 : Label),t)] := by
  intro i
  have hi : i = ⟨0,by simp⟩ := by
    apply Fin.ext
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
  subst i
  obtain ⟨δ,hδ,hTime⟩ := flatGreen_date (e := e) t
  rw [flatGreen_restart]
  exact ⟨x_zero, δ, hδ.1, by simpa only [xNorm_zero] using hδ.1.le,
    by simpa only [add_zero] using hδ.2, by simpa using hTime⟩

private theorem flatGreen_waitFields (t : ℝ) :
    QG.Canonical.waitMetric e [((0 : Label),t)] 0 = (fun _ => vacuumTensor) ∧
    QG.Canonical.waitScalar e [((0 : Label),t)] 0 = 0 := by
  have h := seedVacuum_waitFields (e := e)
  unfold QG.Canonical.waitMetric QG.Canonical.waitScalar QG.Canonical.segment at h ⊢
  simpa only [flatGreen_restart] using h

private theorem flatGreen_waitADM (t : ℝ) (p : Four) :
    waitSpatialMetric e [((0 : Label),t)] 0 p = 1 ∧
    waitLapse e [((0 : Label),t)] 0 p = 1 ∧ waitShift e [((0 : Label),t)] 0 p = 0 := by
  obtain ⟨δ,hδ,hTime⟩ := flatGreen_date (e := e) p.1
  have h' : |p.1| ≤ e.time / δ := (le_div_iff₀ hδ.1).mpr hTime
  have hE := e.evolution 0 δ x_zero (by simpa only [xNorm_zero] using hδ.1.le) hδ
  have hZero : e.flow 0 p.1 =ᵐ[volume] 0 :=
    (hE.2.1 _ (zero_development e EventuallyEq.rfl _) _ h').symm
  obtain ⟨hBall,hSmooth,_⟩ := hE.1.2 p.1 (abs_le.mp h')
  have hLift := (e.constrained _ hBall hSmooth).2.2.2 hZero
  have hMetric : spatialMetric c (0 : Amp) 0 p.2 = 1 := by
    ext i j
    simp [spatialMetric, position, inverseReal, realMate, kr, Matrix.one_apply]
  simp only [waitSpatialMetric, waitLapse, waitShift, QG.Canonical.segment, flatGreen_restart,
    hLift, spatialMetric_congr c hZero, hMetric, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply,
    add_zero]
  exact ⟨trivial,trivial,rfl⟩

private theorem flatGreen_nearFlat (t : ℝ) (I : Set ℝ) :
    NearFlatADMStrip (QG.Canonical.waitMetric e [((0 : Label),t)] 0)
      (waitSpatialMetric e [((0 : Label),t)] 0) (waitLapse e [((0 : Label),t)] 0)
      (waitShift e [((0 : Label),t)] 0) I 0 := by
  refine ⟨le_rfl, fun _ _ => rfl, fun p _ => ?_, fun p _ => ?_, fun p _ => ?_,
    fun p _ u => ?_, fun p q _ _ s _ u _ => ?_⟩
  · rw [(flatGreen_waitADM t p).1]
    exact Matrix.PosDef.one
  · rw [(flatGreen_waitADM t p).2.1]
    norm_num
  · rw [(flatGreen_waitADM t p).2.2, norm_zero]
    norm_num
  · rw [(flatGreen_waitADM t p).1]
    have hPair : admSpatialPair (1 : Mat3) (fun j => u j) (fun j => u j) = ‖u‖ ^ 2 := by
      rw [admSpatialPair, Matrix.one_mulVec, PiLp.norm_sq_eq_of_L2 (fun _ : Axis => ℝ)]
      simp only [dotProduct, Real.norm_eq_abs, sq_abs]
      exact Finset.sum_congr rfl fun _ _ => (pow_two _).symm
    rw [hPair]
    constructor <;> nlinarith [sq_nonneg ‖u‖]
  · rw [(flatGreen_waitFields (e := e) t).1]
    simp

private theorem flatGreen_interior {t : ℝ} (ht : 0 < t) :
    ScalarModel.interior [((0 : Label),t)] 0 = Ioo 0 t := by
  simpa [ScalarModel.interior, waitTime] using Set.uIoo_of_le ht.le

/-- Both orientations solve the full Einstein–scalar linearization on
any prescribed bounded open time interval at the literal vacuum mark.
The solution vanishes as a germ outside a spatial ball on each closed
subinterval. -/
theorem flatDiamond_compactlyCarriedGreen_on_Ioo {b l u : ℝ} (D : Diamond e b (0 : Label))
    (hlu : l < u) {J : Source} (hJ : CompleteSource D.g D.field (Ioo l u) J)
    (forward : Bool) :
    ∃ v, Green c D.g D.field (Ioo l u) J v forward ∧
      ∀ {a d : ℝ}, Icc a d ⊆ Ioo l u →
        ∃ R : ℝ, ∀ p : Four, p.1 ∈ Icc a d → R < ‖p.2‖ →
          (v.1 =ᶠ[𝓝 p] 0) ∧ (v.2 =ᶠ[𝓝 p] 0) := by
  let t := u-l
  let d : History := [((0 : Label),t)]
  let g := QG.Canonical.waitMetric e d 0
  let φ := QG.Canonical.waitScalar e d 0
  have hWait : ScalarModel.interior d 0 = Ioo 0 t := flatGreen_interior (sub_pos.mpr hlu)
  obtain ⟨hg,hφ⟩ := flatGreen_waitFields (e := e) t
  change g = _ at hg
  change φ = _ at hφ
  have hD := seedVacuum_diamondFields D rfl
  have hShift (a : ℝ) : D.g ∘ faceTimeTranslate a = g ∧ D.field ∘ faceTimeTranslate a = φ := by
    rw [hD.1,hD.2.1,hg,hφ]
    exact ⟨rfl,rfl⟩
  have hRestore (a : ℝ) : g ∘ faceTimeTranslate a = D.g ∧ φ ∘ faceTimeTranslate a = D.field := by
    rw [hD.1,hD.2.1,hg,hφ]
    exact ⟨rfl,rfl⟩
  have hshiftTime : ((fun s : ℝ => s + l) ⁻¹' Ioo l u) = ScalarModel.interior d 0 := by
    rw [hWait]
    ext s
    change (l < s + l ∧ s + l < u) ↔ (0 < s ∧ s < u-l)
    constructor <;> rintro ⟨hlo,hhi⟩ <;> exact ⟨by linarith,by linarith⟩
  have hrestoreTime : ((fun s : ℝ => s + -l) ⁻¹' ScalarModel.interior d 0) = Ioo l u := by
    rw [← hshiftTime]
    ext s
    simp
  have hShiftJ := faceCompleteSource_translate hJ l
  rw [(hShift l).1,(hShift l).2,hshiftTime] at hShiftJ
  obtain ⟨v,hv,hCarrier⟩ := wait_exists_compactlyCarriedGreen e
    (d := d) (i := 0) (flatGreen_regular t) (by simp [d])
    (fun {_ _} _ => ⟨0, flatGreen_nearFlat t _⟩) (faceTranslateSource l J) hShiftJ forward
  have hJrestore : faceTranslateSource (-l) (faceTranslateSource l J) = J := by
    have hInv (p : Four) : faceTimeTranslate l (faceTimeTranslate (-l) p) = p := by
      apply Prod.ext
      · simp [add_assoc]
      · simp
    exact Prod.ext (funext fun p => congrArg J.1 (hInv p)) (funext fun p => congrArg J.2 (hInv p))
  have hV := faceGreen_translate hv (-l)
  rw [(hRestore (-l)).1,(hRestore (-l)).2,hrestoreTime,hJrestore] at hV
  refine ⟨_,hV,?_⟩
  intro a z hsub
  have hSub : Icc (a-l) (z-l) ⊆ ScalarModel.interior d 0 := by
    intro s hs
    have hs' : s+l ∈ Icc a z := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    rw [← hshiftTime]
    exact hsub hs'
  obtain ⟨R,hR⟩ := hCarrier hSub
  refine ⟨R,fun p hp hfar => ?_⟩
  have hShiftP : (faceTimeTranslate (-l) p).1 ∈ Icc (a-l) (z-l) := by
    rw [faceTimeTranslate_fst, ← sub_eq_add_neg]
    exact ⟨sub_le_sub_right hp.1 l,sub_le_sub_right hp.2 l⟩
  obtain ⟨hM,hΨ⟩ := hR (faceTimeTranslate (-l) p) hShiftP (by simpa only [faceTimeTranslate_snd] using hfar)
  have hC : Tendsto (faceTimeTranslate (-l)) (𝓝 p) (𝓝 (faceTimeTranslate (-l) p)) :=
    (faceTimeTranslate (-l)).continuous.continuousAt
  exact ⟨hM.comp_tendsto hC,hΨ.comp_tendsto hC⟩

/-- Both causal branches for the same complete source on the whole
symmetric slab of the vacuum diamond. -/
theorem flatDiamond_signedGreen {τ b : ℝ} (D : Diamond e b (0 : Label))
    (hSlab : D.slab = Ioo (-τ) τ) {J : Source} (hJ : CompleteSource D.g D.field D.slab J) :
    ∃ R A, Green c D.g D.field D.slab J R true ∧ Green c D.g D.field D.slab J A false := by
  have hFuture : D.future ∈ D.slab :=
    D.regular.2.1 ⟨(D.regular.2.2.1.trans D.regular.2.2.2.1).le,le_rfl⟩
  rw [hSlab] at hFuture hJ ⊢
  have hτ : -τ < τ := hFuture.1.trans hFuture.2
  obtain ⟨R,hR,_⟩ := flatDiamond_compactlyCarriedGreen_on_Ioo D hτ hJ true
  obtain ⟨A,hA,_⟩ := flatDiamond_compactlyCarriedGreen_on_Ioo D hτ hJ false
  exact ⟨R,A,hR,hA⟩

/-- Both causal branches on the exact registered vacuum slab, with all
equations and support in the original spacetime coordinates. -/
theorem SeedDiamondRawInputs.vacuum_signedGreen {τ b : ℝ}
    (D : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {p : Param}
    (hχ : Completion χ) (hz : Seed c χ p 0) :
    let E := D.realize hχ hz
    ∀ J : Source, CompleteSource E.g E.field E.slab J →
      ∃ R A, Green c E.g E.field E.slab J R true ∧ Green c E.g E.field E.slab J A false := by
  intro E J hJ
  exact flatDiamond_signedGreen E (τ := τ) rfl hJ

end QG.Scalar.Laboratory
