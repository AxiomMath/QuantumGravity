import QG.Scalar.Geometry.Radial.Evolution.RadialPhaseSixStagePlacement
import QG.Scalar.Geometry.MassVariation.MassRaySpatialJetRecovery

/-! Exact selected increments in the native order-six completion, with
a quantitative criterion for membership in the stationary graph. -/

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Boson QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open QG.ScalarModel.BH (Schedule units constraintsNorm jetAux)
open QG.Canonical.BH.FractionSymbol
open private spatialDerivative_sub_smooth from QG.Geometry.Constraints.SmoothLift
open private ordered_spatialDerivative_le_constraintsNorm
  from QG.Scalar.Geometry.MassVariation.MassRaySpatialJetRecovery

local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 6)

set_option synthInstance.maxSize 2048

/-- Every smooth selected endpoint in the original order-six chart has
an exact strong affine increment. A bound on the ordered spatial jets
of the physical increment controls its completed norm, with Lebesgue
volume on the entire physical space. -/
theorem onBranch_phaseSixAuxiliary_increment_of_spatial_jets
    {y u : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (chart : Canonical.BH.onBranch y a 6 d B solve) (hy : SmoothEnergy y)
    (hd : 0 < d) (hu : SmoothEnergy u) (hnear : xNorm 6 (u-y) < d)
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ (q : AuxiliarySlot) (l : List Axis), 0 < l.length → l.length ≤ 7 →
      MemLp (spatialDerivative (auxiliarySlot (solve u-a) q) l) 2 volume ∧
      lpNorm (spatialDerivative (auxiliarySlot (solve u-a) q) l) 2 volume ≤ C) :
    ∃ v : StrongAux, ‖v‖ ≤ (Fintype.card (Orders 6) : ℝ) *
      (Fintype.card (Axis × Axis) : ℝ) * C ∧
      phaseSixAuxiliary a (coordinates 6 u - coordinates 6 y, v) = solve u := by
  classical
  let V := solve u - a
  have hStat := (chart.2 u hu hnear).1
  have hBase : Energy.Stationary units y 0 a := by
    have h := (chart.2 y hy (by simpa only [sub_self, xNorm_zero] using hd)).1
    rwa [chart.1] at h
  have hSub (q : AuxiliarySlot) : auxiliarySlot V q = auxiliarySlot (solve u) q - auxiliarySlot a q := by
    rcases q with ⟨(_ | _), (_ | _)⟩ <;> rfl
  have h (q : AuxiliarySlot) : ∃ v : ScalarCompletion 6, ‖v‖ ≤ (Fintype.card (Orders 6) : ℝ) *
      (Fintype.card (Axis × Axis) : ℝ) * C ∧
      ∀ x, dirichletValue 4 v x = auxiliarySlot V q x := by
    have huq := auxiliarySlot_mem (solve u) q
    have haq := auxiliarySlot_mem a q
    refine exists_dirichletValue_of_spatial_jets 4 (auxiliarySlot V q) ?_ ?_ hC ?_
    · rw [hSub]
      exact fun n => ((hStat.regular _ huq).1 n).sub ((hBase.regular _ haq).1 n)
    · rw [hSub]
      exact (hStat.dirichlet _ huq).sub (hBase.dirichlet _ haq)
    · exact hBound q
  choose v hv hV using h
  refine ⟨v, (pi_norm_le_iff_of_nonneg (by positivity)).mpr hv, ?_⟩
  have hSlot (q : AuxiliarySlot) :
      auxiliarySlot (phaseSixAuxiliary a (coordinates 6 u - coordinates 6 y, v)) q =
        auxiliarySlot (solve u) q := by
    rw [phaseSixAuxiliary_slot, nativeAuxiliaryIncrement_slot]
    funext x
    rw [Pi.add_apply, hV, hSub, Pi.sub_apply, add_sub_cancel]
  exact Prod.ext (Prod.ext (hSlot (false, none)) (funext fun i => hSlot (false, some i)))
    (Prod.ext (hSlot (true, none)) (funext fun i => hSlot (true, some i)))

/-- The zeroth selected-branch jet gives a finite, uniform order-six
bound for the exact auxiliary increment throughout the chart. -/
theorem onBranch_phaseSixAuxiliary_increment
    {y u : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (chart : Canonical.BH.onBranch y a 6 d B solve) (hy : SmoothEnergy y)
    (hd : 0 < d) (hu : SmoothEnergy u) (hnear : xNorm 6 (u-y) < d) :
    ∃ v : StrongAux, ‖v‖ ≤ (Fintype.card (Orders 6) : ℝ) *
      (Fintype.card (Axis × Axis) : ℝ) * (2 * max (B 0) 0) ∧
      phaseSixAuxiliary a (coordinates 6 u - coordinates 6 y, v) = solve u := by
  have hBaseNear : xNorm 6 (y-y) < d := by simpa only [sub_self, xNorm_zero] using hd
  have hStat := (chart.2 u hu hnear).1
  have hBase : Energy.Stationary units y 0 a := chart.1 ▸ (chart.2 y hy hBaseNear).1
  have hAt {p : Amp} (hp : SmoothEnergy p) (hn : xNorm 6 (p-y) < d)
      (q : AuxiliarySlot) (l : List Axis) (hl : 0 < l.length) (hLen : l.length ≤ 7) :
      MemLp (spatialDerivative (auxiliarySlot (solve p) q) l) 2 volume ∧
      lpNorm (spatialDerivative (auxiliarySlot (solve p) q) l) 2 volume ≤ max (B 0) 0 := by
    have hZero : jetAux (fun t : ℝ => solve (p + t • (0 : Amp))) 0 = solve p := by
      simp only [jetAux, iteratedDeriv_zero, smul_zero, add_zero]
    have hJet := ((chart.2 p hp hn).2.2 0 x_zero (by simp only [xNorm_zero, zero_le_one]) 0).2
    rw [hZero] at hJet
    have h := (ordered_spatialDerivative_le_constraintsNorm (auxiliarySlot_mem (solve p) q) l hl hLen).trans hJet
    refine ⟨h.trans_lt ENNReal.ofReal_lt_top, ?_⟩
    simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal'] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  refine onBranch_phaseSixAuxiliary_increment_of_spatial_jets chart hy hd hu hnear (by positivity) ?_
  intro q l hl hLen
  have hSlot : auxiliarySlot (solve u - a) q = auxiliarySlot (solve u) q - auxiliarySlot a q := by
    rcases q with ⟨(_ | _), (_ | _)⟩ <;> rfl
  rw [hSlot, spatialDerivative_sub_smooth (hStat.regular _ (auxiliarySlot_mem _ q)).1
    (hBase.regular _ (auxiliarySlot_mem _ q)).1]
  obtain ⟨h₁, hb₁⟩ := hAt hu hnear q l hl hLen
  obtain ⟨h₂, hb₂⟩ := hAt hy hBaseNear q l hl hLen
  rw [chart.1] at h₂ hb₂
  refine ⟨h₁.sub h₂, (lpNorm_sub_le h₁ (by norm_num)).trans ?_⟩
  rw [two_mul]
  exact add_le_add hb₁ hb₂

/-- A finite constraints norm for the physical auxiliary increment
controls its completed order-six norm on the full space. -/
theorem onBranch_phaseSixAuxiliary_increment_of_constraintsNorm
    {y u : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (chart : Canonical.BH.onBranch y a 6 d B solve) (hy : SmoothEnergy y)
    (hd : 0 < d) (hu : SmoothEnergy u) (hnear : xNorm 6 (u-y) < d)
    {C : ℝ} (hC : 0 ≤ C) (hBound : constraintsNorm 6 (solve u-a) ≤ ENNReal.ofReal C) :
    ∃ v : StrongAux, ‖v‖ ≤ (Fintype.card (Orders 6) : ℝ) *
      (Fintype.card (Axis × Axis) : ℝ) * C ∧
      phaseSixAuxiliary a (coordinates 6 u - coordinates 6 y, v) = solve u := by
  refine onBranch_phaseSixAuxiliary_increment_of_spatial_jets chart hy hd hu hnear hC ?_
  intro q l hl hLen
  have h := (ordered_spatialDerivative_le_constraintsNorm (auxiliarySlot_mem (solve u-a) q) l hl hLen).trans hBound
  refine ⟨h.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal hC] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- A quantitative bound on the physical selected auxiliary increment
places the exact representative in a prescribed open phase-six ball. -/
theorem onBranch_phaseSixAuxiliary_ball_of_constraintsNorm
    {y u : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (chart : Canonical.BH.onBranch y a 6 d B solve) (hy : SmoothEnergy y)
    (hd : 0 < d) (hu : SmoothEnergy u) (hnear : xNorm 6 (u-y) < d)
    {e C : ℝ} (hC : 0 ≤ C) (hFree : xNorm 6 (u-y) < e)
    (hAux : (Fintype.card (Orders 6) : ℝ) * (Fintype.card (Axis × Axis) : ℝ) * C < e)
    (hBound : constraintsNorm 6 (solve u-a) ≤ ENNReal.ofReal C) :
    ∃ v : StrongAux, (coordinates 6 u - coordinates 6 y, v) ∈ ball (0 : StrongPhaseSixParameter) e ∧
      phaseSixAuxiliary a (coordinates 6 u - coordinates 6 y, v) = solve u := by
  obtain ⟨v, hv, hRep⟩ :=
    onBranch_phaseSixAuxiliary_increment_of_constraintsNorm chart hy hd hu hnear hC hBound
  refine ⟨v, ?_, hRep⟩
  rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
  refine ⟨?_, hv.trans_lt hAux⟩
  rw [← coordinates_sub (hu 6) (hy 6)]
  exact (coordinates_norm_le_xNorm (x_sub (hu 6) (hy 6))).trans_lt hFree

/-- The selected physical auxiliary increment enters the exact radial
stage theorem once its order-six constraints norm fits the graph budget.
One scalar Fourier L² width applies over the full ratio interval and
over every physical placement. -/
theorem continuation_transported_stage_radialSolve_of_increment_bound
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {s : Schedule} {j : ℕ} (S : Stage s j) {d : ℝ} {B : ℕ → ℝ} (hd : 0 < d)
    (chart : Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (hpower : ∀ L ∈ Icc (1 / 4 : ℝ) 4,
      4 * S.edge ≤ probePower S.probe (L • dilate L (toAmp units (A.y t))))
    (hBand : 2 / s.band j * (2 * 4 ^ (7 : ℕ) * xNorm 7 (A.y t)) < d / (2 * 4 ^ (6 : ℕ))) :
    ∃ e > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ L ∈ Icc (1 / 4 : ℝ) 4, ∀ (z : Amp) (a : Space3), Amplitude z →
      lpNorm (fun k => z k sc - DS.translate a (L • dilate L (toAmp units (A.y t))) k sc) 2 volume < ρ →
      let q := S.radialData z
      let u := toEnergy units q
      let y := dilatedEnergy L⁻¹ u
      let b := dilatedSolve L (A.solve t) u
      xNorm 6 (y - A.y t) < e →
      constraintsNorm 6 (A.solve t y - A.a t) ≤ ENNReal.ofReal κ →
      regularSolve q b (radialFourthRoot b) := by
  obtain ⟨e, he, ρ₁, hρ₁, hRadial⟩ :=
    continuation_transported_stage_radialSolve_of_phaseSix_lift A t hC S chart hpower hBand
  obtain ⟨ρ₂, hρ₂, hOverlap⟩ := continuation_native_radialData_overlap A t S 6 hpower hBand
  let K := (Fintype.card (Orders 6) : ℝ) * (Fintype.card (Axis × Axis) : ℝ)
  let κ := e / (K + 1)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hκ : 0 < κ := div_pos he (by positivity)
  have hBudget : K * κ < e := by
    rw [show K * κ = (K * e) / (K + 1) by dsimp [κ]; ring]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [he]
  refine ⟨e, he, κ, hκ, min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun L hL z a hz hNear hf hAux => ?_⟩
  obtain ⟨hu, hOverlap₀⟩ := hOverlap L hL z a hz (hNear.trans_le (min_le_right ρ₁ ρ₂))
  obtain ⟨hy, hChart⟩ := continuation_inverse_dilated_overlap A t hL hu hOverlap₀
  apply hRadial L hL z a hz (hNear.trans_le (min_le_left ρ₁ ρ₂))
  exact onBranch_phaseSixAuxiliary_ball_of_constraintsNorm chart (A.lift t).2.1 hd hy hChart
    hκ.le hf hBudget hAux

end QG.Scalar.Geometry.Dirichlet
