import QG.Scalar.Scattering.SoftLimits.Packets.SoftRestLab
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpinCoefficients
import QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct

/-! Spin coefficients in the laboratory last-leg zoom, including the zero-zoom limit. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private softRestLabShape from QG.Scalar.Scattering.SoftLimits.Packets.SoftRestLab
open private screenTransport_lorentz_smul from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
open private measurableSet_occupation_nonzero
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationTransportSpin

/-- The fixed-total spin transport of the zoomed rest shape, extended by zero at singular legs. -/
def softRestSpin (ϑ : Cutoff) (a : ℝ) (i j : Spins 3) (z : SoftRestBase × ℝ) : ℂ :=
  if ∀ b, softRestLabShape a z.1 b ≠ 0 then
    fixedTotalSpinCoeff (momentumAt ϑ z.1.1 z.2) (softRestLabShape a z.1) i j
  else 0

private theorem measurable_softRestSpinShape (a : ℝ) : Measurable (softRestLabShape a) := by
  have hfirst : Measurable (firstTwo (α := Space3)) :=
    Measurable.of_eval fun b => by fin_cases b <;> exact measurable_pi_apply _
  have hshape : Measurable (fun z : SoftRestBase => (softRestChart a z).2) :=
    measurable_snd.comp (softRestChart_measurable a)
  have h : softRestLabShape a = fun z => Fin.snoc (firstTwo (softRestChart a z).2) z.2.1 := by
    funext z b
    fin_cases b <;> rfl
  rw [h]
  exact (measurable_shell_snoc 2).comp
    ((hfirst.comp hshape).prodMk (measurable_fst.comp measurable_snd))

private theorem measurable_softRestSpinScreen (a b : Axis) :
    Measurable (fun x : Four × Space3 => screenTransport (boostTo x.1) x.2 a b) := by
  let v (k : Space3) := axis a - (k a / ‖k‖ ^ 2) • k
  have hv : Measurable v := measurable_const.sub
    ((((PiLp.continuous_apply 2 (fun _ : Axis => ℝ) a).measurable).div
      (continuous_norm.measurable.pow_const 2)).smul measurable_id)
  have hboost : Measurable (fun x : Four × Four => boostTo x.1 x.2) := by
    unfold boostTo invariantMass minkowski
    fun_prop
  have hB : Measurable (fun x : Four × Space3 => boostTo x.1 (0, v x.2)) :=
    hboost.comp (measurable_fst.prodMk (measurable_const.prodMk (hv.comp measurable_snd)))
  have hK : Measurable (fun x : Four × Space3 => boostTo x.1 (nullVec x.2)) :=
    hboost.comp (measurable_fst.prodMk
      ((continuous_norm.measurable.prodMk measurable_id).comp measurable_snd))
  exact (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) b).measurable.comp
    (hB.snd.sub ((hB.fst.div hK.fst).smul hK.snd))

private theorem measurable_softRestSpinComponent (i j : Component) :
    Measurable (fun z : Four × Space3 => componentTransport (boostTo z.1) z.2 i j) := by
  rcases i with ⟨a,b⟩ | u <;> rcases j with ⟨d,e⟩ | v
  · exact Complex.continuous_ofReal.measurable.comp
      ((measurable_softRestSpinScreen a d).mul (measurable_softRestSpinScreen b e))
  all_goals exact measurable_const

private theorem measurable_softRestSpinCoeff (i j : Spins 3) :
    Measurable (fun z : Four × Shell 3 => fixedTotalSpinCoeff z.1 z.2 i j) := by
  unfold fixedTotalSpinCoeff
  apply Finset.measurable_prod
  intro l _
  let e (z : Four × Shell 3) : Four × Space3 := (z.1, z.2 l)
  have heval : Measurable (fun q : Shell 3 => q l) := measurable_pi_apply l
  have he : Measurable e := measurable_fst.prodMk (heval.comp measurable_snd)
  change Measurable ((fun z : Four × Space3 => componentTransport (boostTo z.1) z.2 (i l) (j l)) ∘ e)
  exact (measurable_softRestSpinComponent (i l) (j l)).comp he

theorem measurable_softRestSpin (ϑ : Cutoff) (a : ℝ) (i j : Spins 3) :
    Measurable (softRestSpin ϑ a i j) := by
  let p (z : SoftRestBase × ℝ) := softRestLabShape a z.1
  let P (z : SoftRestBase × ℝ) := momentumAt ϑ z.1.1 z.2
  let e (z : SoftRestBase × ℝ) : Four × Shell 3 := (P z, p z)
  have hp : Measurable p := (measurable_softRestSpinShape a).comp measurable_fst
  have hmass : Measurable (massAt ϑ) := by unfold massAt; fun_prop
  have hv : Measurable (fun z : SoftRestBase × ℝ => z.1.1) :=
    measurable_fst.comp measurable_fst
  have henergy : Measurable (fun z : SoftRestBase × ℝ =>
      Real.sqrt (‖z.1.1‖ ^ 2 + massAt ϑ z.2 ^ 2)) :=
    Real.continuous_sqrt.measurable.comp
      ((hv.norm.pow_const 2).add ((hmass.comp measurable_snd).pow_const 2))
  have hP : Measurable P := henergy.prodMk hv
  have hgate : MeasurableSet {z : SoftRestBase × ℝ | ∀ l, p z l ≠ 0} :=
    (measurableSet_occupation_nonzero 1).preimage hp
  have he : Measurable e := hP.prodMk hp
  have hcoeff :
      Measurable ((fun z : Four × Shell 3 => fixedTotalSpinCoeff z.1 z.2 i j) ∘ e) :=
    (measurable_softRestSpinCoeff i j).comp he
  exact Measurable.ite hgate hcoeff measurable_const

theorem norm_softRestSpin_le_one (ϑ : Cutoff) (a : ℝ) (i j : Spins 3) (z : SoftRestBase × ℝ) :
    ‖softRestSpin ϑ a i j z‖ ≤ 1 := by
  let P := momentumAt ϑ z.1.1 z.2
  let p := softRestLabShape a z.1
  have hP : P ∈ futureCone := momentumAt_future ϑ z.1.1 z.2
  by_cases hz : ∀ b, p b ≠ 0
  · rw [softRestSpin, ite_eq_left hz]
    exact norm_fixedTotalSpinCoeff_le_one (P := P) (p := p) hP hz i j
  · rw [softRestSpin, ite_eq_right hz]
    simp

private theorem continuousAt_softRestSpinComponent {P : Four} (hP : P ∈ futureCone)
    {k : Space3} (hk : k ≠ 0) (i j : Component) :
    ContinuousAt (fun p : Space3 => componentTransport (boostTo P) p i j) k := by
  have hB : Continuous (boostTo P) := (pairBoost P hP).L.toContinuousLinearEquiv.continuous
  have hK : Continuous (fun p : Space3 => boostTo P (nullVec p)) :=
    hB.comp (continuous_norm.prodMk continuous_id)
  have htime : (boostTo P (nullVec k)).1 ≠ 0 := (momentum_time_pos (pairBoost P hP) hk).ne'
  have hs (a b : Axis) : ContinuousAt (fun p : Space3 => screenTransport (boostTo P) p a b) k := by
    let v (p : Space3) := axis a - (p a / ‖p‖ ^ 2) • p
    have hv : ContinuousAt v k := continuousAt_const.sub
      ((((PiLp.continuous_apply 2 (fun _ : Axis => ℝ) a).continuousAt).div
        (continuous_norm.continuousAt.pow 2) (pow_ne_zero _ (norm_ne_zero_iff.mpr hk))).smul
        continuousAt_id)
    have hw : ContinuousAt (fun p : Space3 => boostTo P (0, v p)) k :=
      hB.continuousAt.comp (continuousAt_const.prodMk hv)
    exact (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) b).continuousAt.comp
      (hw.snd.sub ((hw.fst.div hK.continuousAt.fst htime).smul hK.continuousAt.snd))
  rcases i with ⟨a,b⟩ | i <;> rcases j with ⟨d,e⟩ | j
  · exact Complex.continuous_ofReal.continuousAt.comp ((hs a d).mul (hs b e))
  all_goals exact continuousAt_const

private theorem continuousAt_softRestSpinShape_zero (z : SoftRestBase) :
    ContinuousAt (fun a => softRestLabShape a z) 0 := by
  let r (a : ℝ) : Four × Angle := ((1, 0) - nullVec (a^5 • z.2.1), z.2.2)
  have hr : Continuous r := by unfold r nullVec; fun_prop
  have h₀ : (r 0).1 ∈ futureCone := by simp [r, nullVec, futureCone]
  have hpair := (continuousAt_boostedRestPair h₀).comp hr.continuousAt
  apply continuousAt_pi.mpr
  intro b
  refine Fin.lastCases ?_ (fun l => ?_) b
  · simpa only [softRestLabShape, Fin.snoc_last] using
      (continuousAt_const : ContinuousAt (fun _ : ℝ => z.2.1) 0)
  · simpa only [softRestLabShape, Fin.snoc_castSucc, Function.comp_def, r] using
      (continuous_apply l).continuousAt.comp hpair

/-- The spin transport of the last-leg zoom has a limit at every fixed base point. -/
theorem softRestSpin_limit (ϑ : Cutoff) (i j : Spins 3) (z : SoftRestBase × ℝ) :
    Tendsto (fun a => softRestSpin ϑ a i j z) (𝓝 (0 : ℝ)) (𝓝 (softRestSpin ϑ 0 i j z)) := by
  by_cases hl : z.1.2.1 = 0
  · have hz (a : ℝ) : softRestSpin ϑ a i j z = 0 := by
      have hn : ¬ ∀ b, softRestLabShape a z.1 b ≠ 0 := fun h =>
        h (Fin.last 2) ((Fin.snoc_last _ _).trans hl)
      rw [softRestSpin, ite_eq_right hn]
    simp only [hz]
    exact tendsto_const_nhds
  · let P := momentumAt ϑ z.1.1 z.2
    let q (a : ℝ) := softRestLabShape a z.1
    have hP : P ∈ futureCone := momentumAt_future ϑ z.1.1 z.2
    have hq : ContinuousAt q 0 := continuousAt_softRestSpinShape_zero z.1
    have hq₀ : ∀ b, q 0 b ≠ 0 := by
      have hpair := (massShell_boostedRestPair (1, 0) (by simp) z.1.2.2).1
      intro b
      refine Fin.lastCases ?_ (fun l => ?_) b
      · simpa only [q, softRestLabShape, Fin.snoc_last] using hl
      · simpa [q, softRestLabShape, nullVec] using hpair l
    have hregular : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ b, q a b ≠ 0 :=
      Filter.eventually_all.mpr fun b =>
        ((continuous_apply b).continuousAt.comp hq).eventually_ne (hq₀ b)
    have hc : ContinuousAt (fun a => fixedTotalSpinCoeff P (q a) i j) 0 := by
      unfold fixedTotalSpinCoeff
      refine tendsto_finsetProd _ fun l _ => ?_
      have hl : ContinuousAt (fun a => q a l) 0 := (continuous_apply l).continuousAt.comp hq
      exact (continuousAt_softRestSpinComponent hP (k := q 0 l) (hq₀ l) (i l) (j l)).comp_of_eq hl rfl
    rw [softRestSpin, ite_eq_left hq₀]
    refine hc.tendsto.congr' ?_
    filter_upwards [hregular] with a ha
    exact (ite_eq_left ha).symm

private theorem softRestSpin_component_smul {P : Four} (hP : P ∈ futureCone)
    {s : ℝ} (hs : 0 < s) (k : Space3) (i j : Component) :
    componentTransport (boostTo P) (s • k) i j = componentTransport (boostTo P) k i j := by
  change componentTransport (pairBoost P hP).L (s • k) i j =
    componentTransport (pairBoost P hP).L k i j
  rcases i with ⟨a,b⟩ | i <;> rcases j with ⟨d,e⟩ | j <;>
    simp only [componentTransport, screenTransport_lorentz_smul (pairBoost P hP) hs]

/-- The scaled last leg gives the same spin transport when the rest chart is regular. -/
theorem softRestSpin_eq (ϑ : Cutoff) {a : ℝ} (ha : 0 < a) (i j : Spins 3)
    (z : SoftRestBase × ℝ) (h : ∀ b, (softRestChart a z.1).2 b ≠ 0) :
    softRestSpin ϑ a i j z =
      fixedTotalSpinCoeff (momentumAt ϑ z.1.1 z.2) (softRestChart a z.1).2 i j := by
  have hhard (l : Fin 2) :
      softRestLabShape a z.1 l.castSucc = (softRestChart a z.1).2 l.castSucc := by
    fin_cases l <;> rfl
  have hlast : softRestLabShape a z.1 (Fin.last 2) = z.1.2.1 := rfl
  have hscaled : (softRestChart a z.1).2 (Fin.last 2) = a^5 • z.1.2.1 := rfl
  have hz : ∀ b, softRestLabShape a z.1 b ≠ 0 := by
    intro b
    refine Fin.lastCases ?_ (fun l => ?_) b
    · rw [hlast]
      intro h0
      exact h (Fin.last 2) (by rw [hscaled, h0, smul_zero])
    · rw [hhard]
      exact h l.castSucc
  let P := momentumAt ϑ z.1.1 z.2
  have hP : P ∈ futureCone := momentumAt_future ϑ z.1.1 z.2
  rw [softRestSpin, ite_eq_left hz]
  change fixedTotalSpinCoeff P (softRestLabShape a z.1) i j =
    fixedTotalSpinCoeff P (softRestChart a z.1).2 i j
  unfold fixedTotalSpinCoeff
  refine Finset.prod_congr rfl fun b _ => ?_
  refine Fin.lastCases ?_ (fun l => ?_) b
  · rw [hlast, hscaled]
    exact (softRestSpin_component_smul (P := P) (s := a^5) hP
      (pow_pos ha 5) z.1.2.1 (i (Fin.last 2)) (j (Fin.last 2))).symm
  · rw [hhard]

end QG.Scalar.Scattering
