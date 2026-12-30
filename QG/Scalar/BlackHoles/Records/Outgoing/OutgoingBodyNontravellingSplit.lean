import QG.Scalar.BlackHoles.Records.Outgoing.OutgoingBodyTravellingMoment
import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection
import QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy
import QG.Scalar.Fields.Operators.SpectralUnion

/-! The physical nontravelling energy event acts only on the body side of
the actual ordinary split. The right-factor vacuum embedding mounts
every compact coefficient supported away from the travelling modes. -/

noncomputable section

open Filter MeasureTheory Set QG.Spectral
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven Recognition Witness Boson
open QG.Canonical.BH.Driven QG.Scalar.Fields
open private wave_commute from QG.Scalar.Fields.Operators.SpectralUnion

variable {c : Constants} {x : Realized c} {R : ℝ}

private def bodySectors (x : Realized c) : Sectors x.H :=
  QG.Scalar.Binding.RowTableSpectrum.sectors x

private theorem bodySectors_expVec {g : Amp} (hg : Amplitude g) :
    (bodySectors x).expVec g = x.F.expVec g := by
  apply (bodySectors x).ext
  intro n
  exact ((bodySectors x).exponential hg n).trans (x.F.exponential g hg n).symm

private theorem physical_body_displacement {g : Amp} (hg : Amplitude g) :
    unitaryOp ((bodySectors x).displacement g) = unitaryOp (x.F.D g) := by
  apply onTotal (bodySectors x).total
  intro f
  change (bodySectors x).displacement g ((bodySectors x).expVec f) =
    x.F.D g ((bodySectors x).expVec f)
  rw [(bodySectors x).ordinary hg f.property, bodySectors_expVec (amplitude_add hg f.property),
    bodySectors_expVec f.property, x.F.ordinary g f hg f.property]
  rfl

/-- Momentum set of the travelling factor of the ordinary split. -/
def outgoingTravellingModes (c : Constants) (R : ℝ) : Set Space3 :=
  {k | outerBand R (frequency c k)}

private theorem outgoingTravellingModes_measurable (c : Constants) (R : ℝ) :
    MeasurableSet (outgoingTravellingModes c R) := by
  apply (show Measurable (frequency c) by unfold frequency; fun_prop) measurableSet_Icc

private def bodyWeight (c : Constants) (R : ℝ) (k : Space3) : ℝ :=
  if k ∈ outgoingTravellingModes c R then 0 else frequency c k

private theorem bodyWeight_measurable (c : Constants) (R : ℝ) : Measurable (bodyWeight c R) := by
  exact measurable_const.ite (outgoingTravellingModes_measurable c R)
    (by unfold frequency; fun_prop)

private def bodyObservable (c : Constants) (R : ℝ) : ShellObservable ℝ :=
  sharpAdditiveObservable (bodyWeight c R) (bodyWeight_measurable c R)

/-- The sum of all nontravelling frequencies, measured on the original field. -/
def outgoingBodyFrequency (x : Realized c) (R : ℝ) : Spectrum x.H :=
  (bodyObservable c R).spectral (bodySectors x)

private theorem bodyEvent_commutes_weyl {U : Set ℝ} (hU : MeasurableSet U) {g : Amp}
    (hg : Amplitude g) (hs : ∀ᵐ k ∂volume, k ∉ outgoingTravellingModes c R → g k = 0) :
    Commute (unitaryOp (x.F.D g)) ((outgoingBodyFrequency x R).P U) := by
  rw [← physical_body_displacement (x := x) hg, ← boundedInd _ hU]
  apply wave_commute _ _ _ (indBB hU)
  intro t
  apply ContinuousLinearMap.ext
  intro v
  have hz : ∀ᵐ k ∂volume, bodyWeight c R k ≠ 0 → g k = 0 := by
    filter_upwards [hs] with k hk hn
    exact hk (fun hm => hn (ite_eq_left hm))
  exact (sharpAdditiveObservable_displacement_wait (bodySectors x)
    (bodyWeight_measurable c R) t hg hz v).symm

/-- A nontravelling spectral event commutes with the complete left algebra
of the actual split, including every coherent old-register operator. -/
theorem outgoingBodyFrequency_commutes_left (T : Sides x R) (A : Op T.O)
    {U : Set ℝ} (hU : MeasurableSet U) :
    Commute ((outgoingBodyFrequency x R).P U) (T.divide.left.pull A) := by
  let G : ScalarModel.Algebra x.H := {D | ∃ g : Amp, Amplitude g ∧
    (∀ᵐ k ∂volume, (outerBand R (frequency c k) ↔ true = true) ∨ g k = 0) ∧
    D = unitaryOp (x.F.D g)}
  let P := (outgoingBodyFrequency x R).P U
  have hG : ∀ D ∈ G, Commute P D := by
    rintro D ⟨g, hg, hs, rfl⟩
    apply Commute.symm
    apply bodyEvent_commutes_weyl hU hg
    filter_upwards [hs] with k hk hn
    exact hk.resolve_left (fun hB => hn (hB.mpr rfl))
  have hP : P ∈ commutant (G ∪ (fun D => ContinuousLinearMap.adjoint D) '' G) := by
    rintro D (hD | ⟨E,hE,rfl⟩)
    · exact hG D hD
    · have he := congrArg star (hG E hE).eq
      have hp : star P = P := ((outgoingBodyFrequency x R).symm U hU).star_eq
      rw [star_mul, star_mul, hp] at he
      exact he.symm
  have hA : T.divide.left.pull A ∈ generated G := by
    have he := T.ordinary.1
    change range T.divide.left.pull = generated G at he
    rw [← he]
    exact mem_range_self A
  exact (hA P hP).symm

/-- A nontravelling event vanishing on one body mounted with the old vacuum
vanishes on that body paired with an arbitrary old vector. -/
theorem outgoingBodyFrequency_zero_on_pair (T : Sides x R) {old : T.O.E}
    (hold : ‖old‖ = 1) (u : T.O.E) (b : T.Z.E)
    {U : Set ℝ} (hU : MeasurableSet U)
    (hb : (outgoingBodyFrequency x R).P U (T.divide.pair old b) = 0) :
    (outgoingBodyFrequency x R).P U (T.divide.pair u b) = 0 := by
  let A := ScalarModel.outer u old
  have hA : A old = u := by
    change ⟪old,old⟫_ℂ • u = u
    simp [inner_self_eq_norm_sq_to_K, hold]
  have he := DFunLike.congr_fun (outgoingBodyFrequency_commutes_left T A hU).eq
    (T.divide.pair old b)
  change (outgoingBodyFrequency x R).P U (T.divide.left.pull A (T.divide.pair old b)) =
    T.divide.left.pull A ((outgoingBodyFrequency x R).P U (T.divide.pair old b)) at he
  rwa [T.divide.first, hA, hb, map_zero] at he

theorem outgoingBodyFrequency_zero_iff_shell {v : x.H.E} {cap : ℝ} :
    (outgoingBodyFrequency x R).P (Ioi cap) v = 0 ↔
      ∀ n, ∀ᵐ k : Shell n ∂volume, x.F.wave n v k ≠ 0 →
        (∑ l, if outerBand R (frequency c (k l)) then 0 else frequency c (k l)) ≤ cap := by
  let S := bodySectors x
  let P := (outgoingBodyFrequency x R).P (Ioi cap)
  have hzero (n : ℕ) : S.wave n 0 =ᵐ[volume] 0 := by
    simpa only [zero_smul] using S.wave_smul n 0 v
  have hevent (n : ℕ) := (bodyObservable c R).spectral_event S (Ioi cap) measurableSet_Ioi n v
  change P v = 0 ↔ _
  constructor
  · intro hv n
    have h := hevent n
    change S.wave n (P v) =ᵐ[volume] _ at h
    rw [hv] at h
    filter_upwards [h, hzero n] with k hk hz hn
    by_contra! hgt
    have hm : (bodyObservable c R).value n k ∈ Ioi cap := hgt
    rw [ite_eq_left hm, hz] at hk
    exact hn hk.symm
  · intro hv
    apply S.ext
    intro n
    filter_upwards [hevent n, hzero n, hv n] with k he hz hk
    change S.wave n (P v) k = _ at he
    rw [he, hz]
    by_cases hm : (bodyObservable c R).value n k ∈ Ioi cap
    · exact (ite_eq_left hm).trans (by
        by_contra hn
        exact (not_le_of_gt hm) (hk hn))
    · exact ite_eq_right hm

/-- The isometric placement of the body factor at a unit old vacuum. -/
def outgoingBodyVacuumMount (T : Sides x R) (old : T.O.E) (hold : ‖old‖ = 1) : Iso T.Z x.H where
  toLinearMap := (pairWith (swapLegs T.divide) old).toLinearMap
  norm_map' b := by
    change ‖T.divide.pair old b‖ = ‖b‖
    rw [pairNorm, hold, one_mul]

theorem outgoingBodyVacuumMount_apply (T : Sides x R) (old : T.O.E) (hold : ‖old‖ = 1)
    (b : T.Z.E) : outgoingBodyVacuumMount T old hold b = T.divide.pair old b := rfl

/-- Every Fock vector supported off the travelling band can be mounted on
the very same body factor, with the same norm and physical wave. -/
theorem mem_range_outgoingBodyVacuumMount (T : Sides x R) {old : T.O.E} (hold : ‖old‖ = 1)
    {blank : T.Z.E} (hblank : T.divide.pair old blank = x.o)
    {v : x.H.E} (hv : v ∈ sharpOffBand (bodySectors x) (outgoingTravellingModes c R)) :
    v ∈ range (outgoingBodyVacuumMount T old hold) := by
  let J := outgoingBodyVacuumMount T old hold
  change v ∈ (J.toLinearMap.range : Set x.H.E)
  have hclosed : IsClosed (J.toLinearMap.range : Set x.H.E) := J.isometry.isClosedEmbedding.isClosed_range
  apply Submodule.topologicalClosure_minimal _ _ hclosed hv
  apply Submodule.span_le.mpr
  rintro w ⟨g, hg, hs, rfl⟩
  let D := unitaryOp (x.F.D g)
  have hD : D ∈ range T.divide.right.pull := by
    rw [T.ordinary.2]
    let G : ScalarModel.Algebra x.H := {D | ∃ g : Amp, Amplitude g ∧
      (∀ᵐ k ∂volume, (outerBand R (frequency c k) ↔ false = true) ∨ g k = 0) ∧
      D = unitaryOp (x.F.D g)}
    have hgen : D ∈ G := by
      refine ⟨g, hg, ?_, rfl⟩
      filter_upwards [hs] with k hk
      by_cases hm : outerBand R (frequency c k)
      · exact Or.inr (hk hm)
      · exact Or.inl (by simp [hm])
    show D ∈ generated G
    exact fun A hA => (hA D (Or.inl hgen)).symm
  obtain ⟨W, hW⟩ := hD
  have hp : D x.o ∈ J.toLinearMap.range := by
    refine ⟨W blank, ?_⟩
    change T.divide.pair old (W blank) = D x.o
    rw [← T.divide.second, hW, hblank]
  have hphase : D x.o = Complex.exp (-pairAmp g g / 2) • (bodySectors x).expVec g := by
    dsimp only [D]
    rw [← physical_body_displacement (x := x) hg, show x.o = x.F.o from x.Q.vacuum]
    change (bodySectors x).displacement g (x.F.expVec 0) = _
    rw [← bodySectors_expVec (x := x) zero_amplitude]
    exact (bodySectors x).displacement_vac hg
  rw [hphase] at hp
  exact (J.toLinearMap.range.smul_mem_iff (Complex.exp_ne_zero _)).mp hp

theorem outgoingBodyVacuumMount_of_offBand_wave (T : Sides x R) {old : T.O.E} (hold : ‖old‖ = 1)
    {blank : T.Z.E} (hblank : T.divide.pair old blank = x.o)
    {v : x.H.E} (hv : ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
      ∀ l, ¬ outerBand R (frequency c (k l))) : v ∈ range (outgoingBodyVacuumMount T old hold) :=
  mem_range_outgoingBodyVacuumMount T hold hblank
    (sharpOffBand_mem_of_wave (bodySectors x) (outgoingTravellingModes_measurable c R) hv)

section OnRun

variable {field : ScalarModel.Field x} {j : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f j F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε C δ : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

/-- The actual mounted body tested with the old vacuum supplies the
ordinary power for every coherent load. The old factor remains uncapped. -/
theorem installedBody_ordinary_power_of_vacuumBodyBudget
    (V : Run Q r) (q ρ a : ℝ) (u : Q.load.H.E) {cap : ℝ} (ha : 0 ≤ a) (hcap : 0 ≤ cap)
    (hbody : ∀ w : (Dits Q.load.rem).E,
      (outgoingBodyFrequency x R).P (Ioi cap)
        (Q.load.frame.divide.pair V.commands.row.oldVacuum (V.commands.row.bodyAt q ρ w)) = 0) :
    ∃ y, Graph (x.F.energy.power a) (x.J.symm (V.commands.row.leaving q ρ u)) y ∧
      ‖y‖ ≤ ((1 + c.mass * cap + c.mass) ^ a * (1 + 2 * R ^ (3 / 2 : ℝ)) ^ a) * ‖u‖ := by
  apply installedBody_ordinary_power_of_bodyBudget V q ρ a u ha hcap
  apply outgoingBodyFrequency_zero_iff_shell.mp
  let P := (outgoingBodyFrequency x R).P (Ioi cap)
  let L := x.J.symm.toLinearIsometry.comp (V.commands.row.leaving q ρ)
  have hL : P.comp L.toContinuousLinearMap = 0 := by
    apply onTotal (pairTotal Q.load.split)
    rintro ⟨s,t⟩
    change P (x.J.symm (V.commands.row.leaving q ρ (Q.load.split.pair s t))) = 0
    rw [V.commands.row.leavingAction, x.J.symm_apply_apply]
    exact outgoingBodyFrequency_zero_on_pair Q.load.frame V.commands.row.vacuum.1 _ _
      measurableSet_Ioi (hbody t)
  exact DFunLike.congr_fun hL u

end OnRun

end QG.Scalar.Records
