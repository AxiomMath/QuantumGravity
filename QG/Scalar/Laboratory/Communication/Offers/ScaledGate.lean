import QG.Scalar.Laboratory.Communication.Offers.ScaledSpares
import QG.Scalar.Laboratory.Communication.Offers.StageParity
import QG.Recognition.Operators

/-! The actual separated gate actions, their bounded logarithms and
the clipped pilot generator all conjugate under the same dilation. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.ScaledGate

open ScalarModel Boson Recognition Canonical.Timing QG.Scalar.Laboratory
open ScalarModel.Lab (Ordinary Step Means clip)
open ScaledSpares
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private circleControl_finite from QG.Scalar.Laboratory.Dials.LabCirclePeriodic

variable {H : Hilbert}

/-- Conjugate a unitary on the same Hilbert space. -/
def carryUnitary (J V : Unitary H H) : Unitary H H :=
  (J.symm.trans V).trans J

theorem carryUnitary_at (J V : Unitary H H) (v : H.E) :
    carryUnitary J V (J v) = J (V v) := by
  change J (V (J.symm (J v))) = J (V v)
  rw [J.symm_apply_apply]

theorem carry_unitaryOp (J V : Unitary H H) : carry J (unitaryOp V) = unitaryOp (carryUnitary J V) := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨v, rfl⟩ := J.surjective v
  exact (carryAt J (unitaryOp V) v).trans (carryUnitary_at J V v).symm

private theorem carry_alg (J : Unitary H H) (K : Op H) :
    J.toContinuousLinearEquiv.conjContinuousAlgEquiv K = carry J K := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, carryApply]
  rfl

/-- Operator conjugation is continuous linear on the bounded generators. -/
def carryLinear (J : Unitary H H) : Op H →L[ℂ] Op H :=
  J.toContinuousLinearEquiv.conjContinuousAlgEquiv.toLinearMap.mkContinuous 1 fun K => by
    change ‖J.toContinuousLinearEquiv.conjContinuousAlgEquiv K‖ ≤ 1 * ‖K‖
    rw [carry_alg, one_mul]
    exact carryBound J K

theorem carryLinear_apply (J : Unitary H H) (K : Op H) :
    carryLinear J K = carry J K := carry_alg J K

private theorem carry_exp (J : Unitary H H) (K : Op H) :
    carry J (NormedSpace.exp K) = NormedSpace.exp (carry J K) := by
  simp only [NormedSpace.exp_eq_tsum (𝕂 := ℂ), ← carryLinear_apply]
  rw [(carryLinear J).map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) K)]
  apply tsum_congr
  intro n
  rw [map_smul]
  congr 1
  simpa only [carryLinear_apply, ← carry_alg] using
    map_pow J.toContinuousLinearEquiv.conjContinuousAlgEquiv K n

private theorem carry_smul (J : Unitary H H) (z : ℂ) (K : Op H) :
    carry J (z • K) = z • carry J K := by
  simp only [← carryLinear_apply, map_smul]

variable {c : Constants} {x : Realized c} {ι : Type}
  {w w' : Field x} {A : OscFrame w ι} {A' : OscFrame w' ι} {L : ℝ}

variable (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
  (hL : 0 < L) (hq : A'.q = dilate L ∘ A.q) (hp : A'.p = dilate L ∘ A.p)

local notation "Uₗ" => S.scaling L

theorem does_scaling (O : Ordinary A) (V : Unitary x.H x.H) {g : Step ι}
    (h : does O V g) : does (ordinary a S b hx hL hq hp O) (carryUnitary Uₗ V) g := by
  cases g with
  | transfer I K =>
    intro n v
    exact (carryUnitary_at Uₗ V (O.V n v)).trans (congrArg Uₗ (h n v))
  | detect B I K =>
    obtain ⟨U, rfl, hU⟩ := h
    refine ⟨fun s => carryUnitary Uₗ (U s), ?_, ?_⟩
    · apply LinearIsometryEquiv.ext
      intro v
      obtain ⟨v, rfl⟩ := (Uₗ).surjective v
      simp only [LinearIsometryEquiv.trans_apply, carryUnitary_at]
    · intro s n v
      change carryUnitary Uₗ (U s) (Uₗ (O.V n v)) =
        ScalarModel.Lab.pointer (ordinary a S b hx hL hq hp O) (B s) (I s) (K false s) n v
      rw [carryUnitary_at, hU s n v]
      unfold ScalarModel.Lab.pointer
      split_ifs
      · simp only [map_sum, map_smul]
        rfl
      · rfl
  | copy K =>
    intro n v
    exact (carryUnitary_at Uₗ V (O.V n v)).trans (congrArg Uₗ (h n v))

/-- The bounded logarithm retains the same norm bound and its vanishing
on the transported gate's fixed space. -/
theorem logGate_scaling (O : Ordinary A) {g : Step ι} {K : Op x.H}
    (h : logGate O g K) : logGate (ordinary a S b hx hL hq hp O) g (carry Uₗ K) := by
  obtain ⟨hSelf, hNorm, V, hDoes, hExp, hFix⟩ := h
  refine ⟨?_, (carryBound Uₗ K).trans hNorm, carryUnitary Uₗ V,
    does_scaling a S b hx hL hq hp O V hDoes, ?_, ?_⟩
  · apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    rw [← carryAdj, ContinuousLinearMap.isSelfAdjoint_iff'.mp hSelf]
  · rw [← carry_smul, ← carry_exp, hExp, carry_unitaryOp]
  · intro v hv
    obtain ⟨v, rfl⟩ := (Uₗ).surjective v
    rw [carryAt, hFix v ((Uₗ).injective ((carryUnitary_at Uₗ V v).symm.trans hv)), map_zero]

include a b hx hL in
/-- Positive dilation intertwines every bounded Borel function of the
original ordinary Stone generator, including the clipped momentum. -/
theorem bounded_freeΦ_scaling {f : Amp} (hf : Amplitude f) {p : ℝ → ℂ}
    (hpBorel : IsBoundedBorel p) :
    (w'.freeΦ (dilate L f)).bounded p = carry Uₗ ((w.freeΦ f).bounded p) := by
  have hLaw := Fields.stone_law (Fields.field_ordinary x a S b hx w hf)
    (Fields.field_ordinary x a S b hx w' (dilate_valid hL hf)) Uₗ (fun t v => by
      change S.displacement (t • dilate L f) (Uₗ v) = Uₗ (S.displacement (t • f) v)
      rw [S.scaling_displacement hL (Fields.line_valid hf t)]
      congr 1
      exact congrArg S.displacement (dilate_smul_amp L (t : ℂ) f).symm)
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨v, rfl⟩ := (Uₗ).surjective v
  rw [carryAt]
  exact transferBounded hLaw hpBorel v

variable [Fintype ι]

include a b hx hL hp in
/-- The gate and weighted pilot sums in the signed circle generator
are conjugated together, with the original rate and mean functions. -/
theorem generator_scaling {g : List (Step ι)} (K : Fin g.length → Op x.H)
    (rate : Fin g.length → ℝ → ℝ) (y : Means ι) {p : ℝ → ℝ} (hClip : clip p) (u : ℝ) :
    (∑ i, rate i u • carry Uₗ (K i)) +
      ∑ i, deriv (y i) u • (w'.freeΦ (A'.p i)).bounded (fun z => (p z : ℂ)) =
    carry Uₗ ((∑ i, rate i u • K i) +
      ∑ i, deriv (y i) u • (w.freeΦ (A.p i)).bounded (fun z => (p z : ℂ))) := by
  have hCont := Complex.continuous_ofReal.comp (hClip.2.2.1 0).continuous
  have hCompact : HasCompactSupport (fun z => (p z : ℂ)) := by
    refine hClip.2.1.mono ?_
    intro z hz hz₀
    exact hz (by simp only [hz₀, Complex.ofReal_zero])
  obtain ⟨M, hM⟩ := hCompact.exists_bound_of_continuous hCont
  have hBound : IsBoundedBorel (fun z => (p z : ℂ)) := ⟨hCont.measurable, M, hM⟩
  have hField (i : ι) : (w'.freeΦ (A'.p i)).bounded (fun z => (p z : ℂ)) =
      carry Uₗ ((w.freeΦ (A.p i)).bounded (fun z => (p z : ℂ))) := by
    rw [hp]
    exact bounded_freeΦ_scaling a S b hx hL (A.skew.1 i).2 hBound
  simp only [hField, ← carryLinear_apply, map_add, map_sum, ← Complex.coe_smul, map_smul]

/-- The period-16 continuation used by the signed circle retains the
same conjugation at every date. -/
theorem circleControl_carry (J : Unitary H H) (K : ℝ → Op H) (u : ℝ) :
    circleControl (fun t => carry J (K t)) u = carry J (circleControl K u) := by
  rw [circleControl_finite (u := u) _ ⟨by linarith, by linarith⟩,
    circleControl_finite (u := u) _ ⟨by linarith, by linarith⟩]
  simp only [← carryLinear_apply, map_sum, ← Complex.coe_smul, map_smul]

end QG.Scalar.Measurements.Laboratory.ScaledGate
