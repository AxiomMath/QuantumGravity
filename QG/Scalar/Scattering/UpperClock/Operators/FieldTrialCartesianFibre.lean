import QG.Scalar.Scattering.UpperClock.TrialRows.FieldFibreOperator
import QG.Scalar.Scattering.Transport.FieldJointFibrePhase
import QG.Scalar.Scattering.Products.FieldSpatialTransport
import QG.Scalar.Scattering.Transport.FieldRadialAction
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialActiveSpin

/-! The actual spatial row in Lebesgue coordinates at the original
spectator labels and the conserved physical changed-leg total. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellFrame

open private spectatorIncoming spectatorOutgoing spectatorIncoming_preserving spectatorOutgoing_preserving
  spectatorCoefficient spectatorCoefficient_measurable spectatorCoefficient_bound
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow
open private trialSpectatorChart from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow
open private trialIncomingChart trialIncomingChart_preserving spatialTrialRowPrice_nonneg
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianRow

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
  {a b d : ℕ} (w : S → Shell d) (hw : Measurable w)

private def trialFieldMomentum (a : ℕ) (z : S × Shell (a+2)) : Shell (a+2+d) :=
  Fin.append z.2 (w z.1)

include hw in
private theorem trialFieldMomentum_measurable (a : ℕ) : Measurable (trialFieldMomentum w a) :=
  (fin_append_volume_preserving (V := Space3) (a+2) d).measurable.comp
    (measurable_snd.prodMk (hw.comp measurable_fst))

local notation "I" => spectatorIncoming c (S := S) (n := a)
local notation "O" => spectatorOutgoing c (S := S) (m := b+1)
local notation "σ" => τ.prod (trialSpatialMeasure c)
local notation "μ" => Measure.prod (volume : Measure (Shell a)) (volume : Measure Space3)
local notation "νo" => (volume : Measure (Shell (b+1)))
local notation "qi" => trialFieldMomentum w a
local notation "qo" => trialFieldMomentum w b

private theorem trialFieldSpatial_ac
    (π : SignedPhasePartition (a+2+d))
    (h : ∀ u : Shell d, (volume : Measure (Shell (a+2))).map (fun v =>
      ((total v).2, signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • v) u))) ≪
      (volume : Measure Space3).prod (volume : Measure ℝ))
    (k : Shell d) :
    ((trialSpatialMeasure c).prod μ).map (fun z =>
      (z.1, signedPhaseEnergy c π (Fin.append ((trialIncomingChart c a) z) k))) ≪
      (trialSpatialMeasure c).prod (volume : Measure ℝ) := by
  let F (v : Shell (a+2)) : Space3 × ℝ :=
    ((total v).2, signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • v) k))
  have hF : Measurable F := by
    apply Measurable.prodMk
    · unfold total nullVec
      fun_prop
    · exact (signedPhaseEnergy_continuous c π).measurable.comp
        ((fin_append_volume_preserving (V := Space3) (a+2) d).measurable.comp
          ((measurable_const_smul _).prodMk measurable_const))
  have hScale := quasiMeasurePreserving_smul (volume : Measure (Shell (a+2))) c.quantum.ne'
  have hmap : (fun z : Space3 × (Shell a × Space3) =>
      (z.1, signedPhaseEnergy c π (Fin.append ((trialIncomingChart c a) z) k))) =
      F ∘ (c.hbar • ·) ∘ (trialIncomingChart c a) := by
    funext z
    simp only [Function.comp_apply, F]
    rw [inv_smul_smul₀ c.quantum.ne']
    exact Prod.ext (total_atSpatial c z.1 (Fin.snoc z.2.1 z.2.2)).symm rfl
  rw [hmap, ← Measure.map_map hF (hScale.measurable.comp (trialIncomingChart c a).measurable),
    ← Measure.map_map hScale.measurable (trialIncomingChart c a).measurable,
    (trialIncomingChart_preserving c a).map_eq]
  have h' := (hScale.absolutelyContinuous.map hF).trans (h k)
  have hs : (volume : Measure Space3) ≪ trialSpatialMeasure c := by
    unfold trialSpatialMeasure
    intro A hA
    rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hA
    exact hA.resolve_left (ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos c.quantum _))))
  exact h'.trans (hs.prod AbsolutelyContinuous.rfl)

variable {R C : ℝ} {E : S → ℝ} {K : Shell (b+2) × Shell (a+2) → ℂ}
  (hE : Measurable E) (hR : 0 ≤ R) (hmK : Measurable K) (hC : ∀ z, ‖K z‖ ≤ C)
  (hK : ∀ {z}, K z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

include hR hmK hC hK in
omit [SFinite τ] in
private theorem trialFieldFibreBound :
    FieldFibreBound σ μ νo (spectatorCoefficient c (S := S) K) :=
  ⟨spectatorCoefficient_measurable c hmK, spatialTrialRowPrice (b+1) a R C,
    spatialTrialRowPrice_nonneg (b+1) a R C, spectatorCoefficient_bound c τ hR hmK hC hK⟩

include hE in
private theorem trialFieldZero_chart (u : Lp ℂ 2 (τ.prod (volume : Measure (Shell (a+2))))) :
    Lp.compMeasurePreserving O (spectatorOutgoing_preserving c τ)
      (spatialTrialSpectatorRow c τ hE hR hmK hC hK 0 u) =
      (trialFieldFibreBound c τ hR hmK hC hK).operator
        (Lp.compMeasurePreserving I (spectatorIncoming_preserving c τ) u) := by
  let U := Lp.compMeasurePreserving I (spectatorIncoming_preserving c τ) u
  have hi := (quasiMeasurePreserving_fst (ν := νo)).ae
    (ae_ae_of_ae_prod (Lp.coeFn_compMeasurePreserving u (spectatorIncoming_preserving c τ)))
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving
    (spatialTrialSpectatorRow c τ hE hR hmK hC hK 0 u) (spectatorOutgoing_preserving c τ),
    spatialTrialSpectatorRow_ae_eq c τ hE hR hmK hC hK 0 u,
    (trialFieldFibreBound c τ hR hmK hC hK).operator_ae U, hi] with y hc hr ho hy
  rw [hc, ho]
  change spatialTrialSpectatorRow c τ hE hR hmK hC hK 0 u
    (y.1.1, atSpatial c y.1.2 y.2) = _
  rw [hr]
  apply integral_congr_ae
  filter_upwards [hy] with z hz
  rw [show U (y.1,z) = u (I (y.1,z)) from hz]
  change cis (-(0 * _)) * (K (_, _) * u _) = K (_, _) * u _
  simp only [zero_mul, neg_zero, cis, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  rfl

private theorem trialFieldPacket_reindex {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μx : Measure X} {μ' : Measure Y} {P : X → Y} (hP : MeasurePreserving P μx μ')
    {k : ℕ} {q : Y → Shell k} (hq : Measurable q)
    (π : SignedPhasePartition k) (t : ℝ) (u : Lp ℂ 2 μ') :
    Lp.compMeasurePreserving P hP (fieldPacketPhase μ' c hq π t u) =
      fieldPacketPhase μx c (hq.comp hP.measurable) π t (Lp.compMeasurePreserving P hP u) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (fieldPacketPhase μ' c hq π t u) hP,
    hP.quasiMeasurePreserving.ae (fieldPacketPhase_ae μ' c hq π t u),
    Lp.coeFn_compMeasurePreserving u hP, fieldPacketPhase_ae μx c (hq.comp hP.measurable) π t
      (Lp.compMeasurePreserving P hP u)] with z h₁ h₂ h₃ h₄
  rw [h₁, Function.comp_apply, h₂, h₄, h₃]
  rfl


include hw hE hR hmK hC hK in
private theorem trialFieldRow_decay
    (π : SignedPhasePartition (a+2+d))
    (h : ∀ k : Shell d, (volume : Measure (Shell (a+2))).map (fun v =>
      ((total v).2, signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • v) k))) ≪
      (volume : Measure Space3).prod (volume : Measure ℝ))
    (u : Lp ℂ 2 (τ.prod (volume : Measure (Shell (a+2))))) :
    Tendsto (fun t => spatialTrialSpectatorRow c τ hE hR hmK hC hK 0
      (fieldPacketPhase _ c (trialFieldMomentum_measurable w hw a) π t u))
      (cocompact ℝ) (𝓝 0) := by
  let q := (trialFieldMomentum w a) ∘ I
  have hq : Measurable q :=
    (trialFieldMomentum_measurable w hw a).comp (spectatorIncoming_preserving c τ).measurable
  let en := signedPhaseEnergy c π ∘ q
  have hen : Measurable en := (signedPhaseEnergy_continuous c π).measurable.comp hq
  have hphase : ∀ᵐ z ∂σ, (μ).map (fun a => en (z,a)) ≪ (volume : Measure ℝ) := by
    have hh := fieldJointFibrePhase_ac τ (trialSpatialMeasure c) μ
      (Ω := Set.univ) MeasurableSet.univ hen (fun s => by
        rw [Measure.restrict_univ]
        exact trialFieldSpatial_ac c π h (w s))
    simpa only [Set.mem_univ, Set.ofPred_true, Measure.restrict_univ] using hh
  let A := trialFieldFibreBound c τ hR hmK hC hK
  let J := Lp.compMeasurePreservingₗᵢ ℂ O (spectatorOutgoing_preserving c τ) (E := ℂ) (p := 2)
  let U := Lp.compMeasurePreserving I (spectatorIncoming_preserving c τ) u
  have hd : Tendsto (fun t => A.operator (fieldPacketPhase _ c hq π t U))
      (cocompact ℝ) (𝓝 0) :=
    A.decay c (Ω := Set.univ) MeasurableSet.univ hen
      (by simpa only [Set.mem_univ, Set.ofPred_true, Measure.restrict_univ] using hphase)
      (fun _ _ _ _ => Set.mem_univ _) U
  have hj (t : ℝ) : J (spatialTrialSpectatorRow c τ hE hR hmK hC hK 0
      (fieldPacketPhase _ c (trialFieldMomentum_measurable w hw a) π t u)) =
      A.operator (fieldPacketPhase _ c hq π t U) := by
    change Lp.compMeasurePreserving O (spectatorOutgoing_preserving c τ) _ = _
    rw [trialFieldZero_chart c τ hE hR hmK hC hK, trialFieldPacket_reindex c]
  have hnorm := hd.norm
  simp only [norm_zero] at hnorm
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine hnorm.congr fun t => ?_
  rw [← hj, J.norm_map]

include hw hE hR hmK hC hK in
private theorem trialFieldRow_transport
    (π : SignedPhasePartition (a+2+d)) (ρ : SignedPhasePartition (b+2+d))
    (h : ∀ u : Shell (a+2), ∀ v : Shell (b+2), ∀ k : Shell d,
      (total u).2 = (total v).2 →
      signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • u) k) =
        signedPhaseEnergy c ρ (Fin.append (c.hbar⁻¹ • v) k))
    (t : ℝ) (u : Lp ℂ 2 (τ.prod (volume : Measure (Shell (a+2))))) :
    spatialTrialSpectatorRow c τ hE hR hmK hC hK 0
        (fieldPacketPhase _ c (trialFieldMomentum_measurable w hw a) π t u) =
      fieldPacketPhase _ c (trialFieldMomentum_measurable w hw b) ρ t
        (spatialTrialSpectatorRow c τ hE hR hmK hC hK 0 u) := by
  let J := Lp.compMeasurePreservingₗᵢ ℂ O (spectatorOutgoing_preserving c τ) (E := ℂ) (p := 2)
  apply J.injective
  change Lp.compMeasurePreserving O (spectatorOutgoing_preserving c τ) _ =
    Lp.compMeasurePreserving O (spectatorOutgoing_preserving c τ) _
  rw [trialFieldZero_chart c τ hE hR hmK hC hK, trialFieldPacket_reindex c,
    trialFieldPacket_reindex c, trialFieldZero_chart c τ hE hR hmK hC hK]
  let A := trialFieldFibreBound c τ hR hmK hC hK
  let U := Lp.compMeasurePreserving I (spectatorIncoming_preserving c τ) u
  have hi := (trialFieldMomentum_measurable w hw a).comp (spectatorIncoming_preserving c τ).measurable
  have ho := (trialFieldMomentum_measurable w hw b).comp (spectatorOutgoing_preserving c τ).measurable
  let Vi := fieldPacketPhase (Measure.prod σ μ) c hi π t U
  let Vo := fieldPacketPhase (Measure.prod σ νo) c ho ρ t (A.operator U)
  have hae := (quasiMeasurePreserving_fst (ν := νo)).ae
    (ae_ae_of_ae_prod (fieldPacketPhase_ae _ c hi π t U))
  change A.operator Vi = Vo
  apply Lp.ext
  filter_upwards [A.operator_ae Vi, A.operator_ae U,
    fieldPacketPhase_ae _ c ho ρ t (A.operator U), hae] with y h₁ h₂ h₃ h₄
  change A.operator Vi y = Vo y
  rw [h₁, h₃, h₂, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h₄] with z hz
  have hE' : signedPhaseEnergy c π (qi (I (y.1,z))) = signedPhaseEnergy c ρ (qo (O y)) := by
    have hp := h (c.hbar • atSpatial c y.1.2 (Fin.snoc z.1 z.2))
      (c.hbar • atSpatial c y.1.2 y.2) (w y.1.1) (by rw [total_atSpatial, total_atSpatial])
    change signedPhaseEnergy c π (Fin.append (atSpatial c y.1.2 (Fin.snoc z.1 z.2)) (w y.1.1)) =
      signedPhaseEnergy c ρ (Fin.append (atSpatial c y.1.2 y.2) (w y.1.1))
    simpa only [inv_smul_smul₀ c.quantum.ne'] using hp
  rw [hz]
  change _ * (signedPhaseFactor c π t (qi (I (y.1,z))) * _) =
    signedPhaseFactor c ρ t (qo (O y)) * (_ * _)
  unfold signedPhaseFactor
  rw [hE', mul_left_comm]


private theorem trialFieldSpatialTransport (c : Constants) {a b d : ℕ}
    {π : SignedPhasePartition (a+2+d)} (hp : FieldMany π) :
    (∀ w : Shell d, (volume : Measure (Shell (a+2))).map (fun u =>
      ((total u).2, signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • u) w))) ≪
        (volume : Measure Space3).prod (volume : Measure ℝ)) ∨
    ∃ ρ : SignedPhasePartition (b+2+d), FieldMany ρ ∧
      ∀ (u : Shell (a+2)) (v : Shell (b+2)) (w : Shell d), (total u).2 = (total v).2 →
        signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • u) w) =
          signedPhaseEnergy c ρ (Fin.append (c.hbar⁻¹ • v) w) := by
  revert π
  rw [Nat.add_comm a 2, Nat.add_comm b 2]
  exact @fieldSpatialTransport c a b d

include hw hE hR hmK hC hK in
/-- With the original Lebesgue measures and spectator labels, the scalar
zero-date row either disperses or transports a positive split partition. -/
theorem trialFieldScalarRow
    {π : SignedPhasePartition (a+2+d)} (hp : FieldMany π)
    (u : Lp ℂ 2 (τ.prod (volume : Measure (Shell (a+2))))) :
    let A := spatialTrialSpectatorRow c τ hE hR hmK hC hK 0
    Tendsto (fun t => A (fieldPacketPhase _ c (trialFieldMomentum_measurable w hw a) π t u))
      (cocompact ℝ) (𝓝 0) ∨
    ∃ ρ : SignedPhasePartition (b+2+d), FieldMany ρ ∧
      ∀ t, A (fieldPacketPhase _ c (trialFieldMomentum_measurable w hw a) π t u) =
        fieldPacketPhase _ c (trialFieldMomentum_measurable w hw b) ρ t (A u) := by
  intro A
  rcases trialFieldSpatialTransport c (b := b) hp with hv | ⟨ρ,hρ,he⟩
  · exact Or.inl (trialFieldRow_decay c τ w hw hE hR hmK hC hK π hv u)
  · exact Or.inr ⟨ρ,hρ,fun t => trialFieldRow_transport c τ w hw hE hR hmK hC hK π ρ he t u⟩

end QG.Scalar.Scattering
