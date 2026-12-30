import QG.Scalar.Scattering.LateTime.Groups.LateInsertDifference
import QG.Scalar.Scattering.LateTime.Waves.LateTrialMiss
import QG.Scalar.Scattering.Clustering.FastConversionPhysical
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftInstalled

/-! First variation of the physical two-date lower product on hard families. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel Canonical RadialGroup

open private skewExponential_deriv_zero from QG.Scalar.Scattering.Shifts.HardShiftGatedFlow
open private delay_free_adjoint from QG.Scalar.Scattering.Delay.DelayQuarticFree

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B : ℝ}

private theorem late_flow_product (X J : Flow x) {u y z : x.H.E}
    (hy : HasDerivAt (fun q => X.run q u) y 0)
    (hz : HasDerivAt (fun q => J.run q u) z 0) :
    HasDerivAt (fun q => X.run q (J.run q u)) (z + y) 0 := by
  let G : BoundedInteraction.Group x.H := ⟨X.run, fun a b v => (X.group a b v).symm, X.continuous⟩
  have ht : Tendsto (fun q : ℝ => q) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hmove : Tendsto (fun q => X.run q (slope (fun r => J.run r u) 0 q))
      (𝓝[≠] 0) (𝓝 z) := by
    simpa only [G, Function.comp_def, X.zero] using
      (G.continuous_joint.tendsto (0,z)).comp
        (ht.prodMk_nhds (hasDerivAt_iff_tendsto_slope.mp hz))
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (hmove.add (hasDerivAt_iff_tendsto_slope.mp hy)).congr' (Eventually.of_forall fun q => ?_)
  have hsmul (k : ℝ) (w : x.H.E) : X.run q (k • w) = k • X.run q w :=
    ((unitaryOp (X.run q)).restrictScalars ℝ).map_smul k w
  simp only [slope_def_module, hsmul, map_sub, J.zero, X.zero, ← smul_add, sub_add_sub_cancel]

/-- Vary the two lower flow parameters together at one free date. -/
def lateLowerPath (L : LowerClock.Data p A ϑ d B) (t q : ℝ) (u : x.H.E) :=
  x.F.free (-t) (L.insert.run q (L.shift.run q (x.F.free t u)))

theorem lateLowerPath_one (L : LowerClock.Data p A ϑ d B) (t : ℝ) (u : x.H.E) :
    lateLowerPath L t 1 u = datedLower L t u := by
  simp only [lateLowerPath, datedLower, mul_apply_eq_comp,
    delayFreeConjugate_apply, delay_free_cancel]
  rfl

private theorem lateLowerPath_zero (L : LowerClock.Data p A ϑ d B) (t : ℝ) (u : x.H.E) :
    lateLowerPath L t 0 u = u := by
  rw [lateLowerPath, L.shift.zero, L.insert.zero]
  simpa only [neg_neg] using delay_free_cancel x (-t) u

theorem late_shift_derivative (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (w : x.H.E) : HasDerivAt (fun q => L.shift.run q w)
      (hardShiftGatedSkew L.shifts.small.1 hp.half w) 0 := by
  rw [Fields.rareReturn_hardShift_flow_eq_of_data L L.shifts.small.1 hp.half hp.shifts]
  simp only [hardShiftGatedFlow_apply]
  exact skewExponential_deriv_zero _ w

private theorem lateLowerPath_derivative (L : LowerClock.Data p A ϑ d B)
    (hp : LowerClockPrescription L) (t : ℝ) (u v y : x.H.E)
    (hy : HasDerivAt (fun q => L.insert.run q (x.F.free t u)) y 0)
    (hu : (hardShiftGatedRaising L.shifts.small.1 hp.half).adjoint (x.F.free t u) = 0)
    (hv : (hardShiftGatedRaising L.shifts.small.1 hp.half).adjoint (x.F.free t v) = 0) :
    ∃ z, HasDerivAt (fun q => lateLowerPath L t q u) z 0 ∧
      ⟪v,z⟫_ℂ = ⟪x.F.free t v,y⟫_ℂ := by
  let R := hardShiftGatedRaising (x := x) L.shifts.small.1 hp.half
  let J := hardShiftGatedSkew (x := x) L.shifts.small.1 hp.half
  have h := late_flow_product L.insert L.shift hy (late_shift_derivative L hp _)
  refine ⟨x.F.free (-t) (J (x.F.free t u) + y),
    ((x.F.free (-t)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h, ?_⟩
  rw [← delay_free_adjoint t, ContinuousLinearMap.adjoint_inner_right, inner_add_right]
  change ⟪x.F.free t v,R (x.F.free t u) - R.adjoint (x.F.free t u)⟫_ℂ + _ = _
  rw [hu, sub_zero, ← R.adjoint_inner_left, hv, inner_zero_left, zero_add]

/-- The derivative of the full lower pairing, at the two independent
dates, measures the prescribed generator to any fixed power of a.
The threshold exponent is independent of arities, supports and families. -/
theorem late_first_variation (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (core : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    {r s : ℕ} {P : Set (Shell r)} {Q : Set (Shell s)} {F : Set (Sector r)} {G : Set (Sector s)}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hard : Hard P Q) (hF : SmoothPackets c F P)
    (hG : SmoothPackets c G Q) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u ∈ F, ∀ v ∈ G,
      let U := p.trial a u
      let V := p.trial a v
      ∃ y, Graph x.K.operator U y ∧ ∀ H : ℝ, 3*((k : ℝ)+8)+1 ≤ H →
        ∀ t : Dates, a^(-H) ≤ t.length →
          ∃ e, HasDerivAt (fun q =>
            ⟪lateLowerPath L t.outgoing q V,lateLowerPath L t.incoming q U⟫_ℂ) e 0 ∧
            ‖e - Complex.I * ⟪V,y⟫_ℂ‖ ≤ C * a^k := by
  obtain ⟨δ,hδ,hP,hQ,_⟩ := hard.2.2
  obtain ⟨C,hC,h⟩ := late_insert_difference L hp core g hr hs hard hF hG k
  refine ⟨C,hC,?_⟩
  filter_upwards [h,late_insert_entry L hr hs hard,
    late_trial_miss p hr hard.1 hδ (fun k hk => (hP k hk).1),
    late_trial_miss p hs hard.2.1 hδ (fun k hk => (hQ k hk).1)] with a he hI hU hV
  intro u hu v hv U V
  obtain ⟨hu',huo,_⟩ := hF.1 u hu
  obtain ⟨hv',hvo,_⟩ := hG.1 v hv
  have h₁ := hU u hu' huo L.shifts.small.1 hp.half
  have h₂ := hV v hv' hvo L.shifts.small.1 hp.half
  obtain ⟨y,hy,hbound⟩ := he u hu v hv
  refine ⟨y,hy,?_⟩
  intro H hH t ht
  obtain ⟨w,_,hw,_⟩ := hI u v hu' hv' huo hvo t.incoming
  obtain ⟨z,z',hz,hz',_,hskew⟩ := hI u v hu' hv' huo hvo t.outgoing
  obtain ⟨i,hi,hi'⟩ := lateLowerPath_derivative L hp t.incoming U V w hw (h₁ _) (h₂ _)
  obtain ⟨o,ho,ho'⟩ := lateLowerPath_derivative L hp t.outgoing V U z' hz' (h₂ _) (h₁ _)
  refine ⟨_,ho.inner ℂ hi,?_⟩
  have hlo : ⟪o,U⟫_ℂ = -⟪x.F.free t.outgoing V,z⟫_ℂ := by
    rw [← inner_conj_symm, ho', hskew, map_neg, starRingEnd_self_apply]
  have hfinal := hbound H hH t ht
  simp only [hw.deriv,hz.deriv] at hfinal
  simp only [lateLowerPath_zero, hi', hlo]
  simpa only [sub_eq_add_neg, add_comm] using hfinal

end QG.Scalar.Scattering
