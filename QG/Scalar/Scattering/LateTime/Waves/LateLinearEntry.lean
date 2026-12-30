import QG.Scalar.Scattering.LateTime.Waves.LateInsertTaylor

/-! The first compressed term between two low-count inputs is exactly
the entry of the physical inserted derivative, at every real date. -/

noncomputable section
open Filter Set ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass Fields

open private lowerClock_free_boundedEnergy lowerClock_free_finiteCount
  from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds
open private delay_free_adjoint from QG.Scalar.Scattering.Delay.DelayQuarticFree

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : Cutoff} {d : ActiveBands.Data} {B : ℝ}

theorem late_linear_entry (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (core : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true) (N k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ {b : ℝ}, Real.exp 1 * h < b →
      ∀ G : LowerClockGatedOperator p A ϑ d b, ∀ (u v : x.H.E),
        boundedEnergy x h u → finiteCount x N u → finiteCount x N v → ∀ t : ℝ,
        ⟪v,lateProduct G N k t 1 u⟫_ℂ =
          ⟪x.F.free t v,deriv (fun q => L.insert.run q (x.F.free t u)) 0⟫_ℂ := by
  obtain ⟨T⟩ := hp.gated
  let m := N + 1*(k+2)
  let r := c.mass * Real.exp (-((m : ℝ)^2))
  have hr : 0 < r := mul_pos (planck_pos c) (Real.exp_pos _)
  filter_upwards [Ioo_mem_nhdsGT (div_pos (lt_min T.energy.1 hr) (Real.exp_pos 1))] with h hh
  intro b hb G u v hu hN hV t
  have hsmall : Real.exp 1 * h < min B r :=
    (mul_comm _ _).trans_lt ((lt_div_iff₀ (Real.exp_pos 1)).mp hh.2)
  have hU := lowerClock_free_boundedEnergy t hu
  have hnu : finiteCount x m (x.F.free t u) :=
    finiteCount_mono (Nat.le_add_right _ _) (lowerClock_free_finiteCount t hN)
  have hnv : finiteCount x m (x.F.free t v) :=
    finiteCount_mono (Nat.le_add_right _ _) (lowerClock_free_finiteCount t hV)
  let z : collisionCoreSubmodule x := ⟨x.F.free t u,m,h,hU,hnu⟩
  have hder := rareReturn_lowerClock_insert_derivative T core.ratio_eq core.mark_radius hp.rows
    g L.total L.insert L.lifted z
  have he := lateCompression_derivative g L.total T G hh.1
    (hsmall.trans_le (min_le_left _ _)) hb (hsmall.le.trans (min_le_right _ _)) z hU hnu
  let P := x.F.number.P (Iic (m:ℝ))
  have hP : P.adjoint = P := (x.F.number.symm _ measurableSet_Iic).adjoint_eq
  change ⟪v,x.F.free (-t) (lateCompression G m z)⟫_ℂ =
    ⟪x.F.free t v,deriv (fun q => L.insert.run q (z:x.H.E)) 0⟫_ℂ
  rw [hder.deriv,← delay_free_adjoint t,adjoint_inner_right,← he]
  change ⟪x.F.free t v,P _⟫_ℂ = _
  rw [← adjoint_inner_left,hP,show P (x.F.free t v) = x.F.free t v from hnv]

/-- Single products at the opposite dates have opposite signs.
This equality includes the fact that the left vector is conjugated. -/
theorem late_linear_pair (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (core : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    {r s : ℕ} {P : Set (Shell r)} {Q : Set (Shell s)} {F : Set (Sector r)} {G : Set (Sector s)}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hard : Hard P Q)
    (hF : SmoothPackets c F P) (hG : SmoothPackets c G Q) (k : ℕ) :
    ∃ ρ₀ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ ρ ≥ ρ₀, ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ∀ T : LowerClockGatedOperator p A ϑ d (a*ρ), ∀ u ∈ F, ∀ v ∈ G,
      let U := p.trial a u
      let V := p.trial a v
      ∃ y, Graph x.K.operator U y ∧ ∀ H : ℝ, 3*((k:ℝ)+8)+1 ≤ H →
        ∀ t : Dates, a^(-H) ≤ t.length →
        ‖⟪V,lateProduct T (r+s) k t.incoming 1 U⟫_ℂ +
          ⟪lateProduct T (r+s) k t.outgoing 1 V,U⟫_ℂ - Complex.I * ⟪V,y⟫_ℂ‖ ≤ C * a^k := by
  obtain ⟨C,hC,hlin⟩ := late_insert_difference L hp core g hr hs hard hF hG k
  obtain ⟨D,hD,_,_,hwin⟩ := fastTrial_window p hard hF hG
  refine ⟨2 * Real.exp 1 * D,by positivity,C,hC,?_⟩
  intro ρ hρ
  filter_upwards [Ioo_mem_nhdsGT one_pos,hlin,late_insert_entry L hr hs hard,
    eventually_nhdsGT_zero_mul_left hD (late_linear_entry L hp core g (r+s) k)] with a ha he hder ht
  intro T u hu v hv U V
  obtain ⟨y,hy,hy'⟩ := he u hu v hv
  refine ⟨y,hy,?_⟩
  intro H hH t hlen
  have hb : Real.exp 1 * (D*a) < a*ρ := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hρ ha.1.le)
    linarith only [mul_pos (Real.exp_pos (1:ℝ)) (mul_pos hD ha.1)]
  obtain ⟨hu',hou,_⟩ := hF.1 u hu
  obtain ⟨hv',hov,_⟩ := hG.1 v hv
  obtain ⟨hU,hV,_⟩ := hwin a ha.1 u hu v hv
  rw [mul_comm a D] at hU hV
  have hnu : finiteCount x (r+s) U := finiteCount_mono (Nat.le_add_right r s)
    (inject_finiteCount p (ordered_rescale c a ha.1 u hou))
  have hnv : finiteCount x (r+s) V := finiteCount_mono (Nat.le_add_left s r)
    (inject_finiteCount p (ordered_rescale c a ha.1 v hov))
  have hw := hy' H hH t hlen
  obtain ⟨w,z,hw₀,hz,_,hskew⟩ := hder u v hu' hv' hou hov t.outgoing
  rw [ht hb T U V hU hnu hnv,← inner_conj_symm _ U,ht hb T V U hV hnv hnu,hz.deriv,hskew,
    map_neg,starRingEnd_self_apply]
  dsimp only at hw
  rw [hw₀.deriv] at hw
  exact hw

end QG.Scalar.Scattering
