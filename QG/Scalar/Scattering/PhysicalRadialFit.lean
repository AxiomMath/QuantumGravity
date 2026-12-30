import QG.Scalar.Scattering.UpperClock.Operators.PhysicalRadialComparison
import QG.Scalar.Scattering.Collision.Mixed.SmoothRadialCollision
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageSchedule
import QG.Scalar.Scattering.UpperClock.Operators.FieldTrialThreshold

/-! The two lower edges use a single slow integer. Delay widths and
position radii may already have been prescribed at every count. The
spectral rounding and the polar depend only on the chosen windows. -/

noncomputable section
open Set Filter
namespace QG.Scalar.Scattering
open ScalarModel Canonical RadialDelay

/-- Volume I · Interpolation. Delay each integer until all the first b costs, each to power
b², fit below log j. One stage step advances at most one integer. -/
theorem exists_slowReserveIndex (price : ℕ → ℕ → ℝ) :
    ∃ b : ℕ → ℕ, Monotone b ∧ Tendsto b atTop atTop ∧
      (∀ j ≥ 1, b (j+1) ≤ b j + 1) ∧
      ∀ᶠ j in atTop, b j ≤ j ∧
        ∀ i ≤ b j, |price (b j) i| ^ (b j * b j) ≤ Real.log (j : ℝ) := by
  let C (m : ℕ) := ∑ i ∈ Finset.range (m+1), |price m i| ^ (m*m)
  let R (m : ℕ) : ℝ := max (m : ℝ) (Real.exp (C m))
  obtain ⟨W,d,_,_,_,_,hR,hstep,_⟩ :=
    exists_trialWindows_of_stageThreshold R (high := 1) (δ := 1/2)
      zero_lt_one (by constructor <;> norm_num) 0
  let b (j : ℕ) := W.stage j
  have htop : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨b,W.increasing.comp Nat.mono_cast,W.unbounded.comp htop,?_,?_⟩
  · intro j hj
    have he : ((j+1 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by
      have h : (1 : ℝ) ≤ j := by exact_mod_cast hj
      push_cast
      linarith
    exact (W.increasing he).trans (hstep _)
  filter_upwards [htop.eventually (eventually_ge_atTop ((2 : ℝ)^(d 0)))] with j hj
  have h : max (b j : ℝ) (Real.exp (C (b j))) ≤ j := hR _ hj
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  refine ⟨by exact_mod_cast h₁,fun i hi => ?_⟩
  have hlog := Real.log_le_log (Real.exp_pos _) h₂
  rw [Real.log_exp] at hlog
  refine le_trans ?_ hlog
  exact Finset.single_le_sum (f := fun r => |price (b j) r| ^ (b j * b j))
    (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

variable {c : Constants} {x : Realized c} {M : Canonical.RadialDelay.UpperMesh}
    {ϑ : LogMass.Cutoff} {V : CellReserve.Data x M ϑ}

private def fittedDelay (d : Design c M)
    (F : UpperClock.Fit (physicalDelayDesign c M d.windows) V) :
    UpperClock.Fit d V :=
  ⟨F.region,F.X,F.projection,F.union,F.excludes,F.reserve,F.flat,F.spatial,
    F.outside,F.reduces,F.map,F.realMap,F.support,F.matching,F.ends⟩

private theorem fittedDelay_match (d : Design c M)
    (F : UpperClock.Fit (physicalDelayDesign c M d.windows) V)
    {α : ℝ} (h : PhysicalFittedMatch F α) :
    PhysicalFittedMatch (fittedDelay d F) α :=
  ⟨⟨h.count,h.transport,h.inactive,h.energy⟩,h.carrier,h.polar⟩

namespace FullCollisionCoreBounds
variable {p : Packets x} {A : CollisionData} (h : FullCollisionCoreBounds p A)
attribute [local irreducible] fullSignedRealization

set_option maxHeartbeats 1200000 in
/-- Choose the adjusted lower factor, Einstein fit and reserve on one
mesh. The upper insertion may be selected later from any of the signed
continuation lists. One threshold gives the action at both time ends
for all subsequent choices of the two delay functions. -/
theorem exists_physicalRadialFit (hr : RadialReserves h) (C₀ : ℝ) :
    ∃ a₀ > (0 : ℝ), ∃ B₀ > (0 : ℝ),
      ∀ {a : ℝ}, a ∈ Ioc 0 a₀ →
      ∀ (b : ℕ → ℕ), Tendsto b atTop atTop → (∀ᶠ j in atTop, b j ≤ j) →
      ∀ (L cost : ℕ → ℝ), (∀ᶠ j in atTop, 0 < L j) →
      ∀ {B εM high δ carrierStart : ℝ}, B ∈ Ioc 0 B₀ → 0 < εM → B < high →
        δ ∈ Ioo 0 1 → 0 < carrierStart → ∀ (fastStart : ℕ) (floor : ℝ),
      let ϑ := trialPhysicalLogCutoff c
      ∃ (M : Canonical.RadialDelay.UpperMesh) (W : Windows) (C : CellReserve.Blocks M) (hRes : 1 ≤ C.Eres)
        (Y : LowerClock.Data h.fullSignedPackets A ϑ canonicalActiveBands (c.mass * M.B)),
        M.B = B ∧ M.ε = εM ∧ W.high = high ∧ W.δ = δ ∧ W.fastStart = fastStart ∧
        C.a = a ∧ floor < C.Eres ∧ 16 ≤ C.Eres ∧ 16/a ≤ C.Eres ∧
        (∀ r, 3 ≤ W.stage r) ∧
        (∀ r ≥ C.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
        (∀ r ≥ CellRegion.scale C.trialPower, cost (W.stage r) ≤ r) ∧
        ∃ α₀ ∈ Ioo (1/3 : ℝ) (2/3), ∀ (d : Design c M), d.windows = W → ∀ α ∈ Ioo (0 : ℝ) 1,
          let V := physicalReserveData h.fullSignedRealization C ϑ hRes
          ∃ F : UpperClock.Fit d V, F.region.carrierStart = carrierStart ∧
            PhysicalFittedMatch F α ∧ FittedCountBound F ∧ (α = α₀ → FittedFieldAction F) ∧
            ∀ U : UpperClock.Data d V, U.fit = F → PhysicalRadialBounds Y U := by
  obtain ⟨a₀,ha₀,bmin,hmin,hF⟩ := exists_trialEinsteinPhysicalFit h.fullSignedRealization C₀
  obtain ⟨E,hE,hY⟩ := h.exists_physicalRadialBounds hr.ordinary hr.frozen hr.rows
    (ϑ := trialPhysicalLogCutoff c) rfl
  refine ⟨min a₀ 4,lt_min ha₀ (by norm_num),E/c.mass,div_pos hE (planck_pos c),?_⟩
  intro a ha b hb hbj L cost hL B εM high δ carrierStart hB hε hhigh hδ hCarrier fastStart floor
  have hb' : Tendsto (fun j => (b j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hb
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ((eventually_ge_atTop 3).and
    ((hb'.eventually (eventually_ge_atTop bmin)).and (hbj.and hL)))
  have hpow (j) (hj : J ≤ j) : (b j : ℝ) ≤ (j : ℝ)^18 := by
    have h₁ : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j from le_trans (by decide : 1 ≤ 3)
      (hJ j hj).1)
    exact (show (b j : ℝ) ≤ j by exact_mod_cast (hJ j hj).2.2.1).trans
      (le_self_pow₀ h₁ (by decide))
  obtain ⟨_,_,W,m,M,C,hStage,hRes,hCa,hCm,_,_,_,_,hHigh,hδ',hFast,hMB,hMε,
    hFloor,h16,hSoft,hSlow,hCost,_,_,_,_,_,hControls,hFit⟩ :=
    hF ha.1 (le_min_iff.mp ha.2).1 (le_min_iff.mp ha.2).2 (fun j => b j) L J (hJ J le_rfl).1
      (fun j hj => hmin.trans_le (hJ j hj).2.1) (fun j hj => (hJ j hj).2.1)
      hpow (fun j hj => (hJ j hj).2.2.2) hB.1 hε (hB.1.trans hhigh) hδ hCarrier fastStart floor cost
  have hME : c.mass * M.B ≤ E := by
    rw [hMB,mul_comm]
    exact (le_div_iff₀ (planck_pos c)).mp hB.2
  obtain ⟨Y,hY'⟩ := hY M hME
  refine ⟨M,W,C,hRes,Y,hMB,hMε,hHigh,hδ',hFast,hCa,hFloor,h16,hSoft,hStage,hSlow,?_,?_⟩
  · intro r hr'
    rw [hCm] at hr'
    obtain ⟨_,_,hcost⟩ := hCost r hr'
    exact hcost
  subst m
  subst a
  obtain ⟨α₀,hα₀,hselected⟩ := exists_fieldTrialThreshold (d := physicalDelayDesign c M W)
    C hRes hControls.cells hFit
  refine ⟨α₀,hα₀,?_⟩
  intro d hd α hα
  subst W
  obtain ⟨F,hregion,hmatch,hcount,hact⟩ := hselected α hα
  have hmatch' := fittedDelay_match d F hmatch
  refine ⟨fittedDelay d F,?_,hmatch',hcount,fun he => hact he,?_⟩
  · change F.region.carrierStart = _
    rw [hregion]
    rfl
  intro U hU
  apply hY' U (by rw [hMB,hHigh]; exact hhigh)
  · rw [hU]
    exact hmatch'.toFittedClassMatch
  · rw [hU]
    exact hcount

end FullCollisionCoreBounds

end QG.Scalar.Scattering
