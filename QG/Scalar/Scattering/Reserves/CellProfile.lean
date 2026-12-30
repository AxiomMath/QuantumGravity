import QG.Canonical.CellReserve
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Smooth normalized radial profiles for the canonical upper-cell reserves. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff Topology

namespace QG.Scalar.Scattering.CellProfiles
open ScalarModel Canonical.RadialDelay Canonical.CellReserve Canonical.LogMass

private theorem mass_pos (c : Constants) : 0 < c.mass :=
  Real.sqrt_pos.2 (div_pos c.quantum c.gravity)

/-- The inverse log-mass coordinate at fixed total spatial momentum.
The inverse law applies above the lab-energy floor `‖P‖ / c.mass`. -/
def energyLogMass (c : Constants) (ϑ : Cutoff) (P : Space3) (E : ℝ) : ℝ :=
  Real.log (Real.sqrt ((c.mass * E)^2 - ‖P‖^2) / ϑ.massUnit)

theorem measurable_energyLogMass (c : Constants) (ϑ : Cutoff) :
    Measurable (Function.uncurry (energyLogMass c ϑ)) := by
  unfold energyLogMass Function.uncurry
  fun_prop

theorem strictMono_physicalEnergy (c : Constants) (ϑ : Cutoff) (P : Space3) :
    StrictMono (physicalEnergy c ϑ P) := by
  intro y z hyz
  have hy : 0 < massAt ϑ y := mul_pos ϑ.massUnit_pos (Real.exp_pos _)
  have hm : massAt ϑ y < massAt ϑ z :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hyz) ϑ.massUnit_pos
  unfold physicalEnergy momentumAt
  exact div_lt_div_of_pos_right
    (Real.sqrt_lt_sqrt (by positivity) (add_lt_add_right ((sq_lt_sq₀ hy.le (hy.trans hm).le).mpr hm) _)) (mass_pos c)

theorem floor_lt_physicalEnergy (c : Constants) (ϑ : Cutoff) (P : Space3) (y : ℝ) :
    ‖P‖ / c.mass < physicalEnergy c ϑ P y := by
  have hm : 0 < massAt ϑ y := mul_pos ϑ.massUnit_pos (Real.exp_pos _)
  unfold physicalEnergy momentumAt
  apply div_lt_div_of_pos_right _ (mass_pos c)
  nth_rw 1 [← Real.sqrt_sq (norm_nonneg P)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (pow_pos hm 2))

theorem physicalEnergy_energyLogMass (c : Constants) (ϑ : Cutoff) (P : Space3)
    {E : ℝ} (hE : ‖P‖ / c.mass < E) :
    physicalEnergy c ϑ P (energyLogMass c ϑ P E) = E := by
  have hP : ‖P‖ < c.mass * E := by
    rw [mul_comm]
    exact (div_lt_iff₀ (mass_pos c)).mp hE
  have hEpos : 0 < c.mass * E := (norm_nonneg P).trans_lt hP
  have hd : 0 < (c.mass * E)^2 - ‖P‖^2 :=
    sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) hEpos.le).mpr hP)
  have hlog : 0 < Real.sqrt ((c.mass * E)^2 - ‖P‖^2) / ϑ.massUnit :=
    div_pos (Real.sqrt_pos.2 hd) ϑ.massUnit_pos
  have hm : massAt ϑ (energyLogMass c ϑ P E) = Real.sqrt ((c.mass * E)^2 - ‖P‖^2) := by
    unfold massAt energyLogMass
    rw [Real.exp_log hlog]
    field_simp [ϑ.massUnit_pos.ne']
  unfold physicalEnergy momentumAt
  change Real.sqrt (‖P‖^2 + massAt ϑ (energyLogMass c ϑ P E)^2) / c.mass = E
  rw [hm, Real.sq_sqrt hd.le, show ‖P‖^2 + ((c.mass * E)^2 - ‖P‖^2) = (c.mass * E)^2 by ring,
    Real.sqrt_sq hEpos.le]
  field_simp [(mass_pos c).ne']

theorem energyLogMass_physicalEnergy (c : Constants) (ϑ : Cutoff) (P : Space3) (y : ℝ) :
    energyLogMass c ϑ P (physicalEnergy c ϑ P y) = y :=
  (strictMono_physicalEnergy c ϑ P).injective
    (physicalEnergy_energyLogMass c ϑ P (floor_lt_physicalEnergy c ϑ P y))

private theorem energyLogMass_lt (c : Constants) (ϑ : Cutoff) (P : Space3)
    {A B : ℝ} (hA : ‖P‖ / c.mass < A) (hAB : A < B) :
    energyLogMass c ϑ P A < energyLogMass c ϑ P B := by
  apply (strictMono_physicalEnergy c ϑ P).lt_iff_lt.mp
  rwa [physicalEnergy_energyLogMass c ϑ P hA, physicalEnergy_energyLogMass c ϑ P (hA.trans hAB)]

theorem radialInterval_eq_Ioo (c : Constants) (M : UpperMesh) (ϑ : Cutoff) (j : ℕ)
    (P : Space3) (hP : ‖P‖ / c.mass < M.edge j) :
    radialInterval c M ϑ j P =
      Ioo (energyLogMass c ϑ P (M.edge j)) (energyLogMass c ϑ P (M.edge (j+1))) := by
  have hu := hP.trans (M.ordered (Nat.lt_succ_self j))
  ext y
  change M.edge j < physicalEnergy c ϑ P y ∧ physicalEnergy c ϑ P y < M.edge (j+1) ↔
    energyLogMass c ϑ P (M.edge j) < y ∧ y < energyLogMass c ϑ P (M.edge (j+1))
  rw [← (strictMono_physicalEnergy c ϑ P).lt_iff_lt (a := energyLogMass c ϑ P (M.edge j)),
    ← (strictMono_physicalEnergy c ϑ P).lt_iff_lt (b := energyLogMass c ϑ P (M.edge (j+1))),
    physicalEnergy_energyLogMass c ϑ P hP, physicalEnergy_energyLogMass c ϑ P hu]

theorem radialInterval_eq_Iio (c : Constants) (M : UpperMesh) (ϑ : Cutoff) (j : ℕ)
    (P : Space3) (hP : M.edge j ≤ ‖P‖ / c.mass) (hu : ‖P‖ / c.mass < M.edge (j+1)) :
    radialInterval c M ϑ j P = Iio (energyLogMass c ϑ P (M.edge (j+1))) := by
  ext y
  change M.edge j < physicalEnergy c ϑ P y ∧ physicalEnergy c ϑ P y < M.edge (j+1) ↔
    y < energyLogMass c ϑ P (M.edge (j+1))
  rw [← (strictMono_physicalEnergy c ϑ P).lt_iff_lt (b := energyLogMass c ϑ P (M.edge (j+1))),
    physicalEnergy_energyLogMass c ϑ P hu]
  exact and_iff_right (hP.trans_lt (floor_lt_physicalEnergy c ϑ P y))

private theorem floor_lt_of_bddBelow (c : Constants) (M : UpperMesh) (ϑ : Cutoff) (j : ℕ)
    (P : Space3) (he : eligible c M j P) (hb : BddBelow (radialInterval c M ϑ j P)) :
    ‖P‖ / c.mass < M.edge j := by
  by_contra! h
  rw [radialInterval_eq_Iio c M ϑ j P h he.2] at hb
  obtain ⟨l, hl⟩ := hb
  let u := energyLogMass c ϑ P (M.edge (j+1))
  have hmem : min l u - 1 ∈ Iio u := by
    exact (sub_lt_self (min l u) zero_lt_one).trans_le (min_le_right _ _)
  have hle : l ≤ min l u - 1 := hl hmem
  exact ((sub_lt_self (min l u) zero_lt_one).trans_le (min_le_left l u)).not_ge hle

section Endpoints

variable (c : Constants) (M : UpperMesh) (ϑ : Cutoff) (j : ℕ)

private def middleEnergy (P : Space3) : ℝ :=
  (max (M.edge j) (‖P‖ / c.mass) + M.edge (j+1)) / 2

private def endEnergy (labWidth : Space3 → ℝ) (P : Space3) : ℝ :=
  middleEnergy c M j P + min (labWidth P) ((M.edge (j+1) - middleEnergy c M j P) / 2)

private def leftEndpoint (P : Space3) : ℝ :=
  energyLogMass c ϑ P (middleEnergy c M j P)

private def energyEndpoint (labWidth : Space3 → ℝ) (P : Space3) : ℝ :=
  energyLogMass c ϑ P (endEnergy c M j labWidth P)

private def rightEndpoint (labWidth relativeWidth : Space3 → ℝ) (P : Space3) : ℝ :=
  if ‖P‖ / c.mass < M.edge j then
    min (energyEndpoint c M ϑ j labWidth P) (leftEndpoint c M ϑ j P + relativeWidth P *
      (energyLogMass c ϑ P (M.edge (j+1)) - energyLogMass c ϑ P (M.edge j)))
  else energyEndpoint c M ϑ j labWidth P

private theorem measurable_floor : Measurable (fun P : Space3 => ‖P‖ / c.mass) :=
  measurable_id.norm.div_const _

private theorem measurable_middleEnergy : Measurable (middleEnergy c M j) :=
  (((measurable_const : Measurable (fun _ : Space3 => M.edge j)).max
    (measurable_floor c)).add_const _).div_const _

private theorem measurable_energyLogMass_of_measurable {f : Space3 → ℝ} (hf : Measurable f) :
    Measurable (fun P => energyLogMass c ϑ P (f P)) := by
  change Measurable (Function.uncurry (energyLogMass c ϑ) ∘ (fun P : Space3 => (P, f P)))
  exact (measurable_energyLogMass c ϑ).comp (measurable_id.prodMk hf)

private theorem measurable_leftEndpoint : Measurable (leftEndpoint c M ϑ j) := by
  unfold leftEndpoint
  apply measurable_energyLogMass_of_measurable
  exact measurable_middleEnergy c M j

private theorem measurable_rightEndpoint {labWidth relativeWidth : Space3 → ℝ}
    (hL : Measurable labWidth) (hR : Measurable relativeWidth) :
    Measurable (rightEndpoint c M ϑ j labWidth relativeWidth) := by
  have hmiddle := measurable_middleEnergy c M j
  have hEnd : Measurable (endEnergy c M j labWidth) :=
    hmiddle.add (hL.min ((measurable_const.sub hmiddle).div_const 2))
  have hEnergy : Measurable (energyEndpoint c M ϑ j labWidth) := by
    unfold energyEndpoint
    apply measurable_energyLogMass_of_measurable
    exact hEnd
  have hlog (e : ℝ) : Measurable (fun P => energyLogMass c ϑ P e) :=
    measurable_energyLogMass_of_measurable c ϑ measurable_const
  have hdiff : Measurable (fun P => energyLogMass c ϑ P (M.edge (j+1)) -
      energyLogMass c ϑ P (M.edge j)) := (hlog _).sub (hlog _)
  have hscaled : Measurable (fun P => leftEndpoint c M ϑ j P + relativeWidth P *
      (energyLogMass c ϑ P (M.edge (j+1)) - energyLogMass c ϑ P (M.edge j))) :=
    (measurable_leftEndpoint c M ϑ j).add (hR.mul hdiff)
  unfold rightEndpoint
  exact (hEnergy.min hscaled).ite (measurableSet_lt (measurable_floor c) measurable_const) hEnergy

private theorem measurableSet_eligible : MeasurableSet {P | eligible c M j P} := by
  exact (measurableSet_singleton (0 : Space3)).compl.inter
    (measurableSet_lt (measurable_floor c) measurable_const)

private theorem middleEnergy_bounds {P : Space3} (hP : eligible c M j P) :
    max (M.edge j) (‖P‖ / c.mass) < middleEnergy c M j P ∧
      middleEnergy c M j P < M.edge (j+1) := by
  have h := max_lt (M.ordered (Nat.lt_succ_self j)) hP.2
  unfold middleEnergy
  constructor <;> linarith

private theorem endEnergy_bounds {labWidth : Space3 → ℝ} {P : Space3} (hP : eligible c M j P)
    (hL : 0 < labWidth P) :
    middleEnergy c M j P < endEnergy c M j labWidth P ∧
      endEnergy c M j labWidth P < M.edge (j+1) := by
  have hmiddle := (middleEnergy_bounds c M j hP).2
  unfold endEnergy
  constructor
  · exact lt_add_of_pos_right _ (lt_min hL (by linarith))
  · have h := min_le_right (labWidth P) ((M.edge (j+1) - middleEnergy c M j P) / 2)
    linarith

private theorem endpoints_interior {labWidth relativeWidth : Space3 → ℝ} {P : Space3}
    (hP : eligible c M j P) (hL : 0 < labWidth P) (hR : 0 < relativeWidth P) :
    leftEndpoint c M ϑ j P < rightEndpoint c M ϑ j labWidth relativeWidth P ∧
    Icc (leftEndpoint c M ϑ j P) (rightEndpoint c M ϑ j labWidth relativeWidth P) ⊆
      radialInterval c M ϑ j P := by
  have hmiddle := (middleEnergy_bounds c M j hP).1
  have hfloor := (le_max_right (M.edge j) (‖P‖ / c.mass)).trans_lt hmiddle
  have hend := endEnergy_bounds c M j hP hL
  have hLeft : physicalEnergy c ϑ P (leftEndpoint c M ϑ j P) = middleEnergy c M j P :=
    physicalEnergy_energyLogMass c ϑ P hfloor
  have hRight : physicalEnergy c ϑ P (energyEndpoint c M ϑ j labWidth P) =
      endEnergy c M j labWidth P :=
    physicalEnergy_energyLogMass c ϑ P (hfloor.trans hend.1)
  have hlt : leftEndpoint c M ϑ j P < energyEndpoint c M ϑ j labWidth P :=
    energyLogMass_lt c ϑ P hfloor hend.1
  unfold rightEndpoint
  split
  · rename_i h
    have hw := energyLogMass_lt c ϑ P h (M.ordered (Nat.lt_succ_self j))
    refine ⟨lt_min hlt (lt_add_of_pos_right _ (mul_pos hR (sub_pos.mpr hw))), ?_⟩
    intro y hy
    change M.edge j < physicalEnergy c ϑ P y ∧ physicalEnergy c ϑ P y < M.edge (j+1)
    exact ⟨((le_max_left _ _).trans_lt hmiddle).trans_le
      (hLeft ▸ (strictMono_physicalEnergy c ϑ P).monotone hy.1),
      ((strictMono_physicalEnergy c ϑ P).monotone (hy.2.trans (min_le_left _ _))).trans_lt
        (hRight ▸ hend.2)⟩
  · refine ⟨hlt, ?_⟩
    intro y hy
    change M.edge j < physicalEnergy c ϑ P y ∧ physicalEnergy c ϑ P y < M.edge (j+1)
    exact ⟨((le_max_left _ _).trans_lt hmiddle).trans_le
      (hLeft ▸ (strictMono_physicalEnergy c ϑ P).monotone hy.1),
      ((strictMono_physicalEnergy c ϑ P).monotone hy.2).trans_lt (hRight ▸ hend.2)⟩

end Endpoints

private def bump : ContDiffBump (1/2 : ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩

private def affine (a b y : ℝ) : ℝ := (y - a) / (b - a)

private def rawBump (a b y : ℝ) : ℝ := bump (affine a b y)

private def unitBump (a b y : ℝ) : ℝ :=
  rawBump a b y / Real.sqrt (∫ t, rawBump a b t ^ 2)

private theorem rawBump_smooth (a b : ℝ) (d : ℕ) : ContDiff ℝ d (rawBump a b) :=
  bump.contDiff.comp (show ContDiff ℝ d (affine a b) by unfold affine; fun_prop)

private theorem rawBump_support {a b : ℝ} (hab : a < b) :
    tsupport (rawBump a b) ⊆ Icc a b := by
  apply closure_minimal _ isClosed_Icc
  intro y hy
  have hbump : affine a b y ∈ tsupport (⇑bump) := subset_closure hy
  rw [bump.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hbump
  have hlow : 0 ≤ affine a b y := by change -(1/4 : ℝ) ≤ affine a b y - 1/2 ∧ _ at hbump; linarith [hbump.1]
  have hhigh : affine a b y ≤ 1 := by change _ ∧ affine a b y - 1/2 ≤ (1/4 : ℝ) at hbump; linarith [hbump.2]
  exact ⟨by have h := (le_div_iff₀ (sub_pos.mpr hab)).mp hlow; linarith,
    by have h := (div_le_iff₀ (sub_pos.mpr hab)).mp hhigh; linarith⟩

private theorem rawBump_midpoint {a b : ℝ} (hab : a < b) : rawBump a b ((a+b)/2) = 1 := by
  have hm : affine a b ((a+b)/2) = 1/2 := by
    unfold affine
    apply (div_eq_iff (sub_ne_zero.mpr hab.ne')).mpr
    ring
  unfold rawBump
  rw [hm]
  exact bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)

private theorem unitBump_support {a b : ℝ} (hab : a < b) :
    tsupport (unitBump a b) ⊆ Icc a b := by
  apply closure_minimal _ isClosed_Icc
  intro y hy
  have h : rawBump a b y ≠ 0 := by
    intro hz
    exact hy (by simp [unitBump, hz])
  exact rawBump_support hab (subset_closure h)

private theorem unitBump_smooth (a b : ℝ) (d : ℕ) : ContDiff ℝ d (unitBump a b) :=
  (rawBump_smooth a b d).div_const _

private theorem unitBump_normalized {a b : ℝ} (hab : a < b) :
    MemLp (unitBump a b) 2 volume ∧ ∫ y, unitBump a b y ^ 2 = 1 := by
  have hcomp : HasCompactSupport (unitBump a b) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (unitBump_support hab)
  have hc : Continuous (rawBump a b) := (rawBump_smooth a b 0).continuous
  have hraw : HasCompactSupport (rawBump a b) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (rawBump_support hab)
  have hpow : HasCompactSupport (fun y => rawBump a b y ^ 2) := by
    apply hraw.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro y hy hz
    exact hy (by simp [hz])
  have hpos : 0 < ∫ y, rawBump a b y ^ 2 :=
    (hc.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero hpow (fun _ => sq_nonneg _)
      (show rawBump a b ((a+b)/2) ^ 2 ≠ 0 by rw [rawBump_midpoint hab]; norm_num)
  refine ⟨(unitBump_smooth a b 0).continuous.memLp_of_hasCompactSupport hcomp, ?_⟩
  simp only [unitBump, div_pow, Real.sq_sqrt hpos.le, integral_div,
    div_self hpos.ne']

private theorem measurable_unitBump :
    Measurable (fun z : (ℝ × ℝ) × ℝ => unitBump z.1.1 z.1.2 z.2) := by
  have hb : Measurable (fun z : (ℝ × ℝ) × ℝ => rawBump z.1.1 z.1.2 z.2) :=
    bump.continuous.measurable.comp (by unfold affine; fun_prop)
  have hi : Measurable (fun z : ℝ × ℝ => ∫ y, rawBump z.1 z.2 y ^ 2) :=
    ((hb.pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ))).measurable
  exact hb.div (Real.continuous_sqrt.measurable.comp (hi.comp measurable_fst))

section Profile

variable (c : Constants) (M : UpperMesh) (ϑ : Cutoff) (j : ℕ)
variable {labWidth relativeWidth : Space3 → ℝ}
variable (hL : Measurable labWidth) (hR : Measurable relativeWidth)
variable (hLp : ∀ P, eligible c M j P → 0 < labWidth P)
variable (hRp : ∀ P, eligible c M j P → 0 < relativeWidth P)

/-- A normalized smooth profile inside a canonical cell. Both width requests
may depend measurably on the total spatial momentum and are positive on the
eligible fibres. -/
def profile : Profile c M ϑ j where
  left := leftEndpoint c M ϑ j
  right := rightEndpoint c M ϑ j labWidth relativeWidth
  value P y := if eligible c M j P then
    unitBump (leftEndpoint c M ϑ j P) (rightEndpoint c M ϑ j labWidth relativeWidth P) y else 0
  measurable := by
    have hE := (measurableSet_eligible c M j).preimage
      (measurable_fst : Measurable (Prod.fst : Space3 × ℝ → Space3))
    have hl := (measurable_leftEndpoint c M ϑ j).comp
      (measurable_fst : Measurable (Prod.fst : Space3 × ℝ → Space3))
    have hr := (measurable_rightEndpoint c M ϑ j hL hR).comp
      (measurable_fst : Measurable (Prod.fst : Space3 × ℝ → Space3))
    exact (measurable_unitBump.comp ((hl.prodMk hr).prodMk measurable_snd)).ite hE measurable_const
  interior P hP := endpoints_interior c M ϑ j hP (hLp P hP) (hRp P hP)
  supported P hP := by
    simp only [hP, ite_true]
    exact unitBump_support (endpoints_interior c M ϑ j hP (hLp P hP) (hRp P hP)).1
  normalized P hP := by
    simp only [hP, ite_true]
    exact unitBump_normalized (endpoints_interior c M ϑ j hP (hLp P hP) (hRp P hP)).1
  absent P hP := by
    funext y
    simp only [hP, ite_false, Pi.zero_apply]

theorem measurable_profile_left : Measurable (profile c M ϑ j hL hR hLp hRp).left :=
  measurable_leftEndpoint c M ϑ j

theorem measurable_profile_right : Measurable (profile c M ϑ j hL hR hLp hRp).right :=
  measurable_rightEndpoint c M ϑ j hL hR

theorem profile_smooth (P : Space3) (d : ℕ) :
    ContDiff ℝ d ((profile c M ϑ j hL hR hLp hRp).value P) := by
  by_cases hP : eligible c M j P
  · simpa only [profile, hP, ite_true] using
      unitBump_smooth (leftEndpoint c M ϑ j P) (rightEndpoint c M ϑ j labWidth relativeWidth P) d
  · rw [(profile c M ϑ j hL hR hLp hRp).absent P hP]
    exact contDiff_const

theorem profile_contDiff (P : Space3) :
    ContDiff ℝ ∞ ((profile c M ϑ j hL hR hLp hRp).value P) :=
  contDiff_infty.mpr (profile_smooth c M ϑ j hL hR hLp hRp P)

/-- The centre chosen in the lab-energy cell fixes the left log endpoint
independently of either requested width. -/
theorem profile_left_energy (P : Space3) (hP : eligible c M j P) :
    physicalEnergy c ϑ P ((profile c M ϑ j hL hR hLp hRp).left P) =
      (max (M.edge j) (‖P‖ / c.mass) + M.edge (j+1)) / 2 := by
  have hfloor := (le_max_right (M.edge j) (‖P‖ / c.mass)).trans_lt (middleEnergy_bounds c M j hP).1
  exact physicalEnergy_energyLogMass c ϑ P hfloor

theorem profile_labWidth (P : Space3) (hP : eligible c M j P) :
    physicalEnergy c ϑ P ((profile c M ϑ j hL hR hLp hRp).right P) -
      physicalEnergy c ϑ P ((profile c M ϑ j hL hR hLp hRp).left P) ≤ labWidth P := by
  have hfloor := (le_max_right (M.edge j) (‖P‖ / c.mass)).trans_lt (middleEnergy_bounds c M j hP).1
  have hend := endEnergy_bounds c M j hP (hLp P hP)
  have hr : rightEndpoint c M ϑ j labWidth relativeWidth P ≤ energyEndpoint c M ϑ j labWidth P := by
    unfold rightEndpoint
    split
    · exact min_le_left _ _
    · exact le_rfl
  change physicalEnergy c ϑ P (rightEndpoint c M ϑ j labWidth relativeWidth P) -
    physicalEnergy c ϑ P (leftEndpoint c M ϑ j P) ≤ labWidth P
  refine (sub_le_sub_right ((strictMono_physicalEnergy c ϑ P).monotone hr) _).trans ?_
  unfold leftEndpoint energyEndpoint
  rw [physicalEnergy_energyLogMass c ϑ P (hfloor.trans hend.1),
    physicalEnergy_energyLogMass c ϑ P hfloor]
  unfold endEnergy
  linarith [min_le_left (labWidth P) ((M.edge (j+1) - middleEnergy c M j P) / 2)]

theorem profile_relativeWidth (P : Space3) (hP : eligible c M j P)
    (hb : BddBelow (radialInterval c M ϑ j P)) :
    (profile c M ϑ j hL hR hLp hRp).right P - (profile c M ϑ j hL hR hLp hRp).left P ≤
      relativeWidth P * (sSup (radialInterval c M ϑ j P) - sInf (radialInterval c M ϑ j P)) := by
  have h := floor_lt_of_bddBelow c M ϑ j P hP hb
  have hlt := energyLogMass_lt c ϑ P h (M.ordered (Nat.lt_succ_self j))
  change rightEndpoint c M ϑ j labWidth relativeWidth P - leftEndpoint c M ϑ j P ≤ _
  rw [radialInterval_eq_Ioo c M ϑ j P h, csSup_Ioo hlt, csInf_Ioo hlt]
  simp only [rightEndpoint, h, ite_true, tsub_le_iff_right]
  rw [add_comm]
  exact min_le_right _ _

/-- Norm-dependent width requests yield norm-dependent radial profiles. -/
theorem profile_radial (P Q : Space3) (hPQ : ‖P‖ = ‖Q‖) (hWL : labWidth P = labWidth Q)
    (hWR : relativeWidth P = relativeWidth Q) :
    (profile c M ϑ j hL hR hLp hRp).value P = (profile c M ϑ j hL hR hLp hRp).value Q := by
  have hzero : P = 0 ↔ Q = 0 := by rw [← norm_eq_zero, hPQ, norm_eq_zero]
  have he : eligible c M j P ↔ eligible c M j Q :=
    and_congr (not_congr hzero) (by rw [hPQ])
  by_cases hP : eligible c M j P
  · have hQ := he.mp hP
    funext y
    by_cases h : ‖P‖ / c.mass < M.edge j
    · have h' : ‖Q‖ / c.mass < M.edge j := hPQ ▸ h
      simp only [profile, hP, hQ, ite_true, rightEndpoint, h', leftEndpoint, energyEndpoint,
        middleEnergy, endEnergy, energyLogMass, hPQ, hWL, hWR]
    · have h' : ¬ ‖Q‖ / c.mass < M.edge j := hPQ ▸ h
      simp only [profile, hP, hQ, ite_true, rightEndpoint, h', ite_false, leftEndpoint,
        energyEndpoint, middleEnergy, endEnergy, energyLogMass, hPQ, hWL]
  · rw [(profile c M ϑ j hL hR hLp hRp).absent P hP,
      (profile c M ϑ j hL hR hLp hRp).absent Q (mt he.mpr hP)]

end Profile

/-- The four-particle profile obeys the requested relative log width on
every bounded fibre, at every cell. -/
def fourProfile (c : Constants) (M : UpperMesh) (ϑ : Cutoff) (j : ℕ) : Profile c M ϑ j :=
  profile c M ϑ j (labWidth := fun _ => 1) (relativeWidth := fun _ => Real.exp (-M.edge (j+1)))
    measurable_const measurable_const (fun _ _ => zero_lt_one) (fun _ _ => Real.exp_pos _)

theorem fourProfile_width (c : Constants) (M : UpperMesh) (ϑ : Cutoff) (j : ℕ)
    (P : Space3) (hP : eligible c M j P) (hb : BddBelow (radialInterval c M ϑ j P)) :
    (fourProfile c M ϑ j).right P - (fourProfile c M ϑ j).left P ≤
      Real.exp (-M.edge (j+1)) *
        (sSup (radialInterval c M ϑ j P) - sInf (radialInterval c M ϑ j P)) :=
  profile_relativeWidth c M ϑ j _ _ _ _ P hP hb

/-- The large-count profile obeys the canonical absolute lab width. -/
def largeProfile (c : Constants) (M : UpperMesh) (ϑ : Cutoff) (j m : ℕ) : Profile c M ϑ j :=
  profile c M ϑ j (labWidth := fun _ => Real.exp (-(m : ℝ)^2)) (relativeWidth := fun _ => 1)
    measurable_const measurable_const (fun _ _ => Real.exp_pos _) (fun _ _ => zero_lt_one)

theorem largeProfile_width (c : Constants) (M : UpperMesh) (ϑ : Cutoff) (j m : ℕ)
    (P : Space3) (hP : eligible c M j P) :
    physicalEnergy c ϑ P ((largeProfile c M ϑ j m).right P) -
      physicalEnergy c ϑ P ((largeProfile c M ϑ j m).left P) ≤ Real.exp (-(m : ℝ)^2) :=
  profile_labWidth c M ϑ j _ _ _ _ P hP

theorem fourProfile_radial (c : Constants) (M : UpperMesh) (ϑ : Cutoff) (j : ℕ)
    (P Q : Space3) (h : ‖P‖ = ‖Q‖) :
    (fourProfile c M ϑ j).value P = (fourProfile c M ϑ j).value Q :=
  profile_radial c M ϑ j _ _ _ _ P Q h rfl rfl

theorem largeProfile_radial (c : Constants) (M : UpperMesh) (ϑ : Cutoff) (j m : ℕ)
    (P Q : Space3) (h : ‖P‖ = ‖Q‖) :
    (largeProfile c M ϑ j m).value P = (largeProfile c M ϑ j m).value Q :=
  profile_radial c M ϑ j _ _ _ _ P Q h rfl rfl

end QG.Scalar.Scattering.CellProfiles
