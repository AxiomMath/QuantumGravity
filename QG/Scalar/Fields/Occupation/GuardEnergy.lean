import QG.Scalar.Fields.Occupation.GuardCut
import QG.Scalar.Fields.Occupation.SpatialBlocks
import QG.Scalar.Fields.Occupation.SpatialEnergy

/-! The compressed input column and its surviving rounded support. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ComplexOrder
namespace QG.Scalar.Fields
open ScalarModel BH Boson Recognition Spectral

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
  {g : Guard.Cut x s J} {P G : Op x.H}

theorem roundedRatio_joint (S : Sectors x.H) {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    jointMultiplier c s S (((roundedRatioObservable c).spectral S).P B) := by
  intro n
  refine ⟨fun p _ _ _ => if (p.1, p.2.1) ∈ B then 1 else 0, fun v => ?_⟩
  filter_upwards [(roundedRatioObservable c).spectral_event S B hB n v] with k hk
  rw [hk]
  funext l
  change (if (Guard.A c k, Guard.B c k) ∈ B then S.wave n v k else 0) l =
    (if (Guard.A c k, Guard.B c k) ∈ B then 1 else 0) * S.wave n v k l
  split <;> simp

theorem roundedRatio_fst (S : Sectors x.H) {B : Set ℝ} (hB : MeasurableSet B) :
    ((roundedRatioObservable c).spectral S).P (Prod.fst ⁻¹' B) =
      ((roundedObservable c).spectral S).P B := by
  apply ContinuousLinearMap.ext
  intro v
  apply S.ext
  intro n
  filter_upwards [(roundedRatioObservable c).spectral_event S _ (measurable_fst hB) n v,
    (roundedObservable c).spectral_event S B hB n v] with k h₁ h₂
  exact h₁.trans h₂.symm

/-- Both guard columns commute with every event of the joint rounded energy and ratio. -/
theorem guard_joint_events (S : Sectors x.H) (hM : selectorCommutes c s S g.M)
    (hPg : g.Pg = sharpProjection c s g.base J S * tripleGate g.M)
    (hguard : g.guardOp = smoothMask c s g.base J g.steps S * tripleSwitch g.steps g.M)
    (hP : P = numberCountProjection c S * g.Pg)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    let E := ((roundedRatioObservable c).spectral S).P B
    Commute E P ∧ Commute E g.guardOp := by
  dsimp only
  have hj := roundedRatio_joint (c := c) (s := s) S hB
  rw [hP, hPg, hguard]
  exact ⟨(hj.commute (count_joint c s S)).mul_right
      ((hj.commute (sharp_joint c s g.base J S)).mul_right (hM.gate hj)),
    (hj.commute (smooth_joint c s g.base J g.steps S)).mul_right (hM _ hj (triple_borel g.steps))⟩

/-- Only the part of the sharp guard depending on the two conserved sums is used
by the compressed input after spatial localization. -/
def retainedRounded (base : ℝ) : Set (ℝ × ℝ) :=
  {p | base ≤ p.1 ∧ 1 + p.2 ≤ p.1 ^ (3/4 : ℝ)}

theorem retainedRounded_measurable (base : ℝ) : MeasurableSet (retainedRounded base) :=
  (measurableSet_le measurable_const measurable_fst).inter (measurableSet_le
    (measurable_const.add measurable_snd) (measurable_fst.pow_const _))

theorem guard_region_retained (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    ((roundedRatioObservable c).spectral S).P (retainedRounded g.base) * g.Pg = g.Pg := by
  apply ContinuousLinearMap.ext
  intro v
  apply S.ext
  intro n
  have hw := g.region.2.2 v n
  rw [hF] at hw
  change ∀ᵐ k ∂volume, S.wave n (g.Pg v) k =
    if Guard.sharp c s g.base J k then S.wave n (g.M.P (Ici 1) v) k else 0 at hw
  filter_upwards [(roundedRatioObservable c).spectral_event S _
    (retainedRounded_measurable g.base) n (g.Pg v), hw] with k hk hv
  rw [mul_apply_eq_comp, hk, hv]
  by_cases hs : Guard.sharp c s g.base J k
  · rw [ite_eq_left hs, ite_eq_left (show (roundedRatioObservable c).value n k ∈ retainedRounded g.base
      from ⟨hs.1, hs.2.1⟩)]
  · rw [ite_eq_right hs]
    split <;> rfl

theorem retained_wave (S : Sectors x.H) {base : ℝ} {v : x.H.E}
    (hv : ((roundedRatioObservable c).spectral S).P (retainedRounded base) v = v)
    (n : ℕ) :
    ∀ᵐ k ∂volume, (Guard.A c k, Guard.B c k) ∉ retainedRounded base → S.wave n v k = 0 := by
  filter_upwards [(roundedRatioObservable c).spectral_event S _
    (retainedRounded_measurable base) n v] with k hk h
  rwa [hv, ite_eq_right (show (roundedRatioObservable c).value n k ∉ retainedRounded base from h)] at hk

/-- The ordered spatial input column is contractive, preserves the joint support,
and is unchanged by a further initial application of the first projection. -/
theorem guard_input_column (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hP : Guard.first g P) (hG : Guard.localizer g G)
    (hg0 : 0 ≤ g.guardOp) (hg1 : g.guardOp ≤ g.Pg)
    (hc : Commute (((roundedRatioObservable c).spectral S).P (retainedRounded g.base)) G) :
    let T := G * g.guardOp * P
    ‖P‖ ≤ 1 ∧ ‖T‖ ≤ 1 ∧ T * P = T ∧ star T * T ≤ P ∧
      ((roundedRatioObservable c).spectral S).P (retainedRounded g.base) * T = T := by
  let T := G * g.guardOp * P
  have hp : IsStarProjection P := ⟨hP.2.1, hP.1⟩
  have hpg : IsStarProjection g.Pg := ⟨g.region.2.1, g.region.1⟩
  have hng : ‖g.guardOp‖ ≤ 1 :=
    (CStarAlgebra.norm_le_norm_of_le_of_nonneg hg1 hg0).trans hpg.norm_le
  have hnG := (CStarAlgebra.norm_le_one_iff_of_nonneg G hG.2.1).2 hG.2.2.1
  have hn : ‖T‖ ≤ 1 := (norm_mul_le _ _).trans (by
    have hu : ‖G * g.guardOp‖ ≤ 1 := (norm_mul_le _ _).trans (by
      simpa using mul_le_mul hnG hng (norm_nonneg _) zero_le_one)
    simpa using mul_le_mul hu hp.norm_le (norm_nonneg _) zero_le_one)
  have hTP : T * P = T := by dsimp only [T]; rw [mul_assoc, hP.2.1]
  have hpos : 0 ≤ star T * T := star_mul_self_nonneg _
  have hnorm : ‖star T * T‖ ≤ 1 := (norm_mul_le _ _).trans (by
    rw [norm_star]
    simpa using mul_le_mul hn hn (norm_nonneg T) zero_le_one)
  have hPT : P * (star T * T) = star T * T := by
    have hs := congrArg star hTP
    rw [star_mul, hp.isSelfAdjoint.star_eq] at hs
    rw [← mul_assoc, hs]
  refine ⟨hp.norm_le, hn, hTP, supported_le_projection ⟨hP.1, hP.2.1⟩ hPT hpos hnorm, ?_⟩
  let E := ((roundedRatioObservable c).spectral S).P (retainedRounded g.base)
  have he : E * g.guardOp = g.guardOp := by
    calc
      E * g.guardOp = E * (g.Pg * g.guardOp) := congrArg (E * ·) g.switches.2.1.symm
      _ = g.guardOp := by
        rw [← mul_assoc, show E * g.Pg = g.Pg from guard_region_retained S hF, g.switches.2.1]
  have hc' : Commute E G := hc
  change E * (G * g.guardOp * P) = _
  rw [← mul_assoc, ← mul_assoc E G, hc'.eq, mul_assoc G E, he]

/-- A sharp/smooth/spatial input on the installed sectors, with the exact
rounded support and event commutation needed to assemble its form. -/
structure GuardInput (S : Sectors x.H) (g : Guard.Cut x s J) (P G : Op x.H) : Prop where
  first : Guard.first g P
  localizer : Guard.localizer g G
  rounded : g.a = (roundedObservable c).spectral S
  normP : ‖P‖ ≤ 1
  normInput : ‖G * g.guardOp * P‖ ≤ 1
  square_le : star (G * g.guardOp * P) * (G * g.guardOp * P) ≤ P
  retained : ((roundedRatioObservable c).spectral S).P (retainedRounded g.base) *
    (G * g.guardOp * P) = G * g.guardOp * P
  events : ∀ E, MeasurableSet E → Commute P (g.a.P E) ∧ Commute (G * g.guardOp * P) (g.a.P E)

theorem guardInput_exists (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {base : ℝ} (hs : 0 < s.floor) (hb : 2 * r s.floor ≤ base) (hJ : 0 < J) :
    ∃ (g : Guard.Cut x s J) (P G : Op x.H), GuardInput S g P G ∧
      g.base = base ∧ g.steps = guardSteps ∧ g.w = selectorWeight := by
  obtain ⟨g,P,hP,hbase,hsteps,hw,ha,hM,hpos,hle,hPg,hguard,hP'⟩ :=
    guard_cut_with_projections S hF hs hb hJ
  obtain ⟨G,hG,hGc⟩ := spatialLocalizer_exists_with_roundedRatio g S hF ha
  obtain ⟨hnP,hnT,_,hTT,hret⟩ := guard_input_column S hF hP hG hpos hle
    (hGc _ (retainedRounded_measurable g.base))
  refine ⟨g,P,G,⟨hP,hG,ha,hnP,hnT,hTT,hret,?_⟩,hbase,hsteps,hw⟩
  intro E hE
  have ⟨hp,hg⟩ := guard_joint_events S hM
    (show g.Pg = sharpProjection c s g.base J S * tripleGate g.M by rw [hbase]; exact hPg)
    (show g.guardOp = smoothMask c s g.base J g.steps S * tripleSwitch g.steps g.M by
      rw [hsteps,hbase]; exact hguard) hP' (measurable_fst hE)
  have hc := hGc (Prod.fst ⁻¹' E) (measurable_fst hE)
  rw [roundedRatio_fst S hE] at hp hg hc
  rw [ha]
  exact ⟨hp.symm, ((hc.mul_right hg).mul_right hp).symm⟩

theorem GuardInput.price_domain (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : GuardInput S g P G) {v : x.H.E} (hv : v ∈ x.F.energy.root.domain) :
    P v ∈ x.F.energy.root.domain ∧ (G * g.guardOp * P) v ∈ x.F.energy.root.domain := by
  have hc (E : Set ℝ) (hE : MeasurableSet E) := h.events E hE
  simp_rw [h.rounded] at hc
  exact ⟨(commuting_contraction_freePrice S hF P h.normP (fun E hE => (hc E hE).1) hv).1,
    (commuting_contraction_freePrice S hF _ h.normInput (fun E hE => (hc E hE).2) hv).1⟩

theorem GuardInput.wave_retained (S : Sectors x.H) (h : GuardInput S g P G) (v : x.H.E) (n : ℕ) :
    ∀ᵐ k ∂volume, ¬ (g.base ≤ Guard.A c k ∧ 1 + Guard.B c k ≤ Guard.A c k ^ (3/4 : ℝ)) →
      S.wave n ((G * g.guardOp * P) v) k = 0 :=
  retained_wave S (DFunLike.congr_fun h.retained v) n

theorem GuardInput.free_support (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : GuardInput S g P G) (v : x.H.E) :
    ∀ᵐ e ∂x.F.energy.law ((G * g.guardOp * P) v), g.base ≤ e / c.mass := by
  apply freeEnergy_support S hF _ (B := Ici g.base) measurableSet_Ici
  intro n
  refine (h.wave_retained S v n).mono fun k hk hn => hk (fun hp => hn ?_)
  exact hp.1.trans (guardA_bounds c k).2.1

theorem freeLowWindow_borel (c : Constants) (s : Schedule) :
    IsBoundedBorel (fun e => (s.lowχ (e / c.mass) : ℂ)) := by
  refine ⟨((s.inactive.2.1 0).continuous.measurable.comp
    (measurable_id.div_const c.mass)).complex_ofReal, 1, fun e => ?_⟩
  let d := e / c.mass
  by_cases hd : 0 ≤ d
  · have hs := s.inactive.2.2.2.2 d hd
    have hm : 0 ≤ ∑' j, s.χ j d ^ 2 := tsum_nonneg (fun j => sq_nonneg (s.χ j d))
    rw [hs.tsum_eq] at hm
    change ‖(s.lowχ d : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs, one_pow]
    linarith
  · have hr : 0 < r s.floor := by unfold r; positivity
    have he := s.inactive.2.2.1 d (by linarith)
    change ‖(s.lowχ d : ℂ)‖ ≤ 1
    simp [he]

theorem GuardInput.low_window_zero (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : GuardInput S g P G) (v : x.H.E) :
    freeWindow x s.lowχ ((G * g.guardOp * P) v) = 0 := by
  unfold freeWindow
  exact graphUnique (graphBounded _ (freeLowWindow_borel c s) _)
    ((graphZero _ (freeLowWindow_borel c s).1).mpr ((h.free_support S hF v).mono fun e he => by
      change (s.lowχ (e / c.mass) : ℂ) = 0
      rw [s.inactive.2.2.2.1 (e / c.mass) (g.high.2.1.trans he), Complex.ofReal_zero]))

end QG.Scalar.Fields
