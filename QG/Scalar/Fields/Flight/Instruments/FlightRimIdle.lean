import QG.Scalar.Fields.Flight.Instruments.FlightRimActive
import QG.Scalar.Fields.Flight.Instruments.FlightUniformIdle

/-! Uniform active rim comparisons after adjoining an idle factor. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Witness Recognition Canonical.Stations QG.Scalar.Measurements.Stations
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {χ : Test} {b : ℝ} {H : Harmonics}
  {D : Canonical.PilotSettings.Design} {K : Set Amp} {m : ℕ}

private structure RimIdleSetting (w : Field x) (P : Prior e χ b H)
    (D : Canonical.PilotSettings.Design) (K : Set Amp) (m : ℕ) (l : ℝ) where
  N : ℕ
  C₀ : ℝ
  plan : PilotPlan w P N l C₀
  mark : P.box
  station : Fin 6
  record : ScalarModel.Stations.Record
  design_eq : plan.design = D
  levels_le : (plan.arms station record).P ≤ m
  rim : ∃ f y p, plan.sites station record = .rim f y p
  date : ℝ
  active : date ∈ tsupport (plan.arms station record).h
  axis_mem : (plan.arms station record).axis date ∈ K

private def rimIdlePhysical {P : Prior e χ b H} (l : ℝ)
    (j : RimIdleSetting w P D K m l) : Op x.H :=
  let a := j.plan.arms j.station j.record
  let U := (entrance w (P.z j.mark.val) l).trans (x.wait (l*j.date))
  pullOp U (a.cut j.date * a.generator j.date * a.cut j.date)

private def rimIdleReturned {P : Prior e χ b H} (S : History → Tangent) (l : ℝ)
    (j : RimIdleSetting w P D K m l) : Op x.H :=
  let a := j.plan.arms j.station j.record
  stationRimField D w (Real.sqrt a.P) (returnedAxis S P a j.mark.val j.date)

private theorem compact_idle_comparison {O J Y : Hilbert} (Q : Split O J Y)
    {α : ℝ → Type*} (F G : ∀ l, α l → Op O) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ l j, ‖F l j - G l j‖ ≤ M)
    (hPoint : ∀ v, ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ j, ‖F l j v - G l j v‖ ≤ ε)
    {V : Set Y.E} (hV : IsCompact V) :
    ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ j, ∀ v ∈ V,
      ‖Q.left.pull (F l j) v - Q.left.pull (G l j) v‖ ≤ ε := by
  intro ε hε
  have hM₁ : 0 < M + 1 := by positivity
  let δ := (ε / 2) / (M + 1)
  have hδ : 0 < δ := div_pos (half_pos hε) hM₁
  have hRadius : (M + 1) * δ = ε / 2 := by
    dsimp only [δ]
    field_simp [hM₁.ne']
  obtain ⟨E, _, hE, hCover⟩ := hV.finite_cover_balls hδ
  have hCenters : ∀ᶠ l in atTop, ∀ u ∈ E, ∀ j,
      ‖Q.left.pull (F l j) u - Q.left.pull (G l j) u‖ ≤ ε / 2 :=
    (eventually_all_finite hE).mpr fun u _ =>
      flight_uniform_idle Q F G hBound hPoint u _ (half_pos hε)
  filter_upwards [hCenters] with l hl j v hv
  obtain ⟨u, hu, huv⟩ : ∃ u ∈ E, ‖v - u‖ < δ := by
    simpa only [mem_iUnion, Metric.mem_ball, dist_eq_norm, exists_prop] using hCover hv
  let T := Q.left.pull (F l j - G l j)
  have hT : ‖T‖ ≤ M + 1 :=
    (pullNorm Q.left.toOperation _).trans ((hBound l j).trans (by linarith))
  have hMove : ‖T (v - u)‖ ≤ ε / 2 :=
    ((T.le_of_opNorm_le hT _).trans (mul_le_mul_of_nonneg_left huv.le hM₁.le)).trans_eq hRadius
  have hCenter : ‖T u‖ ≤ ε / 2 := by
    simpa only [T, map_sub, sub_apply] using hl u hu j
  calc
    _ = ‖T v‖ := by simp only [T, map_sub, sub_apply]
    _ = ‖T (v - u) + T u‖ := by rw [← map_add, sub_add_cancel]
    _ ≤ ε / 2 + ε / 2 := (norm_add_le _ _).trans (add_le_add hMove hCenter)
    _ = ε := add_halves ε

theorem flight_rim_idle {c : Constants} {x : Realized c} {w : Field x}
    {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
    {b τ : ℝ} {p : Param} {B : SeedBox e hχ b τ p} {K : Set Amp}
    (h : FlightLines w S B K) (hv : ∀ f ∈ K, Amplitude f)
    (hτ : 0 < τ) {C : ℝ} {H : Harmonics}
    (A : ∀ θ ∈ Metric.closedBall p B.r, Canonical.Null.Inverse H (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8)
    (D : Canonical.PilotSettings.Design) (m : ℕ)
    {J Y : Hilbert} (Q : Split x.H J Y)
    {V : Set Y.E} (hV : IsCompact V) :
    let P := B.prior hτ A I hI
    ∃ M ≥ (0:ℝ),
    ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ {N : ℕ} {C₀ : ℝ} (T : PilotPlan w P N l C₀)
      (β : P.box) (i : Fin 6) (r : ScalarModel.Stations.Record),
      T.design = D → (T.arms i r).P ≤ m →
      ∀ {f y p}, T.sites i r = .rim f y p →
      ∀ s ∈ tsupport (T.arms i r).h, (T.arms i r).axis s ∈ K →
        let a := T.arms i r
        let U := (entrance w (P.z β.val) l).trans (x.wait (l*s))
        let X := Q.left.pull (pullOp U (a.cut s * a.generator s * a.cut s))
        let Z := Q.left.pull (stationRimField D w (Real.sqrt a.P) (returnedAxis S P a β.val s))
        ‖X‖ ≤ M ∧ ∀ v ∈ V, ‖X v - Z v‖ ≤ ε ∧ ‖(X^2) v - (Z^2) v‖ ≤ ε := by
  intro P
  let α := RimIdleSetting w P D K m
  let X : ∀ l, α l → Op x.H := rimIdlePhysical
  let Z : ∀ l, α l → Op x.H := rimIdleReturned S
  have hStrong (v : x.H.E) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ l in atTop, ∀ j : α l, ‖X l j v - Z l j v‖ ≤ ε ∧
        ‖(X l j ^ 2) v - (Z l j ^ 2) v‖ ≤ ε := by
    have hLevel (k : Fin m) : ∀ᶠ l in atTop, ∀ j : α l,
        (j.plan.arms j.station j.record).P = k.val + 1 →
        ‖X l j v - Z l j v‖ ≤ ε ∧ ‖(X l j ^ 2) v - (Z l j ^ 2) v‖ ≤ ε := by
      filter_upwards [flight_rim_active h hv hτ A I hI D (k.val + 1) (Nat.succ_pos _)
        (isCompact_singleton (x := v)) ε hε] with l hl j hj
      obtain ⟨f, y, p, hSite⟩ := j.rim
      exact hl j.plan j.mark j.station j.record j.design_eq hj hSite
        j.date j.active j.axis_mem v (mem_singleton v)
    filter_upwards [eventually_all.mpr hLevel] with l hl j
    have hPos := (j.plan.arms j.station j.record).levels_positive
    have hLe := j.levels_le
    let k : Fin m := ⟨(j.plan.arms j.station j.record).P - 1, by omega⟩
    exact hl k j (by dsimp only [k]; omega)
  have hSat := (D.saturationSmooth 0).continuous
  obtain ⟨B₀, hB₀⟩ := D.saturationCompact.exists_bound_of_continuous hSat
  have hB₀pos : 0 ≤ B₀ := (norm_nonneg _).trans (hB₀ 0)
  let M := Real.sqrt (m : ℝ) * B₀
  have hM : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) hB₀pos
  have hNorm (l : ℝ) (j : α l) : ‖X l j‖ ≤ M ∧ ‖Z l j‖ ≤ M := by
    let a := j.plan.arms j.station j.record
    let d := Real.sqrt a.P
    have hd : 1 ≤ d := Real.one_le_sqrt.mpr (by exact_mod_cast a.levels_positive)
    have hd₀ : 0 ≤ d := zero_le_one.trans hd
    have hdM : d * B₀ ≤ M :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast j.levels_le)) hB₀pos
    have hAbs (r : ℝ) : |D.saturation r| ≤ B₀ := by
      simpa only [Real.norm_eq_abs] using hB₀ r
    refine ⟨?_, (stationRimField_bound D w hd hAbs _).2.trans hdM⟩
    obtain ⟨f, y, p, hSite⟩ := j.rim
    have hWindow := (j.plan.limits.2.2 j.station j.record).2.2
    unfold Window at hWindow
    obtain ⟨_, _, _, _, _, hWindow⟩ := hWindow
    rw [hSite] at hWindow
    obtain ⟨_, hCut, _, _, _, _, hGenerator, _⟩ := hWindow
    let φ (r : ℝ) : ℂ := ↑(d * D.saturation (r/d))
    have hφ (r : ℝ) : ‖φ r‖ ≤ d * B₀ := by
      simpa only [φ, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hd₀] using
        mul_le_mul_of_nonneg_left (hAbs (r/d)) hd₀
    have hBorel : IsBoundedBorel φ :=
      ⟨(Complex.continuous_ofReal.comp
        (continuous_const.mul (hSat.comp (continuous_id.div_const d)))).measurable, d * B₀, hφ⟩
    let F := (w.Φ (dilate l (a.axis j.date))).bounded φ
    let U := (entrance w (P.z j.mark.val) l).trans (x.wait (l*j.date))
    have hSpec : ‖F‖ ≤ d * B₀ :=
      boundedNorm _ hBorel (mul_nonneg hd₀ hB₀pos) hφ
    dsimp only [X, rimIdlePhysical]
    rw [hCut j.date, one_mul, mul_one, hGenerator j.date, j.design_eq]
    change ‖pullOp U F‖ ≤ M
    rw [← rotationPull U F]
    exact (pullNorm (rotation U).toOperation F).trans (hSpec.trans hdM)
  have hDiff (l : ℝ) (j : α l) : ‖X l j - Z l j‖ ≤ M + M :=
    (norm_sub_le _ _).trans (add_le_add (hNorm l j).1 (hNorm l j).2)
  have hSq (F : Op x.H) (hF : ‖F‖ ≤ M) : ‖F ^ 2‖ ≤ M ^ 2 := by
    rw [pow_two, pow_two]
    exact (norm_mul_le _ _).trans (mul_le_mul hF hF (norm_nonneg _) hM)
  have hDiffSq (l : ℝ) (j : α l) : ‖X l j ^ 2 - Z l j ^ 2‖ ≤ M ^ 2 + M ^ 2 :=
    (norm_sub_le _ _).trans (add_le_add (hSq _ (hNorm l j).1) (hSq _ (hNorm l j).2))
  have hLinear := compact_idle_comparison Q X Z (add_nonneg hM hM) hDiff
    (fun v ε hε => (hStrong v ε hε).mono fun _ hl j => (hl j).1) hV
  have hSquare := compact_idle_comparison Q (fun l j => X l j ^ 2) (fun l j => Z l j ^ 2)
    (add_nonneg (sq_nonneg M) (sq_nonneg M)) hDiffSq
    (fun v ε hε => (hStrong v ε hε).mono fun _ hl j => (hl j).2) hV
  refine ⟨M,hM,?_⟩
  intro ε hε
  filter_upwards [hLinear ε hε, hSquare ε hε] with l hl hls
    N C₀ T β i r hDesign hLevels f y p hSite s hs hAxis
  let j : α l := ⟨N, C₀, T, β, i, r, hDesign, hLevels, ⟨f, y, p, hSite⟩, s, hs, hAxis⟩
  refine ⟨(pullNorm Q.left.toOperation _).trans (hNorm l j).1,?_⟩
  intro v hv'
  change ‖Q.left.pull (X l j) v - Q.left.pull (Z l j) v‖ ≤ ε ∧
    ‖(Q.left.pull (X l j) ^ 2) v - (Q.left.pull (Z l j) ^ 2) v‖ ≤ ε
  simpa only [pow_two, stationLeft_mul] using And.intro (hl j v hv') (hls j v hv')

end QG.Scalar.Fields
