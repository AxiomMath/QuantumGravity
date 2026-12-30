import QG.Scalar.Fields.Returns.Closing.RareReturnWickStone
import QG.Scalar.Fields.Returns.Closing.RareReturnWickProduct

/-! Propagating weighted insertion estimates to the transported Wick columns. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Boson.WickForm

open ScalarModel Recognition QG.Spectral Removal

variable {H : Hilbert}

/-- Norm bounds on the three regularized operators sufficient for Wick
insertion and propagation on each shifted graph. -/
def GraphControl (P : WickForm) (S : Sectors H) (B : WhiteBasis) (E : Spectrum H)
    (K : ℕ → ℝ) : Prop :=
  ∀ m, ∃ T U Q : Op H, ‖T‖ ≤ K m ∧ ‖U‖ ≤ K m ∧ ‖Q‖ ≤ K m ∧
    (∀ v, Graph (P.stoneSpectrum S B).operator (graphInverse E 1 v) (T v)) ∧
    (∀ v, T (graphInverse E m v) = graphInverse E m (U v)) ∧
    (∀ v, T (graphInverse E m v) - graphInverse E m (T v) =
      graphInverse E m (Q (graphInverse E 1 v)))

variable {P : WickForm} {S : Sectors H} {B : WhiteBasis} {E : Spectrum H} {K : ℕ → ℝ}

theorem GraphControl.nonneg (h : GraphControl P S B E K) (m : ℕ) : 0 ≤ K m := by
  obtain ⟨T, _, _, hT, _⟩ := h m
  exact (norm_nonneg T).trans hT

/-- A single insertion loses one order of the shifted energy graph. -/
theorem GraphControl.insert_bound (h : GraphControl P S B E K)
    (hE : E.nonnegative) (m : ℕ) {v u y : H.E}
    (hu : Graph (E.power ((m+1 : ℕ) : ℝ)) v u) (hy : Graph (P.stoneSpectrum S B).operator v y) :
    E.graphBound m y (K m * ‖u‖) := by
  obtain ⟨T, U, _, _, hU, _, hT, hTU, _⟩ := h m
  have hv := (graphInverse_iff hE (m+1) _ _).mp hu
  rw [Nat.add_comm, graphInverse_add hE] at hv
  have hyEq : y = T (graphInverse E m u) :=
    graphUnique (hv ▸ hy) (hT _)
  rw [hyEq, hTU]
  exact ⟨U u, (graphInverse_iff hE m _ _).mpr rfl,
    (U.le_opNorm u).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))⟩

/-- The graph bound is exponential only in the propagation date times the
norm of the controlled commutator. -/
theorem GraphControl.action_bound (h : GraphControl P S B E K) (hE : E.nonnegative)
    (m : ℕ) (t : ℝ) {v y : H.E} (hy : Graph (E.power m) v y) :
    E.graphBound m (P.action S B t v) (Real.exp (K m * |t|) * ‖y‖) := by
  by_cases hm : m = 0
  · subst m
    rw [Nat.cast_zero, powerZero] at hy
    refine ⟨P.action S B t v, ?_, ?_⟩
    · rw [Nat.cast_zero, powerZero]
    · rw [LinearIsometryEquiv.norm_map, hy]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg (h.nonneg 0) (abs_nonneg t)))
  obtain ⟨T, _, Q, _, _, hQ, hT, _, hComm⟩ := h m
  obtain ⟨u, hu, hn⟩ := propagate_inverse hE (P.stone_action S B) (P.group S B)
    m (Nat.pos_of_ne_zero hm) T Q hT hComm t y
  rw [(graphInverse_iff hE m v y).mp hy]
  refine ⟨u, (graphInverse_iff hE m _ _).mpr hu, hn.trans ?_⟩
  gcongr

theorem GraphControl.smooth_insert {ι : Type} [TopologicalSpace ι] {v : ι → H.E}
    (h : GraphControl P S B E K) (hE : E.nonnegative) (hv : SmoothFamily E v) :
    ∃ y : ι → H.E, SmoothFamily E y ∧ ∀ i, Graph (P.stoneSpectrum S B).operator (v i) (y i) := by
  obtain ⟨T, _, _, _, _, _, hT, _, _⟩ := h 0
  obtain ⟨u, hc, hu⟩ := hv 1
  let y (i : ι) := T (u i)
  have hy (i : ι) : Graph (P.stoneSpectrum S B).operator (v i) (y i) := by
    rw [(graphInverse_iff hE 1 _ _).mp (hu i)]
    exact hT _
  refine ⟨y, smooth_of_bounds hE (T.continuous.comp hc) ?_, hy⟩
  intro m
  obtain ⟨p, hp, hgraph⟩ := hv (m+1)
  refine ⟨fun i => K m * ‖p i‖, hp.norm.const_mul _, fun i => ?_⟩
  exact h.insert_bound hE m (hgraph i) (hy i)

theorem GraphControl.smooth_action {ι : Type} [TopologicalSpace ι] {v : ι → H.E} {t : ι → ℝ}
    (h : GraphControl P S B E K) (hE : E.nonnegative) (ht : Continuous t)
    (hv : SmoothFamily E v) :
    SmoothFamily E (fun i => P.action S B (t i) (v i)) := by
  have hc : Continuous fun i => P.action S B (t i) (v i) := by
    apply continuous_iff_continuousAt.mpr
    intro i
    exact unitary_tendsto_apply (U := fun j => P.action S B (t j))
      (V := P.action S B (t i)) (fun w => ((P.continuous_action S B w).comp ht).tendsto i)
      (hv.continuous.tendsto i)
  refine smooth_of_bounds hE hc ?_
  intro m
  obtain ⟨u, hu, hgraph⟩ := hv m
  refine ⟨fun i => Real.exp (K m * |t i|) * ‖u i‖, ?_, fun i => h.action_bound hE m _ (hgraph i)⟩
  exact ((continuous_abs.comp ht).const_mul _).rexp.mul hu.norm

end QG.Boson.WickForm

namespace QG.Boson.Shear

open ScalarModel

/-- Realize each quadratic Wick factor from a weighted amplitude on one
fixed energy scale. The constants can depend on the graph order and scale. -/
theorem quadratic_graphControl {H : Hilbert} {c : Constants} {E : Spectrum H}
    (A : Shear c) (S : Sectors H) (B : WhiteBasis) (hE : PowerScale S c.hbar E) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧
      ∀ f : Amp, Amplitude f → Amplitude (weightAmp (labelWeight 0) f) →
        (A.form (shift f)).quadraticPart.GraphControl S B E
          (fun m => C m * normAmp (weightAmp (labelWeight 0) f)) := by
  choose C hC hEstimate using fun m => A.wick_quadratic_graph_estimates S B hE m
  exact ⟨C, hC, fun f hf hw m => hEstimate m f hf hw⟩

end QG.Boson.Shear

namespace QG.Scalar.Fields

open ScalarModel Recognition Boson QG.Spectral MeasureTheory

private theorem smooth_const_of_powers {H : Hilbert} {E : Spectrum H} {v : H.E}
    (hv : ∀ m : ℕ, v ∈ (E.power m).domain) : SmoothFamily E (fun _ : ℝ => v) :=
  fun m => ⟨fun _ => E.power m ⟨v, hv m⟩, continuous_const, fun _ => ⟨hv m, rfl⟩⟩

private theorem smooth_fixed_free {H : Hilbert} {h : ℝ} (F : Fock H h) (t : ℝ)
    {v : ℝ → H.E} (hv : SmoothFamily F.energy v) :
    SmoothFamily F.energy (fun s => F.free t (v s)) := by
  intro m
  obtain ⟨y, hy, hg⟩ := hv m
  exact ⟨fun s => F.free t (y s), (F.free t).continuous.comp hy,
    fun s => boundedPreserves (powerMeas m) (forwardBB h t) (hg s)⟩

/-- With actual normal-form realizations for the two Wick factors the
freely transported product has a strong second derivative continuous in
the half-order energy graph. Its norm uses orders one through three of the
two realization bounds. -/
theorem rareReturn_quadratic_product_half_graph {H : Hilbert} {h : ℝ}
    (S : Sectors H) (B : WhiteBasis) (P Q : WickForm) (K₁ K₂ : ℕ → ℝ)
    (hh : 0 < h) (t : ℝ)
    (hP : WickForm.GraphControl P S B (S.fock h).energy K₁)
    (hQ : WickForm.GraphControl Q S B (S.fock h).energy K₂) :
    let E := (S.fock h).energy
    let w := fun b => Q.action S B b ((S.fock h).free t (P.action S B b S.vac))
    ∃ v₁ v₂ y : ℝ → H.E,
      (∀ b, HasDerivAt w (v₁ b) b) ∧ (∀ b, HasDerivAt v₁ (v₂ b) b) ∧
      Continuous v₂ ∧ Continuous y ∧ (∀ b, Graph (E.power (1/2)) (v₂ b) (y b)) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ m ≤ 3, K₁ m ≤ M) → (∀ m ≤ 3, K₂ m ≤ M) →
        ∀ b, ‖y b‖ ≤ 4 * M^2 * Real.exp (2 * M * |b|) * ‖S.vac‖ := by
  let F := S.fock h
  let E := F.energy
  have hE : E.nonnegative := (S.energyScale hh).nonnegative
  have hVac : SmoothFamily E (fun _ : ℝ => S.vac) := (S.energyScale hh).vacuum
  obtain ⟨y, hyS, hy⟩ := hP.smooth_insert hE hVac
  obtain ⟨z, hzS, hz⟩ := hP.smooth_insert hE hyS
  have hyC : SmoothFamily E (fun _ : ℝ => y 0) :=
    smooth_const_of_powers (fun m => hyS.mem_power hE m 0)
  have hzC : SmoothFamily E (fun _ : ℝ => z 0) :=
    smooth_const_of_powers (fun m => hzS.mem_power hE m 0)
  have h₀ := smooth_fixed_free F t (hP.smooth_action hE continuous_id hVac)
  have h₁ := smooth_fixed_free F t (hP.smooth_action hE continuous_id hyC)
  have h₂ := smooth_fixed_free F t (hP.smooth_action hE continuous_id hzC)
  obtain ⟨a, haS, ha⟩ := hQ.smooth_insert hE h₀
  obtain ⟨a₁, h₁S, ha₁⟩ := hQ.smooth_insert hE h₁
  obtain ⟨a₂, h₂S, ha₂⟩ := hQ.smooth_insert hE haS
  let V := (freeOrbit F hh).V (-t, 0)
  have hV (v : H.E) : V v = F.free t v := translations_time F t v
  have hProd := rareReturn_transported_product_second (P.stone_action S B) (Q.stone_action S B)
    (Q.continuous_action S B) V (hy 0) (hz 0)
    (fun b => by simpa only [hV, id_eq] using ha b)
    (fun b => by simpa only [hV, id_eq] using ha₁ b) ha₂
    h₁S.continuous
  simp only [hV] at hProd
  obtain ⟨d₁, d₂⟩ := hProd
  have hS := (hQ.smooth_action hE continuous_id ((h₂S.add (h₁S.const_smul 2)).add h₂)).const_smul (-1)
  obtain ⟨g, hg, hgraph⟩ := hS.power hE (by norm_num : (0 : ℝ) ≤ 1/2)
  refine ⟨_, _, g, d₁, d₂, ?_, hg, ?_, ?_⟩
  · simpa only [neg_one_smul, id_eq] using hS.continuous
  · simpa only [neg_one_smul, id_eq] using hgraph
  intro M hM hK₁ hK₂ b
  let R := Real.exp (M * |b|)
  have hR : 0 ≤ R := Real.exp_nonneg _
  have insert {X : WickForm} {K : ℕ → ℝ} (hX : X.GraphControl S B E K)
      {m : ℕ} {v w : H.E} {N : ℝ} (hK : K m ≤ M)
      (hv : E.graphBound ((m + 1 : ℕ) : ℝ) v N)
      (hw : Graph (X.stoneSpectrum S B).operator v w) : E.graphBound m w (M * N) := by
    obtain ⟨v', hv', hn⟩ := hv
    obtain ⟨w', hw', hb⟩ := hX.insert_bound hE m hv' hw
    exact ⟨w', hw', hb.trans (mul_le_mul hK hn (norm_nonneg _) hM)⟩
  have flow {X : WickForm} {K : ℕ → ℝ} (hX : X.GraphControl S B E K)
      {m : ℕ} {v : H.E} {N : ℝ} (hK : K m ≤ M) (hv : E.graphBound m v N) :
      E.graphBound m (X.action S B b v) (R * N) := by
    obtain ⟨v', hv', hn⟩ := hv
    obtain ⟨w, hw, hb⟩ := hX.action_bound hE m b hv'
    exact ⟨w, hw, hb.trans (mul_le_mul (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hK (abs_nonneg _))) hn (norm_nonneg _) hR)⟩
  have free {m : ℕ} {v : H.E} {N : ℝ} (hv : E.graphBound m v N) :
      E.graphBound m (F.free t v) N := by
    obtain ⟨v', hv', hn⟩ := hv
    refine ⟨F.free t v', boundedPreserves (powerMeas m) (forwardBB h t) hv', ?_⟩
    rw [← hV, V.norm_map]
    exact hn
  have vac : E.graphBound (↑(3 : ℕ)) S.vac ‖S.vac‖ := by
    refine ⟨S.vac, ?_, le_rfl⟩
    change Graph (F.energy.power (↑(3 : ℕ))) F.o F.o
    rw [charge_power]
    refine (graphCongr _ ((powerMeas (↑(3 : ℕ))).comp measurable_fst) bbOne.1 ?_).mpr
      (graphOne _ _)
    filter_upwards [vacuum_charge_ae F] with p hp
    simp [hp, powerSymbol]
  have hyB := insert hP (hK₁ 2 (by decide)) vac (hy 0)
  have hzB := insert hP (hK₁ 1 (by decide)) hyB (hz 0)
  have haB := insert hQ (hK₂ 2 (by decide)) (free (flow hP (hK₁ 3 le_rfl) vac)) (ha b)
  have ha₁B := insert hQ (hK₂ 1 (by decide)) (free (flow hP (hK₁ 2 (by decide)) hyB)) (ha₁ b)
  have ha₂B := insert hQ (hK₂ 1 (by decide)) haB (ha₂ b)
  have hzFree := free (flow hP (hK₁ 1 (by decide)) hzB)
  obtain ⟨u, hu, huB⟩ := ha₂B
  obtain ⟨v, hv, hvB⟩ := ha₁B
  obtain ⟨w, hw, hwB⟩ := hzFree
  have h2v := (E.power (↑(1 : ℕ))).graph.smul_mem (2 : ℂ) (graphMem.mp hv)
  have hSum : E.graphBound (↑(1 : ℕ))
      (a₂ b + (2 : ℂ) • a₁ b + F.free t (P.action S B b (z 0)))
      (4 * M^2 * R * ‖S.vac‖) := by
    refine ⟨u + (2 : ℂ) • v + w, graphMem.mpr
      ((E.power (↑(1 : ℕ))).graph.add_mem
        ((E.power (↑(1 : ℕ))).graph.add_mem (graphMem.mp hu) h2v) (graphMem.mp hw)), ?_⟩
    calc
      _ ≤ ‖u‖ + ‖(2 : ℂ) • v‖ + ‖w‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ = ‖u‖ + 2 * ‖v‖ + ‖w‖ := by rw [norm_smul, Complex.norm_ofNat]
      _ ≤ _ := (add_le_add (add_le_add huB (mul_le_mul_of_nonneg_left hvB (by norm_num))) hwB).trans_eq
        (by ring)
  obtain ⟨j, hj, hjB⟩ := flow hQ (hK₂ 1 (by decide)) hSum
  have hneg := graphMem.mpr ((E.power (↑(1 : ℕ))).graph.smul_mem (-1 : ℂ) (graphMem.mp hj))
  obtain ⟨k, hk, hkB⟩ := powerMono hE (by norm_num : (1/2 : ℝ) ≤ ↑(1 : ℕ)) hneg
  have hgEq : g b = k := graphUnique (hgraph b) hk
  rw [hgEq]
  apply hkB.trans
  rw [neg_one_smul, norm_neg]
  refine hjB.trans_eq ?_
  have hExp : Real.exp (2 * M * |b|) = R * R := by
    rw [show 2 * M * |b| = M * |b| + M * |b| by ring, Real.exp_add]
  rw [hExp]
  ring

/-- Taylor's formula in the half-order graph for either sign of strength. -/
theorem rareReturn_quadratic_product_taylor {H : Hilbert} {h : ℝ}
    (S : Sectors H) (B : WhiteBasis) (P Q : WickForm) (K₁ K₂ : ℕ → ℝ)
    (hh : 0 < h) (t : ℝ)
    (hP : WickForm.GraphControl P S B (S.fock h).energy K₁)
    (hQ : WickForm.GraphControl Q S B (S.fock h).energy K₂)
    (M : ℝ) (hM : 0 ≤ M) (hK₁ : ∀ m ≤ 3, K₁ m ≤ M) (hK₂ : ∀ m ≤ 3, K₂ m ≤ M) :
    let E := (S.fock h).energy
    let w := fun b => Q.action S B b ((S.fock h).free t (P.action S B b S.vac))
    ∃ d, HasDerivAt w d 0 ∧ ∀ b, E.graphBound (1/2) (w b - (w 0 + (b : ℂ) • d))
      (2 * M^2 * Real.exp (2 * M * |b|) * ‖S.vac‖ * b^2) := by
  obtain ⟨v₁, v₂, g, h₁, h₂, hV, hG, hg, hB⟩ :=
    rareReturn_quadratic_product_half_graph S B P Q K₁ K₂ hh t hP hQ
  refine ⟨v₁ 0, h₁ 0, fun b => ?_⟩
  have hb (r : ℝ) (hr : r ∈ Set.uIcc 0 b) : |r| ≤ |b| := by
    rcases le_total 0 b with hpos | hneg
    · rw [Set.uIcc_of_le hpos] at hr
      simpa only [abs_of_nonneg hr.1, abs_of_nonneg hpos] using hr.2
    · rw [Set.uIcc_of_ge hneg] at hr
      simpa only [abs_of_nonpos hr.2, abs_of_nonpos hneg] using neg_le_neg hr.1
  obtain ⟨y, hy, hyn⟩ := rareReturn_graph_taylor_signed (b := b)
    (M := 4 * M^2 * Real.exp (2 * M * |b|) * ‖S.vac‖)
    (powerClosed (S.fock h).energy (1/2))
    (fun r _ => (h₁ r).hasDerivWithinAt) (fun r _ => (h₂ r).hasDerivWithinAt)
    hV.continuousOn hG.continuousOn (fun r hr => ⟨hg r, (hB M hM hK₁ hK₂ r).trans (by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb r hr) (by positivity)))
        (by positivity)) (norm_nonneg _))⟩)
  exact ⟨y, hy, hyn.trans_eq (by ring)⟩

end QG.Scalar.Fields
