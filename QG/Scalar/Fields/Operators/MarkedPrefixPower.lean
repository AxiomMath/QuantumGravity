import QG.Scalar.Fields.Operators.MarkedReachedRms
import QG.Scalar.Fields.Probes.Moments.ResponseLiteralStone
import QG.Scalar.Fields.Returns.Laws.Concentration
import QG.Scalar.Integration.Calibration.PhysicalWeylPolynomial
import QG.Scalar.Integration.Emission.RegisteredSignedWait

/-! Polynomial ordinary graph bounds on the literal marked prefix,
with each full-strength kick followed by its actual signed wait. -/

noncomputable section

open Filter Set
open scoped Topology
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Integration (RegisteredCutOrders lateInverseOrder cutWeyl_powerPolynomial)

namespace QG.Scalar.Fields

set_option autoImplicit false

open private weighted_amplitude_norm_continuous from QG.Boson.LabelBounds

variable {c : Constants} {x : Realized c}

/-- The ordinary shifted cut graph of a full-strength physical kick.
The bound is uniform over all input labels in the stated weighted norm ball. -/
theorem marked_macro_kick_power (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (m : ℕ) (M : ℝ) :
    ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ z : Label,
      normAmp (weightAmp (labelWeight (m + 2)) (amplitude c.hbar z)) ≤ M →
      ∀ {v y : x.H.E}, Graph ((S.fock c.hbar).energy.power m) (x.J.symm v) y →
      (S.fock c.hbar).energy.graphBound m
        (x.J.symm (w.W (L • dilate L (amplitude c.hbar z)) v))
        (C * L ^ (14 * m) * ‖y‖) := by
  obtain ⟨K, hK, hW⟩ := cutWeyl_powerPolynomial a S B m
  let C := max 1 (K * (1 + M) ^ (7 * m))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro L hL z hZ v y hy
  let g := L • dilate L (amplitude c.hbar z)
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨hg, hgW, hgN⟩ := response_scaled_label_weight (c := c) z hL₀ L (m + 2)
  have hR : L ^ (3 / 4 : ℝ) ≤ L := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have hWeight : normAmp (weightAmp (labelWeight (m + 2)) g) ≤ L ^ 2 * M := by
    refine hgN.trans ?_
    rw [abs_of_pos hL₀, max_eq_left ((inv_le_one₀ hL₀).mpr hL), one_pow, one_mul, max_eq_right hL]
    exact mul_le_mul (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hR hL₀.le)
      hZ (Real.sqrt_nonneg _) (sq_nonneg _)
  obtain ⟨e, he, heN⟩ := hW hg hgW hy
  have hRead : x.J.symm (w.W g v) = a.W S B g (x.J.symm v) := by
    have h := congrArg x.J.symm (field_action x a S B hx w hg (x.J.symm v))
    simpa only [x.J.apply_symm_apply, x.J.symm_apply_apply] using h
  rw [hRead]
  refine ⟨e, he, heN.trans ?_⟩
  have hBound : 1 + normAmp (weightAmp (labelWeight (m + 2)) g) ≤ (1 + M) * L ^ 2 := by
    rw [add_mul, one_mul, mul_comm M]
    exact add_le_add (one_le_pow₀ hL) hWeight
  have hBase : 0 ≤ 1 + normAmp (weightAmp (labelWeight (m + 2)) g) := by
    unfold normAmp
    positivity
  calc
    _ ≤ K * ((1 + M) * L ^ 2) ^ (7 * m) * ‖y‖ := by gcongr
    _ = (K * (1 + M) ^ (7 * m)) * L ^ (14 * m) * ‖y‖ := by
      rw [mul_pow, ← pow_mul, show 2 * (7 * m) = 14 * m by omega]
      ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

private theorem marked_wait_power (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hCut : RegisteredCutOrders x) (m : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (t : ℝ) {v y : x.H.E},
      Graph ((S.fock c.hbar).energy.power (2 * m : ℕ)) (x.J.symm v) y →
      (S.fock c.hbar).energy.graphBound m (x.J.symm (x.wait t v)) (C * ‖y‖) := by
  obtain ⟨C, _, hWait⟩ := hCut.wait (q := m) (Nat.cast_nonneg m)
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro t v y hy
  have hOrder : lateInverseOrder (m : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
    simp only [lateInverseOrder, Nat.cast_mul, Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨z, hz, hzN⟩ := powerMono (S.energyScale c.quantum).nonnegative hOrder hy
  have hz' : Graph (x.F.energy.power (lateInverseOrder (m : ℝ))) (x.J.symm v) z := by
    rw [hF]
    exact hz
  obtain ⟨d, hd, hdN⟩ := hWait t (x.J.symm v) z hz'
  rw [x.J.apply_symm_apply, hF] at hd
  exact ⟨d, hd, hdN.trans (mul_le_mul (le_max_right _ _) hzN (norm_nonneg _) (by positivity))⟩

private theorem marked_run_snoc (w : Field x) (L : ℝ) (d : History) (p : Label × ℝ) (v : x.H.E) :
    run w L (d ++ [p]) v =
      x.wait (L * p.2) (w.W (L • dilate L (amplitude c.hbar p.1)) (run w L d v)) := by
  simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil, LinearIsometryEquiv.trans_apply]

/-- Degree of a uniform bound for a history of at most the given length.
A signed wait uses input order at most twice its output order. -/
def markedPrefixDegree : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, m => 14 * (2 * m) + markedPrefixDegree n (2 * m)

/-- A genuine finite-history bound obtained by applying the literal letters
in order. The amplitude budgets and length bound precede the dates. -/
theorem marked_run_power (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (hCut : RegisteredCutOrders x) (hJ : x.J S.vac = x.o)
    (M : ℕ → ℝ) (n m : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ d : History, d.length ≤ n →
      (∀ p ∈ d, ∀ j, normAmp (weightAmp (labelWeight j) (amplitude c.hbar p.1)) ≤ M j) →
      (S.fock c.hbar).energy.graphBound m (x.J.symm (run w L d x.o))
        (C * L ^ markedPrefixDegree n m) := by
  have hVac (j : ℝ) : Graph ((S.fock c.hbar).energy.power j) (x.J.symm x.o) (x.o) := by
    have hv := vacuum_power x j
    rw [hF] at hv
    rw [← hJ, x.J.symm_apply_apply, hJ]
    have ho : x.o = S.vac := by
      have h := show x.o = x.F.o from x.Q.vacuum
      rw [hF] at h
      exact h
    simpa only [ho] using hv
  induction n generalizing m with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    intro L _ d hd _
    have hNil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hd)
    subst d
    exact ⟨x.o, hVac m, by simp [markedPrefixDegree, vacuum_norm]⟩
  | succ n ih =>
    obtain ⟨K, hK, hPrefix⟩ := ih (2 * m)
    obtain ⟨D, hD, hKick⟩ := marked_macro_kick_power w a S B hx (2 * m) (M (2 * m + 2))
    obtain ⟨A, hA, hWait⟩ := marked_wait_power S hF hCut m
    have hAD : 1 ≤ A * D := one_le_mul_of_one_le_of_one_le hA hD
    have hADK : 1 ≤ A * D * K := one_le_mul_of_one_le_of_one_le hAD hK
    refine ⟨A * D * K, hADK, ?_⟩
    intro L hL d hd hLabels
    cases d using List.reverseRecOn with
    | nil =>
      exact ⟨x.o, hVac m, by
        rw [vacuum_norm]
        exact one_le_mul_of_one_le_of_one_le hADK (one_le_pow₀ hL)⟩
    | append_singleton d p _ =>
      rw [marked_run_snoc]
      have hd' : d.length ≤ n := by simpa only [List.length_append, List.length_singleton,
        Nat.succ_le_succ_iff] using hd
      have hPrev q (hq : q ∈ d) j := hLabels q (List.mem_append_left _ hq) j
      have hLabel := hLabels p (List.mem_append_right _ (List.mem_singleton_self _)) (2 * m + 2)
      obtain ⟨y, hy, hyN⟩ := hPrefix hL d hd' hPrev
      obtain ⟨e, he, heN⟩ := hKick hL p.1 hLabel hy
      obtain ⟨z, hz, hzN⟩ := hWait (L * p.2) he
      refine ⟨z, hz, hzN.trans ?_⟩
      calc
        _ ≤ A * (D * L ^ (14 * (2 * m)) * (K * L ^ markedPrefixDegree n (2 * m))) := by
          exact mul_le_mul_of_nonneg_left (heN.trans (mul_le_mul_of_nonneg_left hyN (by positivity))) (by positivity)
        _ = _ := by rw [markedPrefixDegree, pow_add]; ring

private theorem marked_goodFamily_budgets (e : Canonical.Background x)
    {D : Set History} (hD : Canonical.GoodFamily e D) :
    ∃ M : ℕ → ℝ, ∀ d ∈ D, ∀ p ∈ d, ∀ j,
      normAmp (weightAmp (labelWeight j) (amplitude c.hbar p.1)) ≤ M j := by
  have hShape : ∃ n : ℕ, ∃ K : Set (Fin n → Label × ℝ), IsCompact K ∧ D = List.ofFn '' K := by
    rcases hD with hD | ⟨d, _, rfl⟩
    · exact hD.1
    · refine ⟨d.length, {fun i => d[i]}, isCompact_singleton, ?_⟩
      rw [image_singleton]
      exact congrArg (fun a : History => ({a} : Set History)) (List.ofFn_getElem (xs := d)).symm
  obtain ⟨n, K, hK, rfl⟩ := hShape
  have hb (j : ℕ) : ∃ M ≥ (0 : ℝ), ∀ a ∈ K, ∀ i : Fin n,
      normAmp (weightAmp (labelWeight j) (amplitude c.hbar (a i).1)) ≤ M := by
    have hB (i : Fin n) : ∃ M ≥ (0 : ℝ), ∀ a ∈ K,
        normAmp (weightAmp (labelWeight j) (amplitude c.hbar (a i).1)) ≤ M := by
      let F := fun a : Fin n → Label × ℝ =>
        normAmp (weightAmp (labelWeight j) (amplitude c.hbar (a i).1))
      have hF : Continuous F := (weighted_amplitude_norm_continuous j c.quantum).comp
        ((continuous_apply i).fst)
      obtain ⟨M, hM⟩ := (hK.image hF).bddAbove
      exact ⟨max 0 M, le_max_left _ _, fun a ha => (hM (mem_image_of_mem _ ha)).trans (le_max_right _ _)⟩
    choose b hb hbPrice using hB
    refine ⟨∑ i, b i, Finset.sum_nonneg (fun i _ => hb i), fun a ha i => ?_⟩
    exact (hbPrice i a ha).trans (Finset.single_le_sum (fun l _ => hb l) (Finset.mem_univ i))
  choose M _ hPrice using hb
  refine ⟨M, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ p hp j
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  exact hPrice j a ha i

/-- The exact reached history, including partial and zero waits, has the
uniform ordinary cut graph on any good family. No fitted path is used here. -/
theorem marked_atDate_power (w : Field x) (e : Canonical.Background x)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (hCut : RegisteredCutOrders x) (hJ : x.J S.vac = x.o)
    {D : Set History} (hD : Canonical.GoodFamily e D) {n : ℕ}
    (hLen : ∀ d ∈ D, d.length ≤ n) (m : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ d ∈ D, ∀ i < d.length,
      ∀ t : ℝ, (S.fock c.hbar).energy.graphBound m
        (x.J.symm (run w L (atDate d i t) x.o)) (C * L ^ markedPrefixDegree n m) := by
  obtain ⟨M, hBudget⟩ := marked_goodFamily_budgets e hD
  obtain ⟨C, hC, hRun⟩ := marked_run_power w a S B hx hF hCut hJ M n m
  refine ⟨C, hC, ?_⟩
  intro L hL d hd i hi t
  have hDate : atDate d i t = d.take i ++ [(d[i].1, (t / waitTime d i) * d[i].2)] := by
    simp only [atDate, prefixAt, List.take_one_drop_eq_of_lt_length hi, List.map_cons,
      List.map_nil, List.get_eq_getElem]
  apply hRun hL
  · rw [hDate, List.length_append, List.length_take, List.length_singleton, min_eq_left hi.le]
    exact (Nat.succ_le_of_lt hi).trans (hLen d hd)
  · rw [hDate]
    intro p hp j
    rcases List.mem_append.mp hp with h | h
    · exact hBudget d hd p (List.mem_of_mem_take h) j
    · obtain rfl := List.mem_singleton.mp h
      exact hBudget d hd d[i] (List.getElem_mem hi) j

/-- Two polynomial cut graphs and a reciprocal power bound on an error
majorant control the graph product on the exact cut-coordinate difference. -/
theorem marked_cut_error_product (S : Sectors x.H) {L Cu Cv K δ : ℝ}
    (hL : 1 ≤ L) (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv) (hK : 0 ≤ K)
    {a b : ℕ} {u v : x.H.E}
    (hu : (S.fock c.hbar).energy.graphBound 2 (x.J.symm u) (Cu * L ^ a))
    (hv : (S.fock c.hbar).energy.graphBound 2 (x.J.symm v) (Cv * L ^ b))
    (hδ : δ ≤ K / L ^ max a b) :
    ∃ z, Graph ((S.fock c.hbar).energy.power 2) (x.J.symm (u - v)) z ∧
      δ * ‖z‖ ≤ (Cu + Cv) * K := by
  obtain ⟨y, hy, hY⟩ := hu
  obtain ⟨r, hr, hR⟩ := hv
  refine ⟨y - r, ?_, ?_⟩
  · rw [map_sub]
    exact graphSub hy hr
  have hNorm : ‖y - r‖ ≤ (Cu + Cv) * L ^ max a b := by
    calc
      _ ≤ ‖y‖ + ‖r‖ := norm_sub_le _ _
      _ ≤ Cu * L ^ a + Cv * L ^ b := add_le_add hY hR
      _ ≤ Cu * L ^ max a b + Cv * L ^ max a b :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (le_max_left _ _)) hCu)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (le_max_right _ _)) hCv)
      _ = _ := (add_mul _ _ _).symm
  have hL₀ := zero_lt_one.trans_le hL
  calc
    δ * ‖y - r‖ ≤ (K / L ^ max a b) * ((Cu + Cv) * L ^ max a b) :=
      mul_le_mul hδ hNorm (norm_nonneg _) (div_nonneg hK (pow_nonneg hL₀.le _))
    _ = ((Cu + Cv) * K) * (L ^ max a b / L ^ max a b) := by ring
    _ = (Cu + Cv) * K := by rw [div_self (pow_ne_zero _ hL₀.ne'), mul_one]

/-- Use the literal prefix graph in the marked RMS consumer. The fitted
comparison supplies an order-two graph of degree `b`, the signed Hilbert
defect at the corresponding finite reciprocal power, and the fitted
field and scalar prices. -/
theorem marked_field_rms_of_polynomial_signed_waits (w : Field x) (e : Canonical.Background x)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (hCut : RegisteredCutOrders x) (hJ : x.J S.vac = S.vac)
    {f : Amp} (hf : Probe c f) {D : Set History} (hD : Canonical.GoodFamily e D)
    {n : ℕ} (hLen : ∀ d ∈ D, d.length ≤ n)
    (hFits : ∀ η > (0 : ℝ), ∃ (b : ℕ) (V K : ℝ), 0 ≤ V ∧ 0 ≤ K ∧
      ∀ᶠ L in atTop, ∀ d ∈ D, ∀ i < d.length, ∀ t ∈ uIcc 0 (waitTime d i),
        ∃ (v v' k : ℝ → x.H.E) (g : x.H.E) (m R : ℝ),
          let δ := ‖run w L (atDate d i 0) x.o - v 0‖ + |t| * R
          (∀ s ∈ uIcc 0 t, HasDerivAt v (v' s) s ∧
            Graph x.D.energy.operator (v s) (k s) ∧
            ‖v' s + (Complex.I * (L / c.hbar : ℝ)) • k s‖ ≤ R) ∧
          (S.fock c.hbar).energy.graphBound 2 (x.J.symm (v t)) (V * L ^ b) ∧
          Graph (shifted (w.Φ (dilate L f)) (L * m)) (v t) g ∧
          δ ≤ K / L ^ max (markedPrefixDegree n 2) b ∧
          ‖g‖ / L < η ∧ |m| * δ < η ∧ |m - ell c f (Canonical.segment e d i t)| < η) :
    ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ d ∈ D, MarkedFieldRms w e L ε d f := by
  have ho : S.vac = x.o := by
    have hv := show x.o = x.F.o from x.Q.vacuum
    rw [hF] at hv
    exact hv.symm
  obtain ⟨C, hC, hPrefix⟩ := marked_atDate_power w e a S B hx hF hCut (hJ.trans ho) hD hLen 2
  apply marked_field_rms_of_signed_waits w e a S B hx hJ hf D
  intro η hη
  obtain ⟨b, V, K, hV, hK, hFit⟩ := hFits η hη
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop ((C + V) * K / η ^ 2),
    hFit] with L hL hLarge hRows
  intro d hd i hi t ht
  obtain ⟨v, v', k, g, m, R, hRes, hGraph, hg, hRate, hgN, hm, hb⟩ := hRows d hd i hi t ht
  obtain ⟨z, hz, hBound⟩ := marked_cut_error_product S hL (zero_le_one.trans hC) hV hK
    (hPrefix hL d hd i hi t) hGraph hRate
  have hPrice := (div_lt_iff₀ (by positivity : 0 < η ^ 2)).mp hLarge
  exact ⟨v, v', k, z, g, m, R, hRes, hz, hg, hBound.trans_lt hPrice, hgN, hm, hb⟩

end QG.Scalar.Fields
