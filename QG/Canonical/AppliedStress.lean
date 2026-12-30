import QG.ScalarModel.ResolvedStress
import QG.Recognition.Products
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The resolved stress measurement in Volume III. See `sp:III:stress`. -/

noncomputable section
open Filter MeasureTheory
open scoped ContDiff Classical ENNReal InnerProductSpace Topology

namespace QG.Canonical.AppliedStress

open QG.ScalarModel QG.ScalarModel.Lab

variable {c : Constants}

/-- Both shifted fifth powers use the same shear copy. -/
def fifth (x : Realized c) : Submodule ℂ x.H.E :=
  ((x.F.number.power 5).domain ⊓ (x.F.energy.power 5).domain).comap
    x.J.symm.toLinearEquiv.toLinearMap

def weight (x : Realized c) (v : fifth x) : ℝ :=
  ‖(x.F.number.power 5) ⟨x.J.symm v.val, v.property.1⟩‖ +
    ‖(x.F.energy.power 5) ⟨x.J.symm v.val, v.property.2⟩‖

def toOp {x : Realized c} {E : Submodule ℂ x.H.E} (A : E →ₗ[ℂ] x.H.E) :
    PartialOp x.H := ⟨E, A⟩

theorem graph_toOp {x : Realized c} {E : Submodule ℂ x.H.E}
    (A : E →ₗ[ℂ] x.H.E) (v : E) : Graph (toOp A) v.val (A v) :=
  ⟨v.property, rfl⟩

def timeBump (R : Smoothing) (ρ s : ℝ) : ℝ := R.f (s/ρ)/ρ

def centerBump (R : Smoothing) (ρ : ℝ) (r a : Space3) : ℝ :=
  R.u (ρ⁻¹ • (a-r))/ρ^3

/-- With the metric frame fixed, both the cut and its limit use one
graph for every centre, tensor entry and input. The finite diagonal
moments use the actual probes before the ordinary rotation. -/
structure SplitRows (x : Realized c) (R : Smoothing) (C ρ : ℝ) (h : Mat3) where
  frame : Mat3
  bumps : ℕ → Space3 → Test
  axes : ℕ → Space3 → Index → Label
  testShapes : ∀ n a, unitBump (bumps n a) ((n+1 : ℝ)⁻¹) a ∧
    (∀ y, bumps n a y = (n+1:ℝ)^3 * R.u ((n+1:ℝ) • (y-a))) ∧
    ∀ k, localY c h frame (bumps n a) k (axes n a k)
  timeShape : bump1 (timeBump R ρ) ρ
  space : Space3 → Test
  centerShape : ∀ r, unitBump (space r) ρ r
  centerFormula : ∀ r a, space r a = centerBump R ρ r a
  cut : ℕ → Space3 → Index → Index → fifth x →ₗ[ℂ] x.H.E
  row : Space3 → Index → Index → fifth x →ₗ[ℂ] x.H.E
  cutSymmetric : ∀ n r i j v u, ⟪v.val, cut n r i j u⟫_ℂ = ⟪cut n r i j v, u.val⟫_ℂ
  diagonal : ∀ r i j v, ∃ F : ℕ → ℝ → Space3 → ℝ,
    (∀ n s a, ∃ B D, bilinear x (axes n a) (offset x s v.val) B ∧
      bilinear x (axes n a) x.o D ∧ F n s a = frameRow (B - (‖v.val‖^2) • D) i j) ∧
    (∀ n, Integrable (fun p : ℝ × Space3 =>
      timeBump R ρ p.1 * space r p.2 * F n p.1 p.2)) ∧
    ∀ n, ∫ s, timeBump R ρ s * ∫ a, space r a * F n s a =
      (⟪v.val, cut n r i j v⟫_ℂ).re
  price : 2 ≤ ρ → ∀ r i j v, ‖row r i j v‖ ≤ C*ρ^(-3:ℤ)*(1+Real.log ρ)^C*weight x v
  applied : ∀ r i j v, Tendsto (fun n => cut n r i j v) atTop (𝓝 (row r i j v))

/-- The stronger book estimate is before proper averaging and at a
fixed frame. The spatial derivative is taken in units of the width. -/
def CenterEstimates {x : Realized c} {R : Smoothing} {C ρ : ℝ} {h : Mat3}
    (D : SplitRows x R C ρ h) (B : ℕ → ℝ) : Prop :=
  (∀ n i j v, ContDiff ℝ ∞ (fun r => D.cut n r i j v)) ∧
  (∀ i j v, ContDiff ℝ ∞ (fun r => D.row r i j v)) ∧
  ∀ m : ℕ, (∀ r i j v,
    Tendsto (fun n => iteratedFDeriv ℝ m (fun a => D.cut n a i j v) r)
      atTop (𝓝 (iteratedFDeriv ℝ m (fun a => D.row a i j v) r))) ∧
    (2 ≤ ρ → ∀ r i j v,
      ρ^m * ‖iteratedFDeriv ℝ m (fun a => D.row a i j v) r‖ ≤
        B m*ρ^(-3:ℤ)*(1+Real.log ρ)^(B m)*weight x v)

variable {x : Realized c} {R : Smoothing} {C ρ : ℝ} {h : Mat3}

theorem SplitRows.symmetric (D : SplitRows x R C ρ h) (r : Space3) (i j : Index)
    (v u : fifth x) : ⟪v.val, D.row r i j u⟫_ℂ = ⟪D.row r i j v, u.val⟫_ℂ := by
  apply tendsto_nhds_unique (Tendsto.inner tendsto_const_nhds (D.applied r i j u))
  exact (Tendsto.inner (D.applied r i j v) tendsto_const_nhds).congr
    (fun n => (D.cutSymmetric n r i j v u).symm)

theorem SplitRows.sealed (D : SplitRows x R C ρ h) (r : Space3) (i j : Index) :
    splitRow x R C ρ h r i j (toOp (D.row r i j)) := by
  refine ⟨D.frame, timeBump R ρ, D.space r, D.bumps, D.axes,
    ?_, ?_, D.timeShape, D.centerShape r, fun _ => rfl, D.centerFormula r, D.testShapes, ?_⟩
  · intro hρ v _ hv
    let z : fifth x := ⟨v, ⟨(hv 5).1, (hv 5).2⟩⟩
    exact ⟨D.row r i j z, _, _, graph_toOp _ z, ⟨z.property.1, rfl⟩,
      ⟨z.property.2, rfl⟩, D.price hρ r i j z⟩
  · rintro v w u y ⟨hv, rfl⟩ ⟨hu, rfl⟩
    exact D.symmetric r i j ⟨v,hv⟩ ⟨u,hu⟩
  · rintro v y ⟨hv, rfl⟩
    let z : fifth x := ⟨v,hv⟩
    obtain ⟨F, values, int, read⟩ := D.diagonal r i j z
    refine ⟨F, values, int, ?_⟩
    exact (Complex.continuous_re.continuousAt.tendsto.comp
      (Tendsto.inner tendsto_const_nhds (D.applied r i j z))).congr (fun n => (read n).symm)

/-- The main resolution and smaller fixed positive resolutions on the
same design. The quantitative price uses its separate `2 ≤ ρ` guard. -/
abbrev Width (d : ℝ) := {ρ : ℝ // ρ = d/1000 ∨ 0 < ρ ∧ ρ < d/1000}

def Width.main (d : ℝ) : Width d := ⟨d/1000, Or.inl rfl⟩

abbrev Table (x : Realized c) (R : Smoothing) (C d : ℝ) (I : Set ℝ) (g : Metric4) :=
  ∀ (u : I) (r : Space3) (ρ : Width d), SplitRows x R C ρ.val (spatialBlock (g (u.val,r)))

/-- The two histories use the same proper-time law, each on its own
physical interval and with its own measured metric. -/
structure Clock (R : Smoothing) (I : Set ℝ) (d : ℝ) (g : Metric4) (p : Four) where
  kernel : ℝ → ℝ
  date : ℝ → ℝ
  unit : bump1 kernel (d/4)
  base : date 0 = p.1
  shape : ∀ s, kernel s = R.χ ((if p.1+d/2 ∈ I then 1 else -1)*4*s/d)*4/d
  derivative : ∀ s, (if p.1+d/2 ∈ I then 1 else -1)*s ∈ Set.Icc 0 (d/4) →
    date s ∈ I ∧ HasDerivAt date (Real.sqrt (-g (date s,p.2) 0 0))⁻¹ s
  inside : ∀ s ∈ tsupport kernel, date s ∈ I

def transported (x : Realized c) (t : ℝ) (kernel date : ℝ → ℝ) :
    Submodule ℂ x.H.E :=
  ⨅ s : ↥(tsupport kernel),
    (fifth x).comap (x.wait (date s.val-t)).toLinearEquiv.toLinearMap

theorem transported_at {K date : ℝ → ℝ} {t s : ℝ} (v : transported x t K date)
    (hs : s ∈ tsupport K) : x.wait (date s-t) v.val ∈ fifth x :=
  ((Submodule.mem_iInf _).mp v.property) ⟨s,hs⟩

variable {I : Set ℝ} {d : ℝ} {g : Metric4} {p : Four}

def onColumn (L : Clock R I d g p) (v : transported x p.1 L.kernel L.date)
    (s : ℝ) (hs : s ∈ tsupport L.kernel) : fifth x :=
  ⟨x.wait (L.date s-p.1) v.val, transported_at v hs⟩

def appliedAt (T : Table x R C d I g) (L : Clock R I d g p) (ρ : Width d)
    (i j : Index) (v : transported x p.1 L.kernel L.date) (s : ℝ) (hs : s ∈ tsupport L.kernel) :
    x.H.E :=
  (T ⟨L.date s, L.inside s hs⟩ p.2 ρ).row p.2 i j (onColumn L v s hs)

def properIntegrand (T : Table x R C d I g) (L : Clock R I d g p) (ρ : Width d)
    (i j : Index) (v : transported x p.1 L.kernel L.date) (s : ℝ) : x.H.E :=
  if hs : s ∈ tsupport L.kernel then
    L.kernel s • x.wait (p.1-L.date s) (appliedAt T L ρ i j v s hs)
  else 0

def cutIntegrand (T : Table x R C d I g) (L : Clock R I d g p) (ρ : Width d)
    (i j : Index) (v : transported x p.1 L.kernel L.date) (n : ℕ) (s : ℝ) : x.H.E :=
  if hs : s ∈ tsupport L.kernel then
    L.kernel s • x.wait (p.1-L.date s)
      ((T ⟨L.date s, L.inside s hs⟩ p.2 ρ).cut n p.2 i j (onColumn L v s hs))
  else 0

theorem cutIntegrand_tendsto (T : Table x R C d I g) (L : Clock R I d g p) (ρ : Width d)
    (i j : Index) (v : transported x p.1 L.kernel L.date) (s : ℝ) :
    Tendsto (fun n => cutIntegrand T L ρ i j v n s) atTop
      (𝓝 (properIntegrand T L ρ i j v s)) := by
  by_cases hs : s ∈ tsupport L.kernel
  · have hw : Continuous (fun z : x.H.E => L.kernel s • x.wait (p.1-L.date s) z) :=
      (x.wait (p.1-L.date s)).continuous.const_smul (L.kernel s)
    have hc := (T ⟨L.date s, L.inside s hs⟩ p.2 ρ).applied p.2 i j (onColumn L v s hs)
    simpa [cutIntegrand, properIntegrand, appliedAt, hs, Function.comp_def] using hw.continuousAt.tendsto.comp hc
  · simp [cutIntegrand, properIntegrand, hs]

structure Average (T : Table x R C d I g) (L : Clock R I d g p) (ρ : Width d) where
  map : Index → Index → transported x p.1 L.kernel L.date →ₗ[ℂ] x.H.E
  integrable : ∀ i j v, Integrable (properIntegrand T L ρ i j v)
  value : ∀ i j v, map i j v = ∫ s, properIntegrand T L ρ i j v s

theorem Average.sealed {T : Table x R C d I g} {L : Clock R I d g p} (A : Average T L (Width.main d))
    (i j : Index) : properAverage x R C I d g p i j (toOp (A.map i j)) := by
  let B := fun s => if hs : s ∈ tsupport L.kernel
    then toOp ((T ⟨L.date s,L.inside s hs⟩ p.2 (Width.main d)).row p.2 i j) else 0
  refine ⟨L.kernel, L.date, B, L.unit, L.base, L.shape, L.derivative, ?_, ?_⟩
  · intro s hs
    simpa only [B, dite_eq_left hs, Width.main] using (T ⟨L.date s,L.inside s hs⟩ p.2 (Width.main d)).sealed p.2 i j
  · rintro v y ⟨hv, rfl⟩
    let z : transported x p.1 L.kernel L.date := ⟨v,hv⟩
    let f := fun s => if hs : s ∈ tsupport L.kernel
      then appliedAt T L (Width.main d) i j z s hs else 0
    refine ⟨f, ?_, ?_⟩
    · intro s hs
      simpa only [f, B, dite_eq_left hs, appliedAt, onColumn, z] using graph_toOp
        ((T ⟨L.date s,L.inside s hs⟩ p.2 (Width.main d)).row p.2 i j) (onColumn L z s hs)
    · have hf : (fun s => L.kernel s • x.wait (p.1-L.date s) (f s)) =
          properIntegrand T L (Width.main d) i j z := by
        funext s
        by_cases hs : s ∈ tsupport L.kernel
        · simp [properIntegrand, f, hs]
        · have hz : L.kernel s = 0 := image_eq_zero_of_notMem_tsupport hs
          simp [properIntegrand, hs, hz]
      rw [hf]
      exact ⟨A.integrable i j z, A.value i j z⟩

/-- When the finite cut integrands have a measurable common majorant,
the proper averages of the cuts converge on the same transported column. -/
theorem Average.cut_tendsto {T : Table x R C d I g} {L : Clock R I d g p} {ρ : Width d}
    (A : Average T L ρ)
    (i j : Index) (v : transported x p.1 L.kernel L.date) {bound : ℝ → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (cutIntegrand T L ρ i j v n) volume)
    (hbound : Integrable bound)
    (hdom : ∀ n, ∀ᵐ s ∂volume, ‖cutIntegrand T L ρ i j v n s‖ ≤ bound s) :
    Tendsto (fun n => ∫ s, cutIntegrand T L ρ i j v n s) atTop (𝓝 (A.map i j v)) := by
  rw [A.value]
  exact tendsto_integral_of_dominated_convergence bound hm hbound hdom
    (Eventually.of_forall (cutIntegrand_tendsto T L ρ i j v))

/-- One bound controls the finite rows and their limit at all the dates
and spatial centres of the actual history, for this fixed resolution. -/
def GraphBound (T : Table x R C d I g) (ρ : Width d) (M : ℝ) : Prop :=
  ∀ u r i j v, (∀ k, ‖(T u r ρ).cut k r i j v‖ ≤ M * weight x v) ∧
    ‖(T u r ρ).row r i j v‖ ≤ M * weight x v

/-- The clocks and row maps are fixed before the state presentation. -/
structure History (x : Realized c) (R : Smoothing) (C d : ℝ) (I : Set ℝ) (g : Metric4) where
  table : Table x R C d I g
  clock : ∀ p : Four, p.1 ∈ I → Clock R I d g p
  mean : ∀ p hp ρ, Average table (clock p hp) ρ
  bound : ∀ ρ, ∃ M ≥ (0:ℝ), GraphBound table ρ M

def History.book {x : Realized c} {R : Smoothing} {C d : ℝ} {I : Set ℝ} {g : Metric4}
    (H : History x R C d I g) : Prop :=
  ∀ ρ, ∃ B : ℕ → ℝ, (∀ m, 0 < B m) ∧ ∀ u r, CenterEstimates (H.table u r ρ) B

/-- The square graph bound is uniform throughout the proper integration
segment, separately for each reached input and centre. -/
structure ReachedColumns (L : Clock R I d g p) (σ : State x.H) where
  col : ℕ → transported x p.1 L.kernel L.date
  same : ∀ n, (col n).val = σ.vec n
  bound : ℝ
  nonnegative : 0 ≤ bound
  graph : ∀ s (hs : s ∈ tsupport L.kernel),
    Summable (fun n => weight x (onColumn L (col n) s hs) ^ 2) ∧
      (∑' n, weight x (onColumn L (col n) s hs) ^ 2) ≤ bound

theorem reachedCut {T : Table x R C d I g} {L : Clock R I d g p} {σ : State x.H}
    (D : ReachedColumns L σ) (ρ : Width d) (i j : Index)
    (s : ℝ) (hs : s ∈ tsupport L.kernel) (n : ℕ) :
    ∃ v : fifth x, v.val = x.wait (L.date s-p.1) (σ.vec n) ∧
      Tendsto (fun k => (T ⟨L.date s,L.inside s hs⟩ p.2 ρ).cut k p.2 i j v)
        atTop (𝓝 ((T ⟨L.date s,L.inside s hs⟩ p.2 ρ).row p.2 i j v)) :=
  ⟨onColumn L (D.col n) s hs, congrArg (x.wait (L.date s-p.1)) (D.same n),
    (T ⟨L.date s,L.inside s hs⟩ p.2 ρ).applied p.2 i j _⟩

/-- These are the measurable families used for the whole purification.
Every coordinate is the application of the fixed row to the same column. -/
structure SquareRows (T : Table x R C d I g) (L : Clock R I d g p) {σ : State x.H}
    (D : ReachedColumns L σ) (ρ : Width d) (i j : Index) where
  cut : ℕ → ℝ → Idle x.H ℕ
  row : ℝ → Idle x.H ℕ
  cutValue : ∀ k s n, cut k s n = cutIntegrand T L ρ i j (D.col n) k s
  rowValue : ∀ s n, row s n = properIntegrand T L ρ i j (D.col n) s
  measurableCut : ∀ k, AEStronglyMeasurable (cut k) volume

variable {T : Table x R C d I g} {L : Clock R I d g p} {σ : State x.H}
variable {D : ReachedColumns L σ} {ρ : Width d} {i j : Index} {M : ℝ}

private theorem square_cut_bound (B : SquareRows T L D ρ i j)
    (bound : GraphBound T ρ M) (k : ℕ) (s : ℝ) (hs : s ∈ tsupport L.kernel) (n : ℕ) :
    ‖B.cut k s n‖ ≤ ‖L.kernel s‖ * M * weight x (onColumn L (D.col n) s hs) := by
  rw [B.cutValue, cutIntegrand, dite_eq_left hs, norm_smul, LinearIsometryEquiv.norm_map, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((bound _ _ _ _ _).1 k) (norm_nonneg _)

private theorem square_row_bound (B : SquareRows T L D ρ i j)
    (bound : GraphBound T ρ M) (s : ℝ) (hs : s ∈ tsupport L.kernel) (n : ℕ) :
    ‖B.row s n‖ ≤ ‖L.kernel s‖ * M * weight x (onColumn L (D.col n) s hs) := by
  rw [B.rowValue, properIntegrand, dite_eq_left hs, norm_smul, LinearIsometryEquiv.norm_map, mul_assoc]
  exact mul_le_mul_of_nonneg_left (bound _ _ _ _ _).2 (norm_nonneg _)

theorem SquareRows.pointwise (B : SquareRows T L D ρ i j)
    (bound : GraphBound T ρ M) (s : ℝ) : Tendsto (fun k => B.cut k s) atTop (𝓝 (B.row s)) := by
  by_cases hs : s ∈ tsupport L.kernel
  · let W := fun n => weight x (onColumn L (D.col n) s hs)
    have hp k n : ‖‖(B.cut k s - B.row s) n‖ ^ 2‖ ≤ (2 * ‖L.kernel s‖ * M)^2 * W n ^ 2 := by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow, lp.coeFn_sub, Pi.sub_apply]
      apply pow_le_pow_left₀ (norm_nonneg _) _ _
      have h := (norm_sub_le _ _).trans (add_le_add (square_cut_bound B bound k s hs n)
        (square_row_bound B bound s hs n))
      dsimp only [W]
      linarith
    have hc n : Tendsto (fun k => ‖(B.cut k s - B.row s) n‖ ^ 2) atTop (𝓝 (0:ℝ)) := by
      have h := cutIntegrand_tendsto T L ρ i j (D.col n) s
      simpa [lp.coeFn_sub, B.cutValue, B.rowValue] using (h.sub (tendsto_const_nhds (x := properIntegrand T L ρ i j (D.col n) s))).norm.pow 2
    have hsum := tendsto_tsum_of_dominated_convergence ((D.graph s hs).1.mul_left ((2 * ‖L.kernel s‖ * M)^2))
      (g := fun _ => (0:ℝ)) hc (Eventually.of_forall hp)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have he k := (QG.Recognition.idleSquare (B.cut k s - B.row s)).tsum_eq
    simp only [he, tsum_zero] at hsum
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsum.sqrt
  · have hcut k : B.cut k s = 0 := by
      apply lp.ext
      funext n
      simp [B.cutValue, cutIntegrand, hs]
    have hrow : B.row s = 0 := by
      apply lp.ext
      funext n
      simp [B.rowValue, properIntegrand, hs]
    simpa only [hcut, hrow] using tendsto_const_nhds (x := (0 : Idle x.H ℕ))

private theorem SquareRows.dominated (B : SquareRows T L D ρ i j) (hM : 0 ≤ M)
    (bound : GraphBound T ρ M) : ∃ major : ℝ → ℝ,
    Integrable major ∧ ∀ k s, ‖B.cut k s‖ ≤ major s := by
  let major := fun s => ‖L.kernel s‖ * (M * Real.sqrt D.bound)
  have hi : Integrable major := by
    have hcts := ((L.unit.1 0).continuous).norm
    have hs : HasCompactSupport L.kernel :=
      HasCompactSupport.intro (isCompact_Icc : IsCompact (Set.Icc (-(d/4)) (d/4))) fun s h =>
        image_eq_zero_of_notMem_tsupport (fun hmem => h (Set.Ioo_subset_Icc_self (L.unit.2.1 hmem)))
    exact (hcts.integrable_of_hasCompactSupport hs.norm).mul_const _
  refine ⟨major, hi, fun k s => ?_⟩
  by_cases hs : s ∈ tsupport L.kernel
  · apply lp.norm_le_of_tsum_le (by norm_num) (by unfold major; positivity)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    calc
      (∑' n, ‖B.cut k s n‖ ^ 2) ≤
          (∑' n, (‖L.kernel s‖ * M)^2 * weight x (onColumn L (D.col n) s hs)^2) :=
        (QG.Recognition.idleSquare (B.cut k s)).summable.tsum_le_tsum
          (fun n => by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (square_cut_bound B bound k s hs n) _)
          ((D.graph s hs).1.mul_left _)
      _ ≤ major s ^ 2 := by
        rw [tsum_mul_left]
        dsimp only [major]
        calc
          (‖L.kernel s‖ * M)^2 * (∑' n, weight x (onColumn L (D.col n) s hs)^2) ≤
              (‖L.kernel s‖ * M)^2 * D.bound := mul_le_mul_of_nonneg_left (D.graph s hs).2 (sq_nonneg _)
          _ = _ := by simp only [mul_pow, Real.sq_sqrt D.nonnegative, mul_assoc]
  · have hz : B.cut k s = 0 := by
      apply lp.ext
      funext n
      simp [B.cutValue, cutIntegrand, hs]
    rw [hz, norm_zero]
    dsimp only [major]
    positivity

/-- The proper integral converges in the Hilbert norm of all columns. -/
theorem SquareRows.integrals (B : SquareRows T L D ρ i j) (hM : 0 ≤ M)
    (bound : GraphBound T ρ M) :
    Tendsto (fun k => ∫ s, B.cut k s) atTop (𝓝 (∫ s, B.row s)) := by
  obtain ⟨major, hmajor, hcut⟩ := B.dominated hM bound
  exact tendsto_integral_of_dominated_convergence major B.measurableCut hmajor
    (fun k => Eventually.of_forall (hcut k)) (Eventually.of_forall (B.pointwise bound))

theorem SquareRows.integralValue (B : SquareRows T L D ρ i j) (hM : 0 ≤ M)
    (bound : GraphBound T ρ M) (A : Average T L ρ) (n : ℕ) :
    (∫ s, B.row s) n = A.map i j (D.col n) := by
  obtain ⟨major, hmajor, hcut⟩ := B.dominated hM bound
  have hlim : ∀ᵐ s ∂(volume : Measure ℝ), Tendsto (fun k => B.cut k s) atTop (𝓝 (B.row s)) :=
    Eventually.of_forall (B.pointwise bound)
  have hm := aestronglyMeasurable_of_tendsto_ae atTop B.measurableCut hlim
  have hr : Integrable B.row := hmajor.mono' hm (Eventually.of_forall fun s =>
    le_of_tendsto (B.pointwise bound s).norm (Eventually.of_forall fun k => hcut k s))
  let eval := lp.evalCLM ℂ (fun _ : ℕ => x.H.E) 2 n
  change eval (∫ s, B.row s) = _
  rw [← eval.integral_comp_comm hr, A.value]
  exact integral_congr_ae (Eventually.of_forall fun s => B.rowValue s n)

/-- These norms use the same proper row on every presentation. -/
def meanSquare (A : Average T L ρ) (D : ReachedColumns L σ) (i j : Index) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (‖A.map i j (D.col n)‖^2)

def SquareChecks (T : Table x R C d I g) (L : Clock R I d g p) (D : ReachedColumns L σ) : Prop :=
  ∀ ρ i j, Nonempty (SquareRows T L D ρ i j)

/-- RMS and all proper-ball costs on the primary width, with the same
averages on alternative square presentations of the density. -/
def History.Resolved {d : ℝ} (H : History x R C (d*c.length) I g)
    (S outer ε t : ℝ) (σ : State x.H) : Prop :=
  ∃ ht : t*c.length ∈ I, ∃ T : Function3,
    (∀ r, 0 ≤ T r ∧ d^2*T r ≤ S^(-1+ε) ∧
      let L := H.clock (t*c.length,r) ht
      let A := H.mean (t*c.length,r) ht
      ∃ cols : ReachedColumns L σ, SquareChecks H.table L cols ∧
        (∀ i j, meanSquare (A (Width.main (d*c.length))) cols i j ≤
          ENNReal.ofReal ((T r / c.length^2)^2)) ∧
        ∀ τ : State x.H, (∀ P, τ.read P = σ.read P) →
          ∃ alt : ReachedColumns L τ, SquareChecks H.table L alt ∧
            ∀ ρ i j, meanSquare (A ρ) alt i j = meanSquare (A ρ) cols i j) ∧
    ∀ L ∈ Set.Ico S (2*S),
      weakCost (fun r => spatialBlock (g (t*c.length,r))) c.G (d*c.length)
        (outer*L*c.length) (C*c.G*S^(-0.4 : ℝ)*(S/d)^2)
        (fun r => T r / c.length^2 + S^(-0.4 : ℝ)/(d*c.length)^2)

end QG.Canonical.AppliedStress
