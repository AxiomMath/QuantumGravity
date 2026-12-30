import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionRemovalShift
import QG.Boson.GraphCore
import QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWeylGraph

/-! The physical Weyl law for weighted removal in product matrix entries. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.PhysicalCorrectionRemovalWeyl
open ScalarModel Boson Boson.Removal Recognition QG.Spectral
open QG.Scalar.Fields PhysicalCorrectionCappedRemoval PhysicalCorrectionLabelProduct
open PhysicalCorrectionWeightedLabel PhysicalCorrectionUncutRemoval PhysicalCorrectionRemovalShift
open PhysicalNumberWeylGraph
open private number_nonnegative from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow

variable {H : Hilbert}

/-- The annular exponential span is dense in each integer number graph
with the graph norm of the original Fock number operator. -/
private theorem number_power_annular_core (S : Sectors H) {h : ℝ} (hh : 0 < h) (m : ℕ) :
    S.AnnularCore h ((S.fock h).number.power m) := by
  let A := (S.fock h).number.power m
  let u (n : ℕ) (_k : Shell n) := powerSymbol m n
  have hM (n : ℕ) : Measurable (u n) := measurable_const
  have hPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Shell n) : u n (k ∘ σ) = u n k := rfl
  have hNat (n : ℕ) : (1 + (n : ℝ)) ≤ 2^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      nlinarith only [ih, Nat.cast_nonneg (α := ℝ) n]
  have hMajor (_R : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n (k : Shell n),
      (∀ l, ‖k l‖ ≤ _R) → ‖u n k‖ ≤ C^(n+1) := by
    refine ⟨2^m, one_le_pow₀ (by norm_num), ?_⟩
    intro n k _
    simp only [u, powerSymbol, Real.rpow_natCast, Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1 + (n : ℝ))^m)]
    calc
      _ ≤ (2^n : ℝ)^m := pow_le_pow_left₀ (by positivity) (hNat n) _
      _ = (2^m : ℝ)^n := by rw [← pow_mul, mul_comm n m, pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.le_succ n)
  have hGraph (v w : H.E) : Graph A v w ↔
      ∀ n : ℕ, ∀ᵐ k : Shell n ∂volume, S.wave n w k = u n k • S.wave n v k :=
    S.number_graph (powerMeas m) v w
  refine ⟨Submodule.span_le.mpr ?_, PowerCore.graph_approx S hh A u hM hPerm hMajor hGraph⟩
  rintro _ ⟨z, hz, rfl⟩
  exact PowerCore.expVec_mem_domain S hh A u hM hPerm hMajor hGraph hz


private theorem lpWave_ext {u v : RemovalSpace}
    (h : ∀ n, (u n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)] v n) : u = v := by
  apply lp.ext
  funext n
  exact Lp.ext (h n)

private theorem uncut_expVec (S : Sectors H) (h : ℝ) {w : Space3 → ℝ} (hw : Measurable w)
    {W : ℝ} (hwW : ∀ k, w k ≤ W) (R : H.E →L[ℂ] RemovalSpace)
    (hR : ∀ v n, (R v n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)]
      weightedWave S w (graphInverse (S.fock h).number 1 v) n)
    {g : Amp} (hg : Amplitude g) (c : ℂ) {z : H.E}
    (hz : Graph ((S.fock h).number.power 1) (c • S.expVec g) z) :
    R z = pure S (weightedLabel hw hwW hg) (c • S.expVec g) := by
  have hi := (graphInverse_iff (number_nonnegative (S.fock h)) 1 _ _).mp
    (by simpa only [Nat.cast_one] using hz)
  apply lpWave_ext
  intro n
  exact (hR z n).trans (hi ▸ weightedWave_smul_expVec S hw hwW hg c n)

private theorem displaced_expVec (S : Sectors H) (h : ℝ) {w : Space3 → ℝ} (hw : Measurable w)
    {W : ℝ} (hwW : ∀ k, w k ≤ W) (R : H.E →L[ℂ] RemovalSpace)
    (hR : ∀ v n, (R v n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)]
      weightedWave S w (graphInverse (S.fock h).number 1 v) n)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) {z : H.E}
    (hz : Graph ((S.fock h).number.power 1) (S.displacement f (S.expVec g)) z) :
    R z = pure S (weightedLabel hw hwW hg + weightedLabel hw hwW hf)
      (S.displacement f (S.expVec g)) := by
  have hi := (graphInverse_iff (number_nonnegative (S.fock h)) 1 _ _).mp
    (by simpa only [Nat.cast_one] using hz)
  apply lpWave_ext
  intro n
  exact ((hi.symm ▸ hR z n) : (R z n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)]
    weightedWave S w (S.displacement f (S.expVec g)) n).trans
      (weightedWave_weyl_expVec S hw hwW hf hg n)

private theorem displaced_first_graph (S : Sectors H) (h : ℝ) {f : Amp} (hf : Amplitude f) :
    let A := (S.fock h).number
    ∃ L : Op H, ∀ z, Graph (A.power 1) (S.displacement f (graphInverse A 2 z)) (L z) := by
  intro A
  let D := unitaryOp (S.displacement f)
  let I := graphInverse A 2
  have hA := number_nonnegative (S.fock h)
  let C : ℝ := 3 * (Real.exp 4 * (1 : ℕ).factorial * (6 * (1+(normAmp f)^2))^(1 : ℕ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hGraph (z : H.E) : A.graphBound 1 (D (I z)) (C * ‖z‖) := by
    have hz := (graphInverse_iff hA (1+1) (I z) z).mpr rfl
    change (S.fock h).number.graphBound 1 (S.displacement f (I z)) (C * ‖z‖)
    have hp := displacement_number_graph (S.fock h) hf 1 hz
    have hd : (S.fock h).D f = S.displacement f := rfl
    rw [hd, Nat.cast_one] at hp
    exact hp
  let q (z : H.E) := (hGraph z).choose
  have hq (z : H.E) : Graph (A.power 1) (D (I z)) (q z) := (hGraph z).choose_spec.1
  let L₀ : H.E →ₗ[ℂ] H.E :=
    { toFun := q
      map_add' := fun x y => by
        apply graphUnique (hq (x+y))
        apply graphMem.mpr
        rw [map_add, map_add]
        exact (A.power 1).graph.add_mem (graphMem.mp (hq x)) (graphMem.mp (hq y))
      map_smul' := fun a x => by
        apply graphUnique (hq (a • x))
        apply graphMem.mpr
        rw [map_smul, map_smul, RingHom.id_apply]
        exact (A.power 1).graph.smul_mem a (graphMem.mp (hq x)) }
  exact ⟨L₀.mkContinuous C (fun z => (hGraph z).choose_spec.2), hq⟩

private def annularCoordinates (S : Sectors H) (h : ℝ) : Set H.E :=
  {w | ∃ a, BoundedLabel h a ∧ graphInverse (S.fock h).number 2 w = S.expVec (amplitude h a)}

private theorem annular_coordinates_dense (S : Sectors H) {h : ℝ} (hh : 0 < h) :
    Dense (Submodule.span ℂ (annularCoordinates S h) : Set H.E) := by
  let A := (S.fock h).number
  let I := graphInverse A 2
  let V := Submodule.span ℂ (annularCoordinates S h)
  have hN := number_nonnegative (S.fock h)
  have hCore := number_power_annular_core S hh 2
  have hSpan : S.annularSpan h ≤ V.map I.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    let u := S.expVec (amplitude h a)
    have hu : u ∈ (A.power (2 : ℕ)).domain := hCore.1 (Submodule.subset_span ⟨a, ha, rfl⟩)
    let x : (A.power (2 : ℕ)).domain := ⟨u, hu⟩
    have hx : Graph (A.power (2 : ℕ)) u (A.power 2 x) := ⟨hu, rfl⟩
    have hi := (graphInverse_iff hN 2 _ _).mp hx
    exact ⟨A.power 2 x, Submodule.subset_span ⟨a, ha, hi.symm⟩, hi.symm⟩
  intro y
  have hy := (graphInverse_iff hN 2 _ _).mpr (rfl : I y = I y)
  let v : (A.power (2 : ℕ)).domain := ⟨I y, hy.choose⟩
  have hv : A.power 2 v = y := hy.choose_spec
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x, hx, hDist⟩ := hCore.2 v ε hε
  obtain ⟨z, hz, hIz⟩ := hSpan hx
  have hX : A.power 2 x = z :=
    graphUnique ⟨x.property, rfl⟩ ((graphInverse_iff hN 2 _ _).mpr hIz.symm)
  change ‖(v : H.E) - (x : H.E)‖ ^ 2 + ‖A.power 2 v - A.power 2 x‖ ^ 2 < ε^2 at hDist
  rw [hv, hX] at hDist
  refine ⟨z, hz, ?_⟩
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hDist)

set_option maxHeartbeats 700000 in
/-- Exact Weyl covariance of the weighted row on the original number graph,
tested on a product with any physical removed label. The input order two
supplies the first graph of the displaced vector through the available
number-Weyl theorem. The recentered row itself is first-order. -/
theorem uncut_removal_weyl_entry (S : Sectors H) {h : ℝ} (hh : 0 < h)
    {w : Space3 → ℝ} (hw : Measurable w) {W : ℝ} (hwW : ∀ k, w k ≤ W)
    {f : Amp} (hf : Amplitude f) (R : H.E →L[ℂ] RemovalSpace)
    (hR : ∀ v n, (R v n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)]
      weightedWave S w (graphInverse (S.fock h).number 1 v) n)
    (x : OneParticleLabel) (u z v : H.E) (hu : Graph ((S.fock h).number.power (2 : ℕ)) u z) :
    ∃ t, Graph ((S.fock h).number.power 1) (S.displacement f u) t ∧
      ⟪pure S x (S.displacement f v), R t⟫_ℂ =
        ⟪pure S x v, R (graphInverse (S.fock h).number 1 z) + pure S (weightedLabel hw hwW hf) u⟫_ℂ := by
  let A := (S.fock h).number
  let I := graphInverse A 1
  let I₂ := graphInverse A 2
  let D := unitaryOp (S.displacement f)
  let Wf := insertLabel S (weightedLabel hw hwW hf)
  have hA := number_nonnegative (S.fock h)
  obtain ⟨L, hL⟩ := displaced_first_graph S h hf
  have hInv : u = I₂ z := (graphInverse_iff hA 2 _ _).mp hu
  have hCoord (s : H.E) : Graph (A.power 1) (I₂ s) (I s) := by
    simpa only [Nat.cast_one] using (graphInverse_iff hA 1 _ _).mpr (graphInverse_add hA 1 1 s)
  let C := (innerSL ℂ (pure S x (D v))).comp (R.comp L)
  let C' := (innerSL ℂ (pure S x v)).comp (R.comp I + Wf.comp I₂)
  let V := Submodule.span ℂ (annularCoordinates S h)
  have hKer : V ≤ (C - C').ker := by
    apply Submodule.span_le.mpr
    rintro s ⟨a, ha, hs⟩
    have hs' : I₂ s = S.expVec (amplitude h a) := hs
    have hb := amplitude_valid hh a
    have hi := hCoord s
    have hl := hL s
    rw [hs'] at hi hl
    have hR₀ := uncut_expVec S h hw hwW R hR hb 1 (z := I s) (by simpa only [one_smul] using hi)
    rw [one_smul] at hR₀
    have hR₁ := displaced_expVec S h hw hwW R hR hf hb hl
    apply LinearMap.mem_ker.mpr
    change ⟪pure S x (D v), R (L s)⟫_ℂ -
      ⟪pure S x v, R (I s) + Wf (I₂ s)⟫_ℂ = 0
    rw [sub_eq_zero, hR₀, hR₁, hs']
    change ⟪pure S x (S.displacement f v),
      pure S (weightedLabel hw hwW hb + weightedLabel hw hwW hf)
        (S.displacement f (S.expVec (amplitude h a)))⟫_ℂ =
      ⟪pure S x v, pure S (weightedLabel hw hwW hb) (S.expVec (amplitude h a)) +
        pure S (weightedLabel hw hwW hf) (S.expVec (amplitude h a))⟫_ℂ
    have hAdd (v : H.E) : pure S (weightedLabel hw hwW hb + weightedLabel hw hwW hf) v =
        pure S (weightedLabel hw hwW hb) v + pure S (weightedLabel hw hwW hf) v := by
      simp only [← insertLabel_apply, map_add, add_apply]
    rw [← hAdd, pure_inner, pure_inner, LinearIsometryEquiv.inner_map_map]
  have hEq : C = C' := by
    ext s : 1
    apply congrFun
    have hd : DenseRange ((↑) : V → H.E) := by
      rw [DenseRange, Subtype.range_coe]
      exact annular_coordinates_dense S hh
    apply hd.equalizer C.continuous C'.continuous
    funext s
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hKer s.property))
  refine ⟨L z, ?_, ?_⟩
  · rw [hInv]
    exact hL z
  · rw [hInv]
    exact DFunLike.congr_fun hEq z

end QG.Scalar.Geometry.PhysicalCorrectionRemovalWeyl
