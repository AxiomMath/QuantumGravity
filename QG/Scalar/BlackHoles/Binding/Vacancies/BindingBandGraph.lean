import QG.Scalar.BlackHoles.Binding.Vacancies.BindingMeshGraph
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.NarrowPriceTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The logarithmic-bin graph comparison on bounded bands, and its composition
with a physical graph estimate on the installed output. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open QG.ScalarModel QG.Recognition QG.Spectral
open QG.Canonical.BindingRanges (stripWindow)
open scoped BigOperators InnerProductSpace Topology

namespace QG.Scalar.Binding.BindingMesh

variable {H K : Hilbert}

/-- The union of the assigned strips that meet a nonnegative closed band.
The strip starting at an integer upper endpoint is included. -/
def bandHull (l r : ℝ) : Set ℝ := Ico (⌊l⌋₊ : ℝ) ((⌊r⌋₊ : ℝ) + 1)

private def bandIndices (l r : ℝ) : Finset ℕ := Finset.Icc ⌊l⌋₊ ⌊r⌋₊

private theorem strip_subset_bandHull {l r : ℝ} {i : ℕ} (hi : i ∈ bandIndices l r) :
    stripWindow i ⊆ bandHull l r := by
  have hlo : (⌊l⌋₊ : ℝ) ≤ i := Nat.cast_le.mpr (Finset.mem_Icc.mp hi).1
  have hhi : (i : ℝ) ≤ ⌊r⌋₊ := Nat.cast_le.mpr (Finset.mem_Icc.mp hi).2
  exact fun _ he => ⟨hlo.trans he.1, he.2.trans_le (by linarith)⟩

private theorem cut_fixes_of_subset (A : Spectrum H) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hs : S ⊆ T) {v : H.E}
    (hv : A.P S v = v) : A.P T v = v := by
  have he := A.inter T S hT hS
  rw [inter_eq_right.mpr hs] at he
  have he' := congrArg (fun Q : Op H => Q v) he
  change A.P S v = A.P T (A.P S v) at he'
  rwa [hv, eq_comm] at he'

private theorem stripProjection_sums_of_band (B : Spectrum H) {l r : ℝ} (hl : 0 ≤ l)
    {v : H.E} (hv : B.P (Icc l r) v = v) :
    (∑ i ∈ bandIndices l r, B.P (stripWindow i) v) = v := by
  have hs := B.add stripWindow (fun _ => measurableSet_Ico) stripWindow_pairwise_disjoint v
  rw [iUnion_stripWindow, cut_fixes_of_subset B measurableSet_Icc measurableSet_Ici
    (show Icc l r ⊆ Ici (0 : ℝ) from fun _ h => hl.trans h.1) hv] at hs
  refine (hasSum_sum_of_ne_finset_zero (s := bandIndices l r) ?_).unique hs
  intro i hi
  have hdisj : stripWindow i ∩ Icc l r = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    rcases not_and_or.mp (fun hi' => hi (Finset.mem_Icc.mpr hi')) with hlo | hhi
    · have h1 : (i : ℝ) + 1 ≤ ⌊l⌋₊ := by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge hlo)
      exact (not_lt_of_ge (h1.trans ((Nat.floor_le hl).trans he.2.1))) he.1.2
    · have hr : 0 ≤ r := hl.trans (he.2.1.trans he.2.2)
      have hlt : r < i := (Nat.floor_lt hr).mp (lt_of_not_ge hhi)
      exact (not_lt_of_ge (he.1.1.trans he.2.2)) hlt
  calc
    _ = B.P (stripWindow i) (B.P (Icc l r) v) := congrArg (B.P (stripWindow i)) hv.symm
    _ = B.P ∅ v := by
      change (B.P (stripWindow i) * B.P (Icc l r)) v = _
      rw [← B.inter (stripWindow i) (Icc l r) measurableSet_Ico measurableSet_Icc, hdisj]
    _ = 0 := (lawZero B MeasurableSet.empty v).mp measure_empty

private theorem stripOrthogonalFamily (A : Spectrum H) :
    OrthogonalFamily ℂ (fun i : ℕ => (A.P (stripWindow i)).range)
      (fun i => (A.P (stripWindow i)).range.subtypeₗᵢ) := by
  apply OrthogonalFamily.of_pairwise
  intro i j hij
  apply Submodule.isOrtho_iff_inner_eq.mpr
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  change ⟪A.P (stripWindow i) u, A.P (stripWindow j) v⟫_ℂ = 0
  rw [← (A.P (stripWindow i)).adjoint_inner_right,
    show (A.P (stripWindow i)).adjoint = A.P (stripWindow i) from
      (A.symm _ measurableSet_Ico).star_eq]
  change ⟪u, (A.P (stripWindow i) * A.P (stripWindow j)) v⟫_ℂ = 0
  rw [← A.inter (stripWindow i) (stripWindow j) measurableSet_Ico measurableSet_Ico,
    disjoint_iff_inter_eq_empty.mp (stripWindow_pairwise_disjoint hij),
    (lawZero A MeasurableSet.empty v).mp measure_empty, inner_zero_right]

/-- A matched binding map sends a bounded source band into the union of
its matching destination strips. -/
theorem map_band (A : Spectrum K) (B : Spectrum H) (V : Between H K)
    (preserves : ∀ i, ∀ k : Fin (count i), ∀ u : H.E,
      B.P (bin i k) u = u → A.P (bin i k) (V u) = V u)
    {l r : ℝ} (hl : 0 ≤ l) {v : H.E} (hv : B.P (Icc l r) v = v) :
    A.P (bandHull l r) (V v) = V v := by
  have hsum := stripProjection_sums_of_band B hl hv
  have hpiece (i : ℕ) (hi : i ∈ bandIndices l r) :
      A.P (bandHull l r) (V (B.P (stripWindow i) v)) = V (B.P (stripWindow i) v) := by
    have hcut : B.P (stripWindow i) (B.P (stripWindow i) v) = B.P (stripWindow i) v := by
      change (B.P (stripWindow i) * B.P (stripWindow i)) v = _
      rw [← B.inter (stripWindow i) (stripWindow i) measurableSet_Ico measurableSet_Ico, inter_self]
    exact cut_fixes_of_subset A measurableSet_Ico measurableSet_Ico (strip_subset_bandHull hi)
      (map_strip A B V i (preserves i) hcut)
  calc
    _ = ∑ i ∈ bandIndices l r, A.P (bandHull l r) (V (B.P (stripWindow i) v)) := by
      conv_lhs => rw [← hsum, map_sum, map_sum]
    _ = ∑ i ∈ bandIndices l r, V (B.P (stripWindow i) v) := Finset.sum_congr rfl hpiece
    _ = _ := by rw [← map_sum, hsum]

/-- On any bounded nonnegative price band, the joined binding error is
controlled by its lower endpoint alone. Both the input and the defect are
summed in the orthogonal strip decomposition. -/
theorem bandGraphTransfer (A : Spectrum K) (B : Spectrum H) (V : Between H K)
    (preserves : ∀ i, ∀ k : Fin (count i), ∀ u : H.E,
      B.P (bin i k) u = u → A.P (bin i k) (V u) = V u)
    {l r : ℝ} (hl : 0 ≤ l) {v w : H.E} (hv : B.P (Icc l r) v = v) (hw : Graph B.operator v w) :
    ∃ y, Graph A.operator (V v) y ∧
      ‖y - V w‖ ≤ Real.exp (1 - l) * ‖V‖ * ‖v‖ := by
  let s := bandIndices l r
  let P (i : ℕ) := B.P (stripWindow i)
  have hPw : B.P (Icc l r) w = w := by
    have hp : Graph B.operator (B.P (Icc l r) v) (B.P (Icc l r) w) :=
      projectionGraph measurableSet_Icc freqMeas hw
    rw [hv] at hp
    exact graphUnique hp hw
  have hsumV : (∑ i ∈ s, P i v) = v := stripProjection_sums_of_band B hl hv
  have hsumW : (∑ i ∈ s, P i w) = w := stripProjection_sums_of_band B hl hPw
  choose D hD hDcut hDgraph using fun i => stripGraphDefect A B V i (preserves i)
  let d (i : ℕ) := D i (P i v)
  have hpiece (i : ℕ) : Graph A.operator (V (P i v)) (V (P i w) + d i) := by
    have hcut (u : H.E) : P i (P i u) = P i u := by
      change (B.P (stripWindow i) * B.P (stripWindow i)) u = _
      rw [← B.inter (stripWindow i) (stripWindow i) measurableSet_Ico measurableSet_Ico, inter_self]
    have hp : Graph B.operator (P i v) (P i w) := projectionGraph measurableSet_Ico freqMeas hw
    have h := hDgraph i _ _ hp
    change Graph A.operator (V (P i (P i v))) (V (P i (P i w)) + d i) at h
    simpa only [hcut] using h
  have hsumGraph (t : Finset ℕ) :
      Graph A.operator (∑ i ∈ t, V (P i v)) (∑ i ∈ t, (V (P i w) + d i)) := by
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using graphMem.mpr A.operator.graph.zero_mem
    | insert i t hi ih =>
      simpa only [Finset.sum_insert hi] using
        graphMem.mpr (A.operator.graph.add_mem (graphMem.mp (hpiece i)) (graphMem.mp ih))
  have hA := hsumGraph s
  rw [Finset.sum_add_distrib, ← map_sum, ← map_sum, hsumW, hsumV] at hA
  refine ⟨V w + ∑ i ∈ s, d i, hA, ?_⟩
  rw [add_comm (V w), add_sub_cancel_right]
  let dv (i : ℕ) : (A.P (stripWindow i)).range := ⟨d i, ⟨d i, hDcut i (P i v)⟩⟩
  let uv (i : ℕ) : (B.P (stripWindow i)).range := ⟨P i v, ⟨v, rfl⟩⟩
  have hdSq : ‖∑ i ∈ s, d i‖ ^ 2 = ∑ i ∈ s, ‖d i‖ ^ 2 := (stripOrthogonalFamily A).norm_sum dv s
  have huSq : ‖v‖ ^ 2 = ∑ i ∈ s, ‖P i v‖ ^ 2 := by
    have h : ‖∑ i ∈ s, P i v‖ ^ 2 = ∑ i ∈ s, ‖P i v‖ ^ 2 := (stripOrthogonalFamily B).norm_sum uv s
    rwa [hsumV] at h
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hdSq, mul_pow, huSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : (⌊l⌋₊ : ℝ) ≤ i := Nat.cast_le.mpr (Finset.mem_Icc.mp hi).1
  have hExp : Real.exp (-(i : ℝ)) ≤ Real.exp (1 - l) := by
    have hl' := Nat.lt_floor_add_one l
    exact Real.exp_le_exp.mpr (by linarith)
  have hb : ‖d i‖ ≤ (Real.exp (1 - l) * ‖V‖) * ‖P i v‖ :=
    ((D i).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((hD i).trans (mul_le_mul_of_nonneg_right hExp (norm_nonneg V))) (norm_nonneg _))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

end QG.Scalar.Binding.BindingMesh

namespace QG.Scalar.Binding

variable {c : Constants}

/-- The ordinary Fock kinetic generator in the same mass units as the true generator. -/
def normalizedOrdinaryKinetic (x : Realized c) : Spectrum x.H :=
  (marginal x.F.energy (q := fun e => c.mass⁻¹ * e)
    (measurable_const.mul measurable_id)).spectral

/-- The ordinary normalized graph has the full kinetic domain and rescales its output. -/
theorem normalizedOrdinaryKinetic_graph (x : Realized c) (v z : x.H.E) :
    Graph (normalizedOrdinaryKinetic x).operator v ((c.mass⁻¹ : ℝ) • z) ↔
      Graph x.F.energy.operator v z := by
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  rw [← Complex.coe_smul]
  exact (marginalGraph x.F.energy (measurable_const.mul measurable_id) freqMeas v _).trans
    (scaledGraph x.F.energy (inv_ne_zero hm.ne') v z)

/-- The separate physical estimate on the installed binding images of the fixed band.
The destination band uses the union of full strips meeting the source band. -/
def RapidInstalledKineticGraph (x : Realized c) (fixed : Op x.H) (compressed : Spectrum x.H)
    (V : Op x.H) (W : Unitary x.H x.H) : Prop :=
  ∀ N > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ m : ℝ in atTop, ∀ v z : x.H.E,
    fixed v = v → compressed.P (Icc (m/2) (2*m)) v = v →
    (normalizedOrdinaryKinetic x).P (BindingMesh.bandHull (m/2) (2*m)) (V v) = V v →
    Graph (normalizedOrdinaryKinetic x).operator (V v) z →
    ∃ y, Graph (normalizedTrueEnergy x).operator (W (V v)) y ∧
      ‖y - W z‖ ≤ C * m^(-N) * ‖V v‖

/-- Matching normalized kinetic bins on the fixed space and the installed physical
estimate give the rapid comparison for the prescribed transport. -/
theorem rapidFixedPriceGraph_of_binding (x : Realized c) (fixed : Op x.H)
    (compressed : Spectrum x.H) (V : Op x.H) (W : Unitary x.H x.H)
    (hfixed : IsStarProjection fixed)
    (commutes : ∀ S, MeasurableSet S → Commute fixed (compressed.P S))
    (preserves : ∀ i, ∀ k : Fin (BindingMesh.count i), ∀ u : x.H.E,
      fixed u = u → compressed.P (BindingMesh.bin i k) u = u →
      (normalizedOrdinaryKinetic x).P (BindingMesh.bin i k) (V u) = V u)
    (transport : ∀ v : x.H.E, fixed v = v → W (V v) = x.J v)
    (physical : RapidInstalledKineticGraph x fixed compressed V W) :
    RapidFixedPriceGraph x fixed compressed := by
  let A := normalizedOrdinaryKinetic x
  let T := V.comp fixed
  have hT : ‖T‖ ≤ ‖V‖ := by
    calc
      ‖T‖ ≤ ‖V‖ * ‖fixed‖ := ContinuousLinearMap.opNorm_comp_le V fixed
      _ ≤ ‖V‖ * 1 := mul_le_mul_of_nonneg_left hfixed.norm_le (norm_nonneg _)
      _ = ‖V‖ := mul_one _
  have hpres : ∀ i, ∀ k : Fin (BindingMesh.count i), ∀ u : x.H.E,
      compressed.P (BindingMesh.bin i k) u = u → A.P (BindingMesh.bin i k) (T u) = T u := by
    intro i k u hu
    have hr : fixed (fixed u) = fixed u := by
      change (fixed * fixed) u = fixed u
      rw [hfixed.isIdempotentElem]
    have hb : compressed.P (BindingMesh.bin i k) (fixed u) = fixed u := by
      have he := congrArg (fun R : Op x.H => R u)
        (commutes (BindingMesh.bin i k) measurableSet_Ico).eq.symm
      change compressed.P (BindingMesh.bin i k) (fixed u) =
        fixed (compressed.P (BindingMesh.bin i k) u) at he
      rwa [hu] at he
    exact preserves i k (fixed u) hr hb
  intro N hN
  obtain ⟨C, hC, hphysical⟩ := physical N hN
  have hexp : ∀ᶠ m : ℝ in atTop, Real.exp (-(1/2 : ℝ) * m) ≤ m^(-N) := by
    have hh := Asymptotics.isLittleO_iff.mp
      (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0 : ℝ) < 1/2) (-N)) zero_lt_one
    filter_upwards [hh, eventually_ge_atTop (0 : ℝ)] with m he hm
    simpa only [Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.rpow_nonneg hm _), one_mul] using he
  refine ⟨(C + Real.exp 1) * ‖V‖ + 1, by positivity, ?_⟩
  filter_upwards [hphysical, hexp, eventually_ge_atTop (0 : ℝ)] with m hm he hm0
  intro v w hv hp hw
  have hwfix : fixed w = w := by
    have h := FixedTableSpectrum.graph_project compressed fixed hfixed.isIdempotentElem commutes hw
    rw [hv] at h
    exact graphUnique h hw
  have hvT : T v = V v := congrArg V hv
  have hwT : T w = V w := congrArg V hwfix
  have hlow : 0 ≤ m / 2 := div_nonneg hm0 (by norm_num)
  have hBand := BindingMesh.map_band A compressed T hpres hlow hp
  rw [hvT] at hBand
  obtain ⟨z, hz, hBind⟩ := BindingMesh.bandGraphTransfer A compressed T hpres hlow hp hw
  rw [hvT] at hz
  rw [hwT] at hBind
  obtain ⟨y, hy, hPhys⟩ := hm v z hv hp hBand hz
  refine ⟨y, (transport v hv) ▸ hy, ?_⟩
  rw [← transport w hwfix]
  have hsplit : y - W (V w) = (y - W z) + W (z - V w) := by rw [map_sub]; abel
  have hExp : Real.exp (1 - m/2) ≤ Real.exp 1 * m^(-N) := by
    rw [show 1 - m/2 = 1 + (-(1/2 : ℝ) * m) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
  have hBind' : ‖z - V w‖ ≤ (Real.exp 1 * m^(-N)) * ‖V‖ * ‖v‖ :=
    hBind.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hExp hT (norm_nonneg _) (by positivity)) (norm_nonneg _))
  have hPhys' : ‖y - W z‖ ≤ C * m^(-N) * (‖V‖ * ‖v‖) :=
    hPhys.trans (mul_le_mul_of_nonneg_left (V.le_opNorm v) (by positivity))
  rw [hsplit]
  calc
    _ ≤ ‖y - W z‖ + ‖W (z - V w)‖ := norm_add_le _ _
    _ ≤ C * m^(-N) * (‖V‖ * ‖v‖) + (Real.exp 1 * m^(-N)) * ‖V‖ * ‖v‖ := by
      rw [W.norm_map]
      exact add_le_add hPhys' hBind'
    _ = ((C + Real.exp 1) * ‖V‖) * m^(-N) * ‖v‖ := by ring
    _ ≤ _ := by gcongr; linarith

/-- The transport identity on the fixed space follows from the prescribed factors
and the two unmoved identities, before supplying the narrow-cut clause. -/
theorem rapidFixedPriceGraph_of_factors (x : Realized c) (f : Factors x)
    (fixed : Op x.H) (compressed : Spectrum x.H)
    (hfixed : IsStarProjection fixed)
    (commutes : ∀ S, MeasurableSet S → Commute fixed (compressed.P S))
    (identifies : x.J = f.finalMap)
    (unmoved : ∀ v : x.H.E, f.occupied (fixed v) = fixed v ∧
      f.finalMap (fixed v) = f.stopped (fixed v))
    (preserves : ∀ i, ∀ k : Fin (BindingMesh.count i), ∀ u : x.H.E,
      fixed u = u → compressed.P (BindingMesh.bin i k) u = u →
      (normalizedOrdinaryKinetic x).P (BindingMesh.bin i k) (f.binding u) = f.binding u)
    (physical : RapidInstalledKineticGraph x fixed compressed (unitaryOp f.binding)
      ((f.placement.trans f.regular).trans f.particle)) :
    RapidFixedPriceGraph x fixed compressed := by
  refine rapidFixedPriceGraph_of_binding x fixed compressed (unitaryOp f.binding)
    ((f.placement.trans f.regular).trans f.particle) hfixed commutes preserves ?_ physical
  intro v hv
  have h := unmoved v
  rw [hv] at h
  rw [identifies, h.2]
  change f.particle (f.regular (f.placement (f.binding v))) =
    f.particle (f.regular (f.placement (f.binding (f.occupied v))))
  rw [h.1]

end QG.Scalar.Binding
