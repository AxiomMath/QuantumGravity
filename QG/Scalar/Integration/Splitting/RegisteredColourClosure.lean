import QG.Scalar.Scattering.Collision.Generators.BandedInteraction
import QG.Scalar.Scattering.PairComparison.PairEvolution
import QG.Scalar.Scattering.Transport.FieldCountGroup
import QG.Spectral.Perturbation

/-! Construct the closed colour generator from its compatible finite-count rows. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Recognition Scattering Spectral
open private occupationBelow mem_occupationBelow from QG.Scalar.Scattering.PairComparison.PairEvolution

set_option autoImplicit false

/-- The bounded matrices used to construct U are the actual number
compressions. Retaining them allows one common cutoff in the two fields. -/
def CountEvolution {c : Constants} (x : Realized c) (F : ℕ → Op x.H)
    (U : ℝ → Unitary x.H x.H) : Prop :=
  ∃ A : FiniteCount.Action x.H,
    (∀ n v, v ∈ A.core n ↔ finiteCount x n v) ∧
    (∀ n : ℕ, let P := x.F.number.P (Iic (n : ℝ))
              A.compression n = P * F n * P) ∧
    ∀ t, U t = A.unitaryGroup t

theorem CountEvolution.action {c : Constants} {x : Realized c} {F : ℕ → Op x.H}
    {U : ℝ → Unitary x.H x.H} (h : CountEvolution x F U) {out : Bool}
    (hF : ∀ n, FieldAction out (fieldFamilies x) (fieldFamilies x) (F n)) (t : ℝ) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (U t)) := by
  obtain ⟨A, hCore, hComp, hU⟩ := h
  let G : BoundedInteraction.Group x.H :=
    ⟨A.unitaryGroup, A.unitaryGroup_add, A.unitaryGroup_continuous⟩
  have hEq (n : ℕ) : A.core n = occupationBelow x n :=
    Submodule.ext fun v => (hCore n v).trans (mem_occupationBelow n v).symm
  rw [hU]
  refine (fieldCountGroup (x := x) A G (fun _ => rfl) hEq out ?_).2 t
  intro n
  have hN := fieldFamilies_number x n out
  rw [hComp]
  exact (hN.mul (hF n)).mul hN

/-- Compatible symmetric rows with a linear count bound and one raising step
give the Stone group of the closure on the physical collision core. -/
theorem exists_colourClosure {c : Constants} {x : Realized c} (F : ℕ → Op x.H)
    {C D : ℝ} (hC : 0 ≤ C)
    (hcompat : ∀ {n m : ℕ}, n ≤ m → ∀ {u : x.H.E},
      finiteCount x n u → F m u = F n u)
    (hsym : ∀ (n : ℕ) {u v : x.H.E},
      finiteCount x n u → finiteCount x n v →
      ⟪F n u, v⟫_ℂ = ⟪u, F n v⟫_ℂ)
    (hcount : ∀ (n : ℕ) {u : x.H.E}, finiteCount x n u →
      finiteCount x (n + 1) (F n u))
    (henergy : ∀ (n : ℕ) {u : x.H.E}, finiteCount x n u →
      boundedEnergy x D (F n u))
    (hnorm : ∀ (n : ℕ) {u : x.H.E}, finiteCount x n u →
      ‖F n u‖ ≤ C * ((n : ℝ) + 1) * ‖u‖) :
    ∃ (G : Spectrum x.H) (U : ℝ → Unitary x.H x.H),
      Stone G U ∧ IsGraphCore G.operator (collisionCore x) ∧
        CountEvolution x F U ∧
        ∀ (n : ℕ) (u : x.H.E), u ∈ collisionCore x →
          finiteCount x n u → Graph G.operator u (F n u) := by
  let core := collisionCoreSubmodule x
  let P (n : ℕ) : Op x.H := x.F.number.P (Iic (n : ℝ))
  have hP (n : ℕ) (u : x.H.E) : finiteCount x n (P n u) := by
    change P n (P n u) = P n u
    have he : P n * P n = P n := by
      simpa only [P, inter_self] using
        (x.F.number.inter (Iic (n : ℝ)) (Iic (n : ℝ)) measurableSet_Iic measurableSet_Iic).symm
    exact DFunLike.congr_fun he u
  have hPnorm (n : ℕ) (u : x.H.E) : ‖P n u‖ ≤ ‖u‖ :=
    (Recognition.fromSpectral x.F.number).toEvents.contract measurableSet_Iic u
  let B (n : ℕ) : Op x.H := P n * F n * P n
  have hB {n N : ℕ} {u : x.H.E} (h : n + 1 ≤ N) (hu : finiteCount x n u) :
      B N u = F n u := by
    change P N (F N (P N u)) = F n u
    have hi : P N u = u := finiteCount_mono (by omega : n ≤ N) hu
    rw [hi, hcompat (by omega : n ≤ N) hu]
    exact finiteCount_mono h (hcount n hu)
  let A : FiniteCount.Action x.H := {
    core := occupationBelow x
    mono := fun n m h u hu =>
      (mem_occupationBelow m u).mpr (finiteCount_mono h ((mem_occupationBelow n u).mp hu))
    dense := (dense_collisionCore x).mono (by
      rintro u ⟨n, _, _, hn⟩
      exact mem_iUnion.mpr ⟨n, (mem_occupationBelow n u).mpr hn⟩)
    compression := B
    selfAdjoint := by
      intro n
      apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      intro u v
      have hPn : IsSelfAdjoint (P n) := x.F.number.symm _ measurableSet_Iic
      have hp := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hPn
      change ⟪P n (F n (P n u)), v⟫_ℂ = ⟪u, P n (F n (P n v))⟫_ℂ
      calc
        _ = ⟪F n (P n u), P n v⟫_ℂ := hp _ _
        _ = ⟪P n u, F n (P n v)⟫_ℂ := hsym n (hP n u) (hP n v)
        _ = _ := hp _ _
    C := C + 1
    C_pos := by positivity
    norm_le := by
      intro n
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro u
      change ‖P n (F n (P n u))‖ ≤ (C + 1) * ((n : ℝ) + 1) * ‖u‖
      calc
        _ ≤ ‖F n (P n u)‖ := hPnorm n _
        _ ≤ C * ((n : ℝ) + 1) * ‖P n u‖ := hnorm n (hP n u)
        _ ≤ (C + 1) * ((n : ℝ) + 1) * ‖u‖ := by
          gcongr
          · linarith
          · exact hPnorm n u
    propagate := by
      intro N n u h hu
      have hn := (mem_occupationBelow n u).mp hu
      exact (mem_occupationBelow (n + 1) _).mpr (hB h hn ▸ hcount n hn)
    consistent := by
      intro N n u h hu
      have hn := (mem_occupationBelow n u).mp hu
      exact (hB h hn).trans (hB le_rfl hn).symm }
  let value (u : core) := F u.property.choose u
  have hvalue (u : core) {n : ℕ} (hu : finiteCount x n u) : value u = F n u := by
    let m := u.property.choose
    have hm : finiteCount x m u := u.property.choose_spec.choose_spec.2
    change F m u = F n u
    rcases le_total m n with h | h
    · exact (hcompat h hm).symm
    · exact hcompat h hu
  have hgrade (u : core) {n : ℕ} (hu : finiteCount x n u) : finiteCount x (n + 1) (value u) := by
    rw [hvalue u hu]
    exact hcount n hu
  let K : core →ₗ[ℂ] core := {
    toFun := fun u => ⟨value u, u.property.choose + 1, D,
      henergy _ u.property.choose_spec.choose_spec.2,
      hcount _ u.property.choose_spec.choose_spec.2⟩
    map_add' := by
      intro u v
      let n := max u.property.choose v.property.choose
      have hu : finiteCount x n u := finiteCount_mono (le_max_left _ _)
        u.property.choose_spec.choose_spec.2
      have hv : finiteCount x n v := finiteCount_mono (le_max_right _ _)
        v.property.choose_spec.choose_spec.2
      have huv : finiteCount x n (u + v : core) := by
        change P n ((u : x.H.E) + (v : x.H.E)) = _
        rw [map_add, show P n u = u from hu, show P n v = v from hv]
        rfl
      apply Subtype.ext
      change value (u + v) = value u + value v
      rw [hvalue _ huv, hvalue _ hu, hvalue _ hv, Submodule.coe_add, map_add]
    map_smul' := by
      intro a u
      let n := u.property.choose
      have hu : finiteCount x n u := u.property.choose_spec.choose_spec.2
      have hau : finiteCount x n (a • u : core) := by
        change P n (a • (u : x.H.E)) = _
        rw [map_smul, show P n u = u from hu]
        rfl
      apply Subtype.ext
      change value (a • u) = a • value u
      rw [hvalue _ hau, hvalue _ hu, Submodule.coe_smul, map_smul] }
  let T : PartialOp x.H := LinearPMap.mk core (core.subtype.comp K)
  have hKsym (u v : core) :
      ⟪(K u : x.H.E), (v : x.H.E)⟫_ℂ =
        ⟪(u : x.H.E), (K v : x.H.E)⟫_ℂ := by
    let n := max u.property.choose v.property.choose
    have hu : finiteCount x n u := finiteCount_mono (le_max_left _ _)
      u.property.choose_spec.choose_spec.2
    have hv : finiteCount x n v := finiteCount_mono (le_max_right _ _)
      v.property.choose_spec.choose_spec.2
    change ⟪value u, (v : x.H.E)⟫_ℂ = ⟪(u : x.H.E), value v⟫_ℂ
    rw [hvalue _ hu, hvalue _ hv]
    exact hsym n hu hv
  have hT : IsSelfAdjoint T.closure := by
    change IsSelfAdjoint (LinearPMap.mk core (core.subtype.comp K)).closure
    apply isSelfAdjoint_closure_of_analytic_core K (dense_collisionCore x) hKsym
      (one_div_pos.mpr (show 0 < C + 1 by positivity))
    intro u z hz
    refine summable_count_filtered_core K (fun n u => finiteCount x n u) hC ?_
      u.property.choose_spec.choose_spec.2 z ?_
    · intro n v hv
      refine ⟨hgrade v hv, ?_⟩
      change ‖value v‖ ≤ C * ((n : ℝ) + 1) * ‖(v : x.H.E)‖
      rw [hvalue v hv]
      exact hnorm n hv
    · have hz' := (lt_div_iff₀ (show 0 < C + 1 by positivity)).mp hz
      nlinarith [norm_nonneg z]
  let U : BoundedInteraction.Group x.H :=
    ⟨A.unitaryGroup, A.unitaryGroup_add, A.unitaryGroup_continuous⟩
  have hderiv (u : T.domain) : HasDerivAt (fun t => U.U t u) (Complex.I • T u) 0 := by
    let n := u.property.choose
    have hn : finiteCount x n u := u.property.choose_spec.choose_spec.2
    have hd := A.unitaryGroup_hasDerivAt_zero ((mem_occupationBelow n _).mpr hn)
    change HasDerivAt (fun t => U.U t u) (Complex.I • B (n + 1) u) 0 at hd
    rw [hB le_rfl hn, ← hvalue u hn] at hd
    exact hd
  obtain ⟨G, hG, hclose⟩ := U.exists_spectrum_eq_closure T hT hderiv
  have hread (u : core) : Graph T.closure (u : x.H.E) (value u) := by
    apply QG.Recognition.graphMem.mpr
    exact LinearPMap.le_graph_of_le T.le_closure (T.mem_graph u)
  refine ⟨G, U.U, hG, ?_, ?_, ?_⟩
  · rw [hclose]
    have hc : T.IsClosable := hT.isClosed.isClosable.leIsClosable T.le_closure
    have he : {q : x.H.E × x.H.E |
        q.1 ∈ collisionCore x ∧ Graph T.closure q.1 q.2} = (T.graph : Set _) := by
      ext ⟨u, v⟩
      constructor
      · rintro ⟨hu, hv⟩
        let u' : core := ⟨u, hu⟩
        have hv' : value u' = v := QG.Spectral.graphUnique (hread u') hv
        rw [← hv']
        exact T.mem_graph u'
      · intro hv
        exact ⟨(QG.Recognition.graphMem.mpr hv).choose,
          QG.Recognition.graphMem.mpr (LinearPMap.le_graph_of_le T.le_closure hv)⟩
    intro u v
    rw [he, QG.Recognition.graphMem, ← hc.graph_closure_eq_closure_graph]
    rfl
  · exact ⟨A, fun n v => mem_occupationBelow n v, fun _ => rfl, fun _ => rfl⟩
  · intro n u hu hn
    let u' : core := ⟨u, hu⟩
    rw [hclose, ← hvalue u' hn]
    exact hread u'

end QG.Scalar.Integration.RegisteredSplitting
