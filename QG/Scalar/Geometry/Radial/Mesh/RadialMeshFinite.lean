import QG.Scalar.Geometry.Radial.Mesh.RadialMeshLocalModes
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshMomentWidth

/-! The cutoff and exact scalar synthesis for an installed physical stage. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate Pointwise

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule r)
open QG.Scalar.Laboratory

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

private def angularEmbedding (N : ℕ) :
    (Σ l : Fin (N + 1), Fin (2 * l.val + 1)) ↪ SolidHarmonicIndex where
  toFun i := ⟨i.1.val, i.2⟩
  inj' := by
    rintro ⟨l, i⟩ ⟨m, j⟩ h
    have hl : l = m := Fin.ext (congrArg Sigma.fst h)
    subst m
    obtain rfl : i = j := heq_iff_eq.mp (Sigma.mk.inj_iff.mp h).2
    rfl

/-- Keep every spherical multiplet of degree at most `N`, and every
log frequency of absolute value at most `N`. -/
def radialMeshCutoff (N : ℕ) : Finset RadialMeshIndex :=
  Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ (Finset.univ.map (angularEmbedding N))

theorem radialMesh_mem_cutoff (N : ℕ) (i : RadialMeshIndex) :
    i ∈ radialMeshCutoff N ↔ logAngularOrder Prod.fst (fun j : RadialMeshIndex => j.2.1) i ≤ N := by
  rcases i with ⟨m, l, q⟩
  rw [radialMeshCutoff, Finset.mem_product, Finset.mem_Icc, logAngularOrder, max_le_iff]
  change ((-(N : ℤ) ≤ m ∧ m ≤ N) ∧ _) ↔ m.natAbs ≤ N ∧ l ≤ N
  constructor
  · rintro ⟨hm, hl⟩
    obtain ⟨⟨l', q'⟩, _, he⟩ := Finset.mem_map.mp hl
    have he' : l'.val = l := congrArg Sigma.fst he
    exact ⟨by omega, by omega⟩
  · rintro ⟨hm, hl⟩
    refine ⟨by omega, Finset.mem_map.mpr ⟨⟨⟨l, by omega⟩, q⟩, Finset.mem_univ _, rfl⟩⟩

theorem radialMesh_card_cutoff (N : ℕ) :
    (radialMeshCutoff N).card ≤ (2 * N + 1) * (N + 1) * (2 * N + 1) := by
  rw [radialMeshCutoff, Finset.card_product, Int.card_Icc, Finset.card_map, Finset.card_univ,
    Fintype.card_sigma]
  have hz : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [hz, mul_assoc]
  gcongr
  calc
    (∑ l : Fin (N + 1), Fintype.card (Fin (2 * l.val + 1))) ≤
        ∑ _ : Fin (N + 1), (2 * N + 1) := by
      apply Finset.sum_le_sum
      intro l _
      simp only [Fintype.card_fin]
      omega
    _ = _ := by simp

/-- The scalar window data on the actual apertures of a physical stage.
Each window has its own fixed-length log chart. -/
structure RadialMeshWindows (s : Schedule) (j : ℕ) where
  count : ℕ
  period : ℝ
  period_pos : 0 < period
  left : Fin count → ℝ
  window : Fin count → Space3 → ℝ
  measurable : ∀ i, Measurable (window i)
  supported : ∀ i k, k ∉ radialMeshBand (left i) period → window i k = 0
  contraction : ∀ k, ∑ i, window i k ^ 2 ≤ 1
  plateau : ∀ k, (r j ^ s.m j)⁻¹ ≤ ‖k‖ → ‖k‖ ≤ s.band j →
    ∑ i, window i k ^ 2 = 1

variable {s : Schedule} {j : ℕ}

abbrev RadialMeshWindows.Cutoff (_ : RadialMeshWindows s j) :=
  ↥(radialMeshCutoff ⌈s.band j ^ (32 : ℕ)⌉₊)

/-- The canonical local scalar amplitude used on both sides of the
weighted orthogonal cutoff. -/
def RadialMeshWindows.mode (W : RadialMeshWindows s j)
    (q : Fin W.count × W.Cutoff) : Amp :=
  letI : Fact (0 < W.period) := ⟨W.period_pos⟩
  radialMeshWindowMode W.period (W.left q.1) (W.window q.1) q.2.val


/-- Gram matrix of the positively weighted rank-one summands in stage coordinates. -/
def radialMeshGram {ι κ : Type*} [Fintype ι] (c : ι → κ → ℂ) : Matrix κ κ ℂ :=
  fun i l => ∑ q, c q i * conj (c q l)

theorem radialMeshGram_hermitian {ι κ : Type*} [Fintype ι] (c : ι → κ → ℂ) :
    (radialMeshGram c).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i l
  change conj (∑ q, c q l * conj (c q i)) = _
  simp only [radialMeshGram, map_sum, map_mul, Complex.conj_conj, mul_comm]

theorem RadialMeshWindows.scalar_finrank (W : RadialMeshWindows s j) :
    (Set.range W.mode).finrank ℂ ≤
      W.count * ((2 * ⌈s.band j ^ (32 : ℕ)⌉₊ + 1) * (⌈s.band j ^ (32 : ℕ)⌉₊ + 1) *
        (2 * ⌈s.band j ^ (32 : ℕ)⌉₊ + 1)) := by
  refine (finrank_range_le_card (R := ℂ) W.mode).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  gcongr
  exact radialMesh_card_cutoff _


private theorem radialMesh_window_sum (W : RadialMeshWindows s j) (z : Amp) (k : Space3) :
    letI : Fact (0 < W.period) := ⟨W.period_pos⟩
    (∑ i, W.window i k • ∑ q : W.Cutoff,
      pairAmp (W.mode (i, q)) z * radialMeshLocalMode W.period (W.left i) q.val k) =
    ∑ i, W.window i k • radialMeshLocalReconstruction W.period (W.left i)
      (radialMeshCutoff ⌈s.band j ^ (32 : ℕ)⌉₊) (fun p => W.window i p • z p sc) k := by
  let : Fact (0 < W.period) := ⟨W.period_pos⟩
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simp only [RadialMeshWindows.mode, ← radialMeshCoefficient_pairAmp,
    radialMeshLocalReconstruction, smul_eq_mul]
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach _ (fun q =>
    radialMeshCoefficient W.period (W.left i) (fun p => W.window i p • z p sc) q *
      radialMeshLocalMode W.period (W.left i) q k)


/-- The scalar part of the actual stage matrix can be checked in the
existing orthonormal stage modes. The premises identify its scalar block
via its amplitudes in these modes. Any TT block must supply its own
coordinates and scalar-decoupling equality. -/
theorem radialMesh_stage_scalar (S : Stage s j) (W : RadialMeshWindows s j)
    {z : Amp} (hz : Amplitude z)
    (c : Fin W.count × W.Cutoff → Fin S.modes.d → ℂ)
    (hV : ∀ q, W.mode q = ∑ i, c q i • S.modes.b i)
    (hM : ∀ i l, S.mesh i l = ∑ q, c q i * conj (c q l)) :
    letI : Fact (0 < W.period) := ⟨W.period_pos⟩
    (fun k => S.project z k sc) = fun k => ∑ i, W.window i k •
      radialMeshLocalReconstruction W.period (W.left i)
        (radialMeshCutoff ⌈s.band j ^ (32 : ℕ)⌉₊) (fun p => W.window i p • z p sc) k := by
  let : Fact (0 < W.period) := ⟨W.period_pos⟩
  rw [stage_project_scalar_eq_window_reconstruction S hz W.mode c W.window
    (fun q => radialMeshLocalMode W.period (W.left q.1) q.2.val) hV hM (by
      intro q k
      simp [RadialMeshWindows.mode, radialMeshWindowMode])]
  exact funext (radialMesh_window_sum W z)


/-- Installed TT summands with zero scalar component leave the scalar
reconstruction unchanged. This uses the same stage and its full matrix. -/
theorem radialMesh_stage_scalar_withTT {ι : Type*} [Fintype ι]
    (S : Stage s j) (W : RadialMeshWindows s j) {z : Amp} (hz : Amplitude z)
    (c : Fin W.count × W.Cutoff → Fin S.modes.d → ℂ)
    (vTT : ι → Amp) (cTT : ι → Fin S.modes.d → ℂ)
    (hV : ∀ q, W.mode q = ∑ i, c q i • S.modes.b i)
    (hVT : ∀ q, vTT q = ∑ i, cTT q i • S.modes.b i)
    (hTT : ∀ q k, vTT q k sc = 0)
    (hM : S.mesh = radialMeshGram c + radialMeshGram cTT) :
    letI : Fact (0 < W.period) := ⟨W.period_pos⟩
    (fun k => S.project z k sc) = fun k => ∑ i, W.window i k •
      radialMeshLocalReconstruction W.period (W.left i)
        (radialMeshCutoff ⌈s.band j ^ (32 : ℕ)⌉₊) (fun p => W.window i p • z p sc) k := by
  let : Fact (0 < W.period) := ⟨W.period_pos⟩
  have h := stage_project_eq_rankOne_sum S hz (Sum.elim W.mode vTT) (Sum.elim c cTT)
    (by rintro (q | q); exact hV q; exact hVT q)
    (by intro i l; rw [hM, Matrix.add_apply, radialMeshGram, radialMeshGram, Fintype.sum_sum_type]; rfl)
  funext k
  rw [h]
  simp only [Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply,
    Sum.elim_inl, Sum.elim_inr, hTT, smul_zero, Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (radialMesh_window_sum W z k)
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp [RadialMeshWindows.mode, radialMeshWindowMode, Complex.real_smul, smul_eq_mul]
  ring

theorem RadialMeshWindows.window_abs_le_one (W : RadialMeshWindows s j)
    (i : Fin W.count) (k : Space3) : |W.window i k| ≤ 1 := by
  have h : W.window i k ^ 2 ≤ ∑ l, W.window l k ^ 2 :=
    Finset.single_le_sum (fun l _ => sq_nonneg (W.window l k)) (Finset.mem_univ i)
  have hh := h.trans (W.contraction k)
  rw [← sq_abs] at hh
  nlinarith [abs_nonneg (W.window i k)]

/-- Build the consumer on the existing stage after its installed matrix
and the quantitative spectral moment estimate are supplied. -/
def radialMesh_scalarLogAngularMesh {ι : Type*} [Fintype ι]
    (S : Stage s j) (W : RadialMeshWindows s j) {z : Amp} (hz : Amplitude z) (order : ℕ)
    (c : Fin W.count × W.Cutoff → Fin S.modes.d → ℂ)
    (vTT : ι → Amp) (cTT : ι → Fin S.modes.d → ℂ)
    (hV : ∀ q, W.mode q = ∑ i, c q i • S.modes.b i)
    (hVT : ∀ q, vTT q = ∑ i, cTT q i • S.modes.b i)
    (hTT : ∀ q k, vTT q k sc = 0)
    (hM : S.mesh = radialMeshGram c + radialMeshGram cTT)
    (hMoment : letI : Fact (0 < W.period) := ⟨W.period_pos⟩
      ∀ i, Summable (fun l : RadialMeshIndex =>
        (logAngularOrder Prod.fst (fun j : RadialMeshIndex => j.2.1) l : ℝ) ^ (2 * order) *
        ‖radialMeshCoefficient W.period (W.left i) (fun k => W.window i k • z k sc) l‖ ^ 2)) :
    ScalarLogAngularMesh S z order := by
  letI : Fact (0 < W.period) := ⟨W.period_pos⟩
  let f (i : Fin W.count) (k : Space3) := W.window i k • z k sc
  let K := radialMeshCutoff ⌈s.band j ^ (32 : ℕ)⌉₊
  have hLp (i : Fin W.count) : MemLp (f i) 2 volume := by
    refine (hz.1 sc).of_le_mul (c := 1)
      ((W.measurable i).aestronglyMeasurable.smul (hz.1 sc).aestronglyMeasurable)
      (.of_forall fun k => ?_)
    change ‖W.window i k • z k sc‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (W.window_abs_le_one i k) (norm_nonneg _)
  refine {
    windowCount := W.count
    Mode := RadialMeshIndex
    window := W.window
    reconstruction := fun i => radialMeshLocalReconstruction W.period (W.left i) K (f i)
    frequency := Prod.fst
    degree := fun q => q.2.1
    coefficient := fun i => radialMeshCoefficient W.period (W.left i) (f i)
    measurableWindow := W.measurable
    contraction := W.contraction
    plateau := W.plateau
    reconstruct := .of_forall (congrFun (radialMesh_stage_scalar_withTT S W hz c vTT cTT hV hVT hTT hM))
    localLp := fun i => (hLp i).sub (memLp_finsetSum K fun q _ => by
      change MemLp (radialMeshCoefficient W.period (W.left i) (f i) q •
        radialMeshLocalMode W.period (W.left i) q) 2 volume
      exact (radialMeshLocalMode_memLp q).const_smul _)
    parseval := fun i => ?_
    summableMoment := hMoment }
  rw [radialMeshLocal_parseval (hLp i) (.of_forall fun k hk => by simp [f, W.supported i k hk]) K]
  apply tsum_congr
  intro q
  simp only [K, radialMesh_mem_cutoff]
  by_cases h : logAngularOrder Prod.fst (fun j : RadialMeshIndex => j.2.1) q ≤ ⌈s.band j ^ (32 : ℕ)⌉₊
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_ge h]

end QG.Scalar.Geometry
