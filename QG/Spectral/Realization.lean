import QG.Spectral.MatrixDomain
import QG.Spectral.Coercive
import QG.Spectral.CompactDiagonal

/-! The positive realization of a sparse coercive matrix. Conjugating by the
inverse square-root weight gives a bounded coercive form. Its domain, both
norm bounds, compactness and the basis columns are tracked on the original
Hilbert space. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {ι : Type} {b : HilbertBasis ι ℂ H.E} {S : Spectrum H}
    {T : ι → ι → ℂ} {d : ι → ℝ} {N : ℕ} {c C L : ℝ}

theorem compactInverseWeight (b : HilbertBasis ι ℂ H.E) (hd : ∀ i, 1 ≤ d i)
    (ht : Tendsto d cofinite atTop) {p : ℝ} (hp : 0 < p) :
    IsCompactOperator (inversePower (weightSpectrum b d) p) := by
  have hz (i : ι) : (↑(d i ^ p) : ℂ) - 0 ≠ 0 := by
    rw [sub_zero, Complex.ofReal_ne_zero]
    exact (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hd i)) _).ne'
  obtain ⟨R, hr, he⟩ := compact_resolvent_diagonal b (weightGraph b d p)
    ((tendsto_rpow_atTop hp).comp ht) hz
  rwa [← he.unique (inversePowerAt (weightNonnegative b d hd) hp.le).1]

/-- Core transfer for equivalent domains, in the direction of the graph bound. -/
theorem IsGraphCore.ofBound {A B : PartialOp H} {D : Set H.E} (h : IsGraphCore A D)
    (hb : B.IsClosed) (hd : A.domain = B.domain)
    (he : ∀ x y z, Graph A x y → Graph B x z → ‖z‖ ^ 2 ≤ C * ‖y‖ ^ 2) :
    IsGraphCore B D := by
  intro x z
  constructor
  · intro hz
    obtain ⟨y, hy⟩ := graphExists.mp (show x ∈ A.domain by rw [hd]; exact hz.choose)
    obtain ⟨v, w, hvw, hv, hw⟩ := h.approximate hy
    choose u hu using fun n => graphExists.mp
      (show v n ∈ B.domain by rw [← hd]; exact (hvw n).2.choose)
    have ht : Tendsto u atTop (𝓝 z) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hl : Tendsto (fun n => C * ‖w n - y‖ ^ 2) atTop (𝓝 0) := by
        simpa using (((hw.sub (tendsto_const_nhds (x := y))).norm.pow 2).const_mul C)
      have hsq : Tendsto (fun n => dist (u n) z ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) hl
        rw [dist_eq_norm]
        exact he _ _ _ (graphSub (hvw n).2 hy) (graphSub (hu n) hz)
      simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using hsq.sqrt
    exact mem_closure_of_tendsto (hv.prodMk_nhds ht)
      (Eventually.of_forall fun n => ⟨(hvw n).1, hu n⟩)
  · exact fun hx => graphMem.mpr (closure_minimal (t := (B.graph : Set (H.E × H.E)))
      (fun _ hp => graphMem.mp hp.2) hb hx)

private theorem normalized_columns (h : CoerciveMatrix T d N c C L)
    (P : Op H) (hp : ∀ m n, b.repr (P (b n)) m = normalizedEntry T d m n)
    (hg : ∀ x y, Graph S.operator (inversePower (weightSpectrum b d) (1 / 2) x) y ↔
      P x = inversePower (weightSpectrum b d) (1 / 2) y) :
    MatrixColumns S.operator b T := by
  obtain ⟨_, _, _, _, cols⟩ := exists_closed_symmetric_columns b T h.hermitian h.sparse.finiteCol
  intro n
  obtain ⟨y, _, hy⟩ := cols n
  have hi := inversePowerGraph (weightNonnegative b d h.weight) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  let a (i : ι) : ℂ := ↑(Real.sqrt (d i))
  have ha (i : ι) : a i ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (zero_lt_one.trans_le (h.weight i))).ne'
  have hx : Graph ((weightSpectrum b d).power (1 / 2)) (b n) (a n • b n) := by
    simpa only [a, Real.sqrt_eq_rpow] using weightBasis b d (1 / 2) n
  refine ⟨y, ?_, hy⟩
  have he : P (a n • b n) = inversePower (weightSpectrum b d) (1 / 2) y := by
    symm
    apply (hi _ _).mp
    apply (weightGraph _ _ _ _ _).mpr
    intro i
    rw [hy, map_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hp,
      ← Real.sqrt_eq_rpow]
    change T i n = a i * (a n * ((a i)⁻¹ * T i n * (a n)⁻¹))
    field_simp [ha i, ha n]
  have ho := (hg _ _).mpr he
  rwa [(hi _ _).mp hx] at ho

/-- Both estimates are uniform in the matrix under the specified constants.
No hypothesis on the squared ratios is used in this construction. -/
theorem CoerciveMatrix.realize (h : CoerciveMatrix T d N c C L) (b : HilbertBasis ι ℂ H.E)
    (ht : Tendsto d cofinite atTop) :
    ∃ S : Spectrum H, MatrixRealization S b T ∧
      IsCompactOperator (S.bounded (inverseShift id)) ∧
      S.root.domain = ((weightSpectrum b d).power (1 / 2)).domain ∧
      ∀ v w z, Graph ((weightSpectrum b d).power (1 / 2)) v w → Graph S.root v z →
        c * ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ N * (C * Real.sqrt L) * ‖w‖ ^ 2 := by
  let D := weightSpectrum b d
  have hd := weightNonnegative b d h.weight
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  let K := inversePower D (1 / 2)
  have hkr : K.range = (D.power (1 / 2)).domain := inversePowerRange hd hhalf.le
  have hkd : DenseRange K := by
    change Dense (K.range : Set H.E)
    rw [hkr]
    exact (powerSelfAdjoint _ _).dense_domain
  obtain ⟨P, hp, hb, he, hl⟩ := h.boundedNormalization b
  obtain ⟨S, hs, hc, hr, hf, hg⟩ := compactCoerciveFormSpectrum K P
    (inversePowerSelfAdjoint hd hhalf.le) (compactInverseWeight b h.weight ht hhalf)
    (inversePowerInj hd hhalf.le) hkd hp h.pos hl
  have hdom := hr.trans hkr
  have hnorm (v w z : H.E) (hw : Graph (D.power (1 / 2)) v w) (hz : Graph S.root v z) :
      c * ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ N * (C * Real.sqrt L) * ‖w‖ ^ 2 := by
    have hx : K w = v := (inversePowerGraph hd hhalf.le _ _).mp hw
    have hz' : Graph S.root (K w) z := hx.symm ▸ hz
    have hpair := (hf w w ⟪z,z⟫_ℂ).mp ⟨z, z, hz', hz', rfl⟩
    have hsq : ‖z‖ ^ 2 = (⟪w,P w⟫_ℂ).re := by
      rw [hpair]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) z).symm
    rw [hsq]
    refine ⟨hl w, (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)⟩
    exact (mul_le_mul_of_nonneg_left (P.le_of_opNorm_le hb w) (norm_nonneg _)).trans_eq (by ring)
  refine ⟨S, ⟨hs, normalized_columns h P he hg, ?_⟩, hc, hdom, hnorm⟩
  exact (weightCore b d (1 / 2)).ofBound (multClosed S radMeas) hdom.symm
    fun v w z hw hz => (hnorm v w z hw hz).2

end QG.Spectral
