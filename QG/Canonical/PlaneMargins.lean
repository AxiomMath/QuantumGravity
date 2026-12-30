import QG.Canonical.CurrentForm

/-! Uniform positivity of the lapse and spatial metric along compact variations. -/

noncomputable section

namespace QG.Canonical.Energy

open QG.ScalarModel QG.Geometry Matrix Filter Metric Set
open scoped Topology

private theorem compact_positive {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    {t₀ : T} {K : Set X} (hK : IsCompact K) {F : T × X → ℝ} (hF : Continuous F)
    (h₀ : ∀ x ∈ K, 0 < F (t₀, x)) :
    ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, 0 < F (t, x) := by
  apply hK.eventually_forall_of_forall_eventually
  intro x hx
  have hp : (t₀, x) ∈ F ⁻¹' Ioi (0 : ℝ) := h₀ x hx
  exact (isOpen_Ioi.preimage hF).mem_nhds hp

private theorem posDef_of_unit_vectors {H : Mat3} (hH : H.IsHermitian)
    (hq : ∀ q ∈ sphere (0 : Axis → ℝ) 1, 0 < q ⬝ᵥ (H *ᵥ q)) : H.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos hH fun q hq0 => ?_
  have hn := norm_pos_iff.mpr hq0
  let u : Axis → ℝ := ‖q‖⁻¹ • q
  have hu : u ∈ sphere (0 : Axis → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp only [u, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hp := hq u hu
  simp only [u, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hp
  simp only [star_trivial]
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp (inv_nonneg.mpr hn.le))
    (inv_nonneg.mpr hn.le)

private theorem continuous_matrix_quadratic {X : Type*} [TopologicalSpace X]
    {A : X → Mat3} {q : X → Axis → ℝ} (hA : ∀ i j, Continuous (fun x => A x i j))
    (hq : ∀ i, Continuous (fun x => q x i)) :
    Continuous (fun x => q x ⬝ᵥ (A x *ᵥ q x)) := by
  simp only [dotProduct, mulVec]
  exact continuous_finsetSum _ fun i _ =>
    (hq i).mul (continuous_finsetSum _ fun j _ => (hA i j).mul (hq j))

theorem plane_margins {c : Constants} {y : Amp} {a v w : Aux}
    (h : RegularPoint c y a) (hv : variation v) (hw : variation w) :
    ∀ᶠ t : ℝ × ℝ in 𝓝 0, ∀ x,
      let b := a + t.1 • v + t.2 • w
      (spatialMetric c y b x).PosDef ∧ 0 < 1 + b.2.1 x := by
  let K := (tsupport v.1.1 ∪ tsupport w.1.1) ∪ (tsupport v.2.1 ∪ tsupport w.2.1)
  have hvu := hv v.1.1 (by simp [auxFields])
  have hwu := hw w.1.1 (by simp [auxFields])
  have hvn := hv v.2.1 (by simp [auxFields])
  have hwn := hw w.2.1 (by simp [auxFields])
  have hK : IsCompact K := (hvu.1.union hwu.1).union (hvn.1.union hwn.1)
  let H := spatialMetric c y a
  have hHpos (x : Space3) : (H x).PosDef := h.positive x
  let e (t : ℝ × ℝ) (x : Space3) := t.1 * v.1.1 x + t.2 * w.1.1 x
  let A (t : ℝ × ℝ) (x : Space3) := H x + e t x • (1 : Mat3)
  let N (t : ℝ × ℝ) (x : Space3) := 1 + a.2.1 x + (t.1 * v.2.1 x + t.2 * w.2.1 x)
  have hMetric (t : ℝ × ℝ) (x : Space3) :
      spatialMetric c y (a + t.1 • v + t.2 • w) x = A t x := by
    have hu : (a + t.1 • v + t.2 • w).1.1 x = a.1.1 x + t.1 * v.1.1 x + t.2 * w.1.1 x := rfl
    ext i j
    simp only [spatialMetric, hu, A, H, e, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, kr]
    ring
  have hLapse (t : ℝ × ℝ) (x : Space3) : 1 + (a + t.1 • v + t.2 • w).2.1 x = N t x := by
    change 1 + (a.2.1 x + t.1 * v.2.1 x + t.2 * w.2.1 x) = _
    dsimp only [N]
    ring
  have hE : Continuous (fun z : (ℝ × ℝ) × Space3 => e z.1 z.2) :=
    (continuous_fst.fst.mul ((hvu.2 1).continuous.comp continuous_snd)).add
      (continuous_fst.snd.mul ((hwu.2 1).continuous.comp continuous_snd))
  have hA (i j : Axis) : Continuous (fun z : (ℝ × ℝ) × Space3 => A z.1 z.2 i j) := by
    have hH : Continuous (fun x => H x i j) := (h.metric i j).continuous
    simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (hH.comp continuous_snd).add (hE.mul continuous_const)
  have hN : Continuous (fun z : (ℝ × ℝ) × Space3 => N z.1 z.2) :=
    (continuous_const.add (h.n.continuous.comp continuous_snd)).add
      ((continuous_fst.fst.mul ((hvn.2 1).continuous.comp continuous_snd)).add
      (continuous_fst.snd.mul ((hwn.2 1).continuous.comp continuous_snd)))
  have hPos : ∀ᶠ t : ℝ × ℝ in 𝓝 0, ∀ x ∈ K, 0 < N t x := by
    apply compact_positive hK hN
    intro x _
    simpa [N] using h.lapse x
  let S := sphere (0 : Axis → ℝ) 1
  have hQuadratic : Continuous (fun z : (ℝ × ℝ) × (Space3 × (Axis → ℝ)) =>
      z.2.2 ⬝ᵥ (A z.1 z.2.1 *ᵥ z.2.2)) := by
    apply continuous_matrix_quadratic
    · intro i j
      exact (hA i j).comp (continuous_fst.prodMk continuous_snd.fst)
    · intro i
      exact (continuous_apply i).comp continuous_snd.snd
  have hPosMatrix : ∀ᶠ t : ℝ × ℝ in 𝓝 0, ∀ z ∈ K ×ˢ S,
      0 < z.2 ⬝ᵥ (A t z.1 *ᵥ z.2) := by
    apply compact_positive (hK.prod (isCompact_sphere _ _)) hQuadratic
    intro z hz
    have hz0 : z.2 ≠ 0 := by
      intro hzero
      have hn := mem_sphere_zero_iff_norm.mp hz.2
      simp [hzero] at hn
    have hp := (hHpos z.1).dotProduct_mulVec_pos hz0
    simpa only [A, e, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, zero_smul,
      star_trivial] using hp
  filter_upwards [hPos, hPosMatrix] with t ht htm x
  dsimp only
  rw [hMetric, hLapse]
  by_cases hx : x ∈ K
  · refine ⟨posDef_of_unit_vectors ?_ (fun q hq => htm (x, q) ⟨hx, hq⟩), ht x hx⟩
    exact isHermitian_iff_isSymm.mpr
      ((isHermitian_iff_isSymm.mp (hHpos x).isHermitian).add (isSymm_one.smul _))
  · have huV : v.1.1 x = 0 := image_eq_zero_of_notMem_tsupport fun he => hx (Or.inl (Or.inl he))
    have huW : w.1.1 x = 0 := image_eq_zero_of_notMem_tsupport fun he => hx (Or.inl (Or.inr he))
    have hnV : v.2.1 x = 0 := image_eq_zero_of_notMem_tsupport fun he => hx (Or.inr (Or.inl he))
    have hnW : w.2.1 x = 0 := image_eq_zero_of_notMem_tsupport fun he => hx (Or.inr (Or.inr he))
    constructor
    · simpa only [A, e, huV, huW, mul_zero, add_zero, zero_smul] using hHpos x
    · simpa only [N, hnV, hnW, mul_zero, add_zero] using h.lapse x

end QG.Canonical.Energy
