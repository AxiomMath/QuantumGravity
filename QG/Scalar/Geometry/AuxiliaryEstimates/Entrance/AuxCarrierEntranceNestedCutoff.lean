import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCutoffLp

/-! An interior (L^4) estimate between two cutoffs for the physical vacuum operator. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Geometry
open scoped ENNReal Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private lpNorm_norm_sum_le from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCutoffLp
open private physicalVacuumDivergence_cutoff physicalVacuumDivergence_eq_sum from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCutoff

private theorem partialD_eventuallyEq {f g : Function3} {x : Space3}
    (h : f =ᶠ[𝓝 x] g) (i : Axis) : partialD f i =ᶠ[𝓝 x] partialD g i :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ hp => DFunLike.congr_fun hp (axis i)

private theorem cutoff_eqOnJets {ψ : Function3} (a : Aux) {x : Space3}
    (h : ψ =ᶠ[𝓝 x] 1) (j : AuxiliarySlot) :
    auxiliarySlot (cutAux ψ a) j x = auxiliarySlot a j x ∧
      (∀ i, partialD (auxiliarySlot (cutAux ψ a) j) i x = partialD (auxiliarySlot a j) i x) ∧
      (∀ i k, partialD (partialD (auxiliarySlot (cutAux ψ a) j) k) i x =
        partialD (partialD (auxiliarySlot a j) k) i x) := by
  have he : auxiliarySlot (cutAux ψ a) j =ᶠ[𝓝 x] auxiliarySlot a j := by
    rw [auxiliarySlot_cutAux]
    exact h.mono fun z hz => by change ψ z * auxiliarySlot a j z = _; rw [hz]; exact one_mul _
  exact ⟨he.eq_of_nhds, fun i => (partialD_eventuallyEq he i).eq_of_nhds,
    fun i k => (partialD_eventuallyEq (partialD_eventuallyEq he k) i).eq_of_nhds⟩

private theorem cutoff_vacuum_eq_zero_outside (c : Constants) {a : Aux} {χ : Function3}
    (hχ : ContDiff ℝ 2 χ) (ha : ∀ j, ContDiff ℝ 2 (auxiliarySlot a j))
    {x : Space3} (hx : x ∉ tsupport χ) (j : AuxiliarySlot) :
    divergence (fun i p => physicalVacuumFlux c (cutAux χ a) p i j) x = 0 := by
  have hzero : χ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  have h (j : AuxiliarySlot) : auxiliarySlot (cutAux χ a) j =ᶠ[𝓝 x] 0 := by
    rw [auxiliarySlot_cutAux]
    exact hzero.mono fun z hz => by change χ z * auxiliarySlot a j z = _; rw [hz]; exact zero_mul _
  have hb (j : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot (cutAux χ a) j) := by
    rw [auxiliarySlot_cutAux]
    exact hχ.mul (ha j)
  rw [physicalVacuumDivergence_eq_sum c hb]
  have hJets (i k : Axis) (j : AuxiliarySlot) :
      partialD (partialD (auxiliarySlot (cutAux χ a) j) k) i x = 0 := by
    have he := (partialD_eventuallyEq (partialD_eventuallyEq (h j) k) i).eq_of_nhds
    simpa only [partialD_zero, Pi.zero_apply] using he
  simp only [hJets, mul_zero, Finset.sum_const_zero]

/-- Sum of the Cartesian Hessian (L^4) norms of all auxiliary components. -/
def auxiliaryHessianL4 (a : Aux) : ℝ :=
  ∑ l : (AuxiliarySlot × Axis) × Axis,
    lpNorm (partialD (partialD (auxiliarySlot a l.1.1) l.1.2) l.2) 4 volume

/-- Sum of the auxiliary value (L^4) norms. -/
def auxiliaryValueL4 (a : Aux) : ℝ := ∑ j : AuxiliarySlot, lpNorm (auxiliarySlot a j) 4 volume

private theorem auxiliaryDiagHessianL4_le (a : Aux) :
    ∑ l : AuxiliarySlot × Axis, lpNorm (partialD (partialD (auxiliarySlot a l.1) l.2) l.2) 4 volume ≤
      auxiliaryHessianL4 a := by
  let e : AuxiliarySlot × Axis ↪ (AuxiliarySlot × Axis) × Axis :=
    ⟨fun l => (l,l.2), fun _ _ h => congrArg Prod.fst h⟩
  let v (l : (AuxiliarySlot × Axis) × Axis) :=
    lpNorm (partialD (partialD (auxiliarySlot a l.1.1) l.1.2) l.2) 4 volume
  calc
    _ = ∑ l ∈ Finset.univ.map e, v l := by rw [Finset.sum_map]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => lpNorm_nonneg)

private theorem lpNorm_two_add {f g : Function3} (hf : MemLp f 4 volume) :
    lpNorm (fun x => f x + g x) 4 volume ≤ lpNorm f 4 volume + lpNorm g 4 volume :=
  lpNorm_add_le hf (by norm_num)

private theorem lpNorm_scale_le (r : ℝ) {f : Function3} (hr : 0 ≤ r)
    {A : ℝ} (hf : lpNorm f 4 volume ≤ A) :
    lpNorm (fun x => r * f x) 4 volume ≤ r * A := by
  change lpNorm (r • f) 4 volume ≤ _
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left hf hr

private theorem memLp_norm_sum {ι : Type*} [Fintype ι] (f : ι → Function3) (p : ℝ≥0∞)
    (hf : ∀ i, MemLp (f i) p volume) : MemLp (fun x => ∑ i, ‖f i x‖) p volume := by
  rw [show (fun x => ∑ i, ‖f i x‖) = (∑ i, fun x => ‖f i x‖) by funext x; rw [Finset.sum_apply]]
  exact memLp_finsetSum' _ fun i _ => (hf i).norm

/-- One step of absorption. The outer cutoff is identically one near the
support of the inner cutoff. The only costs on its Hessian are the small
value bound, the small principal coefficient, and the tunable interpolation
parameter times the first derivative bound of the inner cutoff. -/
theorem exists_nestedCutoff_hessian_L4_with_remainder (c : Constants) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 ≤ C₁ ∧
      ∀ {a : Aux} (_ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot a j))
      {χ ψ : Function3} (_hχ : ContDiff ℝ ∞ χ) (_hψ : ContDiff ℝ ∞ ψ)
      (_hχK : HasCompactSupport χ) (_hψK : HasCompactSupport ψ)
      (_hχRange : ∀ x, ‖χ x‖ ≤ 1) (_hψOne : ∀ x ∈ tsupport χ, ψ =ᶠ[𝓝 x] 1)
      {A U M B₁ B₂ ε : ℝ} {W : Function3},
      0 ≤ A → 0 ≤ U → (∀ x, 0 ≤ W x) → MemLp ((tsupport χ).indicator W) 4 volume → 0 ≤ M → 0 ≤ B₁ → 0 ≤ B₂ → 0 < ε →
      (∀ j x, ‖auxiliarySlot (cutAux ψ a) j x‖ ≤ M) →
      (∀ i x, ‖partialD χ i x‖ ≤ B₁) →
      (∀ i k x, ‖partialD (partialD χ k) i x‖ ≤ B₂) →
      (∀ j x, x ∈ tsupport χ →
        ‖divergence (fun i p => physicalVacuumFlux c a p i j) x‖ ≤ A *
          ((∑ l : AuxiliarySlot × Axis, ‖partialD (auxiliarySlot a l.1) l.2 x‖) ^ 2 +
            U * (∑ l : (AuxiliarySlot × Axis) × Axis,
              ‖partialD (partialD (auxiliarySlot a l.1.1) l.1.2) l.2 x‖) + W x)) →
      auxiliaryHessianL4 (cutAux χ a) ≤ C₀ *
        ((A * (7 * (Fintype.card (AuxiliarySlot × Axis) : ℝ) * M + U) + 2 * C₁ * B₁ * ε) *
            auxiliaryHessianL4 (cutAux ψ a) +
         ((2 * C₁ * B₁) * (9 / (4 * ε)) + C₁ * B₂) * auxiliaryValueL4 (cutAux ψ a) +
         A * lpNorm ((tsupport χ).indicator W) 4 volume) := by
  obtain ⟨C,hC,hEll⟩ := exists_cutoff_hessian_L4 c
  obtain ⟨K,hK,hComm⟩ := exists_physicalVacuumDivergence_cutoff_bound c
  let N : ℝ := Fintype.card AuxiliarySlot
  refine ⟨C * N,K,mul_pos hC (Nat.cast_pos.mpr Fintype.card_pos),hK, ?_⟩
  intro a ha χ ψ hχ hψ hχK hψK hχRange hψOne A U M B₁ B₂ ε W hA hU hW hIm hM hB₁ hB₂ hε hSup hB₁' hB₂' hSource
  let b := cutAux ψ a
  let v (j : AuxiliarySlot) := auxiliarySlot b j
  let g (l : AuxiliarySlot × Axis) := partialD (v l.1) l.2
  let h (l : (AuxiliarySlot × Axis) × Axis) := partialD (g l.1) l.2
  let V : Function3 := fun x => ∑ l, ‖v l x‖
  let G : Function3 := fun x => ∑ l, ‖g l x‖
  let H : Function3 := fun x => ∑ l, ‖h l x‖
  let I : Function3 := (tsupport χ).indicator W
  let val := auxiliaryValueL4 b
  let hess := auxiliaryHessianL4 b
  let Q := (7 * (Fintype.card (AuxiliarySlot × Axis) : ℝ)) * M
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let D := A * (Q + U) + 2 * K * B₁ * ε
  let J := (2 * K * B₁) * (9 / (4 * ε)) + K * B₂
  have ha₂ (j : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot a j) := (ha j).of_le (by simp)
  have hχ₂ : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  have hv (j : AuxiliarySlot) : ContDiff ℝ 2 (v j) := by
    change ContDiff ℝ 2 (auxiliarySlot (cutAux ψ a) j)
    rw [auxiliarySlot_cutAux]
    exact hψ₂.mul (ha₂ j)
  have hvK (j : AuxiliarySlot) : HasCompactSupport (v j) := by
    change HasCompactSupport (auxiliarySlot (cutAux ψ a) j)
    rw [auxiliarySlot_cutAux]
    exact hψK.mul_right
  have hg (l : AuxiliarySlot × Axis) : ContDiff ℝ 1 (g l) :=
    partialD_smooth (m := 1) (hv l.1) l.2
  have hgK (l : AuxiliarySlot × Axis) : HasCompactSupport (g l) :=
    (hvK l.1).fderiv_apply ℝ (axis l.2)
  have hh (l : (AuxiliarySlot × Axis) × Axis) : Continuous (h l) :=
    partialD_continuous (hg l.1) l.2
  have hhK (l : (AuxiliarySlot × Axis) × Axis) : HasCompactSupport (h l) :=
    (hgK l.1).fderiv_apply ℝ (axis l.2)
  have hVm (p : ℝ≥0∞) : MemLp V p volume :=
    memLp_norm_sum _ _ (fun l => (hv l).continuous.memLp_of_hasCompactSupport (hvK l))
  have hGm (p : ℝ≥0∞) : MemLp G p volume :=
    memLp_norm_sum _ _ (fun l => (hg l).continuous.memLp_of_hasCompactSupport (hgK l))
  have hHm (p : ℝ≥0∞) : MemLp H p volume :=
    memLp_norm_sum _ _ (fun l => (hh l).memLp_of_hasCompactSupport (hhK l))
  have hSqm : MemLp (fun x => G x ^ 2) 4 volume := by
    have hHolder : Real.HolderTriple 8 8 4 := by rw [Real.holderTriple_iff]; norm_num
    have : ENNReal.HolderTriple 8 8 4 := by simpa using hHolder.ennrealOfReal
    rw [show (fun x => G x ^ 2) = G * G by funext x; simp only [pow_two, Pi.mul_apply]]
    exact (hGm 8).mul (hGm 8)
  obtain ⟨hGlp,hSqlp⟩ := cutoff_gradient_L4_and_L8 hψ₂ hψK ha₂ hM hε hSup
  have dh := auxiliaryDiagHessianL4_le b
  have hGnorm : lpNorm G 4 volume ≤ ε * hess + (9 / (4 * ε)) * val :=
    hGlp.trans (add_le_add (mul_le_mul_of_nonneg_left dh hε.le) le_rfl)
  have hSqnorm : lpNorm (fun x => G x ^ 2) 4 volume ≤ Q * hess :=
    hSqlp.trans (mul_le_mul_of_nonneg_left dh hQ)
  have hHnorm : lpNorm H 4 volume ≤ hess :=
    lpNorm_norm_sum_le h 4 (by norm_num) fun l => (hh l).memLp_of_hasCompactSupport (hhK l)
  have hVnorm : lpNorm V 4 volume ≤ val :=
    lpNorm_norm_sum_le v 4 (by norm_num) fun l => (hv l).continuous.memLp_of_hasCompactSupport (hvK l)
  let y₁ : Function3 := fun x => A * G x ^ 2
  let y₂ : Function3 := fun x => (A * U) * H x
  let y₃ : Function3 := fun x => (2 * K * B₁) * G x
  let y₄ : Function3 := fun x => (K * B₂) * V x
  let y₅ : Function3 := fun x => A * I x
  have y₁m : MemLp y₁ 4 volume := hSqm.const_smul A
  have y₂m : MemLp y₂ 4 volume := (hHm 4).const_smul (A * U)
  have y₃m : MemLp y₃ 4 volume := (hGm 4).const_smul (2 * K * B₁)
  have y₄m : MemLp y₄ 4 volume := (hVm 4).const_smul (K * B₂)
  have y₅m : MemLp y₅ 4 volume := hIm.const_smul A
  let Y : Function3 := y₁ + y₂ + y₃ + y₄ + y₅
  have hY : MemLp Y 4 volume := (((y₁m.add y₂m).add y₃m).add y₄m).add y₅m
  have hYnonneg (x : Space3) : 0 ≤ Y x := by
    have hVx : 0 ≤ V x := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hGx : 0 ≤ G x := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hHx : 0 ≤ H x := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hIx : 0 ≤ I x := by dsimp [I]; exact indicator_nonneg (fun z _ => hW z) x
    dsimp [Y, y₁, y₂, y₃, y₄, y₅]
    positivity
  have hYbound : lpNorm Y 4 volume ≤ D * hess + J * val + A * lpNorm I 4 volume := by
    calc
      _ ≤ lpNorm y₁ 4 volume + lpNorm y₂ 4 volume + lpNorm y₃ 4 volume + lpNorm y₄ 4 volume +
        lpNorm y₅ 4 volume :=
        add_le_add (add_le_add (add_le_add (lpNorm_two_add y₁m) le_rfl) le_rfl) le_rfl
          |>.trans' (add_le_add (add_le_add (lpNorm_two_add (y₁m.add y₂m)) le_rfl) le_rfl)
          |>.trans' (add_le_add (lpNorm_two_add ((y₁m.add y₂m).add y₃m)) le_rfl)
          |>.trans' (lpNorm_two_add (((y₁m.add y₂m).add y₃m).add y₄m))
      _ ≤ A * (Q * hess) + (A * U) * hess + (2 * K * B₁) * (ε * hess + (9 / (4 * ε)) * val) +
          (K * B₂) * val + A * lpNorm I 4 volume :=
        add_le_add (add_le_add (add_le_add (add_le_add (lpNorm_scale_le A hA hSqnorm)
          (lpNorm_scale_le _ (by positivity) hHnorm)) (lpNorm_scale_le _ (by positivity) hGnorm))
          (lpNorm_scale_le _ (by positivity) hVnorm)) (lpNorm_scale_le _ (by positivity) le_rfl)
      _ = _ := by dsimp [D, J]; ring
  have vacuum_bound (j : AuxiliarySlot) (x : Space3) :
      ‖divergence (fun i p => physicalVacuumFlux c (cutAux χ a) p i j) x‖ ≤ Y x := by
    by_cases hx : x ∈ tsupport χ
    · have hvEq (l) := (cutoff_eqOnJets a (hψOne x hx) l).1
      have hgEq (l) (k) := (cutoff_eqOnJets a (hψOne x hx) l).2.1 k
      have hhEq (l) (i k) := (cutoff_eqOnJets a (hψOne x hx) l).2.2 i k
      have hVx : 0 ≤ V x := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hGx : 0 ≤ G x := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hGbound (l : AuxiliarySlot) (k : Axis) : ‖partialD (auxiliarySlot a l) k x‖ ≤ G x := by
        rw [← hgEq l k]
        exact Finset.single_le_sum (f := fun l => ‖g l x‖) (fun j _ => norm_nonneg _)
          (Finset.mem_univ (l,k))
      have hVbound (l : AuxiliarySlot) : ‖auxiliarySlot a l x‖ ≤ V x := by
        rw [← hvEq l]
        exact Finset.single_le_sum (f := fun l => ‖v l x‖) (fun j _ => norm_nonneg _) (Finset.mem_univ l)
      have hcut := hComm hχ₂ ha₂ j x hB₁ hB₂ hVx hGx (fun i => hB₁' i x)
        (fun i k => hB₂' i k x) hGbound hVbound
      have hLoad : ‖divergence (fun i p => physicalVacuumFlux c a p i j) x‖ ≤
          A * (G x ^ 2 + U * H x + W x) := by
        simpa only [G, H, g, h, v, b, hgEq, hhEq] using hSource j x hx
      let P := divergence (fun i p => physicalVacuumFlux c (cutAux χ a) p i j) x
      let Z := divergence (fun i p => physicalVacuumFlux c a p i j) x
      change ‖P‖ ≤ Y x
      rw [show P = (P - χ x * Z) + χ x * Z by ring]
      have hχZ : ‖χ x * Z‖ ≤ A * (G x ^ 2 + U * H x + W x) := by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hχRange x) (norm_nonneg _)).trans
          (by rw [one_mul]; exact hLoad)
      refine (norm_add_le _ _).trans ((add_le_add hcut hχZ).trans_eq ?_)
      dsimp [Y, y₁, y₂, y₃, y₄, y₅, I]
      rw [indicator_of_mem hx]
      ring
    · rw [cutoff_vacuum_eq_zero_outside c hχ₂ ha₂ hx, norm_zero]
      exact hYnonneg x
  have e (j : AuxiliarySlot) : lpNorm (divergence (fun i p => physicalVacuumFlux c (cutAux χ a) p i j))
      4 volume ≤ D * hess + J * val + A * lpNorm I 4 volume :=
    (lpNorm_mono_real hY (vacuum_bound j)).trans hYbound
  calc
    _ ≤ C * ∑ j : AuxiliarySlot, lpNorm
          (divergence (fun i p => physicalVacuumFlux c (cutAux χ a) p i j)) 4 volume := hEll hχ hχK ha
    _ ≤ C * ∑ _ : AuxiliarySlot, (D * hess + J * val + A * lpNorm I 4 volume) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => e j) hC.le
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N, D, J, hess, Q, val, b, I, mul_assoc]

/-- One step of absorption. The outer cutoff is identically one near the
support of the inner cutoff. The only costs on its Hessian are the small
value bound, the small principal coefficient, and the tunable interpolation
parameter times the first derivative bound of the inner cutoff. -/
theorem exists_nestedCutoff_hessian_L4 (c : Constants) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 ≤ C₁ ∧
      ∀ {a : Aux} (_ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot a j))
      {χ ψ : Function3} (_hχ : ContDiff ℝ ∞ χ) (_hψ : ContDiff ℝ ∞ ψ)
      (_hχK : HasCompactSupport χ) (_hψK : HasCompactSupport ψ)
      (_hχRange : ∀ x, ‖χ x‖ ≤ 1) (_hψOne : ∀ x ∈ tsupport χ, ψ =ᶠ[𝓝 x] 1)
      {A U F M B₁ B₂ ε : ℝ},
      0 ≤ A → 0 ≤ U → 0 ≤ F → 0 ≤ M → 0 ≤ B₁ → 0 ≤ B₂ → 0 < ε →
      (∀ j x, ‖auxiliarySlot (cutAux ψ a) j x‖ ≤ M) →
      (∀ i x, ‖partialD χ i x‖ ≤ B₁) →
      (∀ i k x, ‖partialD (partialD χ k) i x‖ ≤ B₂) →
      (∀ j x, x ∈ tsupport χ →
        ‖divergence (fun i p => physicalVacuumFlux c a p i j) x‖ ≤ A *
          ((∑ l : AuxiliarySlot × Axis, ‖partialD (auxiliarySlot a l.1) l.2 x‖) ^ 2 +
            U * (∑ l : (AuxiliarySlot × Axis) × Axis,
              ‖partialD (partialD (auxiliarySlot a l.1.1) l.1.2) l.2 x‖) + F)) →
      auxiliaryHessianL4 (cutAux χ a) ≤ C₀ *
        ((A * (7 * (Fintype.card (AuxiliarySlot × Axis) : ℝ) * M + U) + 2 * C₁ * B₁ * ε) *
            auxiliaryHessianL4 (cutAux ψ a) +
         ((2 * C₁ * B₁) * (9 / (4 * ε)) + C₁ * B₂) * auxiliaryValueL4 (cutAux ψ a) +
         A * F * lpNorm ((tsupport χ).indicator (fun _ => (1 : ℝ))) 4 volume) := by
  obtain ⟨C₀,C₁,hC₀,hC₁,h⟩ := exists_nestedCutoff_hessian_L4_with_remainder c
  refine ⟨C₀,C₁,hC₀,hC₁,?_⟩
  intro a ha χ ψ hχ hψ hχK hψK hχRange hψOne A U F M B₁ B₂ ε hA hU hF hM hB₁ hB₂ hε hSup hB₁' hB₂' hSource
  let W : Function3 := fun _ => F
  have hW : MemLp ((tsupport χ).indicator W) 4 volume :=
    memLp_indicator_const 4 (isClosed_tsupport χ).measurableSet.nullMeasurableSet F
      (Or.inr hχK.measure_lt_top.ne)
  have hBound := h ha hχ hψ hχK hψK hχRange hψOne (W := W)
    hA hU (fun _ => hF) hW hM hB₁ hB₂ hε hSup hB₁' hB₂' hSource
  have hEq : (tsupport χ).indicator W = F • (tsupport χ).indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ tsupport χ
    · simp [W, hx]
    · simp [hx]
  rwa [hEq, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hF, ← mul_assoc] at hBound

end QG.Scalar.Geometry.AuxiliaryPrice
