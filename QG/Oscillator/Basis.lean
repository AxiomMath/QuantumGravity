import QG.Oscillator.Density
import QG.Oscillator.Ladders
import QG.Oscillator.SchwartzClosure

/-! The normalized occupation basis in the chosen coordinates, with the exact
algebraic Hermite core and both ladder factors. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace QG.Oscillator
open ScalarModel

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}

def schwartzEmbedding (hh : 0 < hbar) : CorePoly n →ₗ[ℂ] SchwartzMap (Coord n) ℂ where
  toFun := schwartzRealize hh
  map_add' p q := by ext x : 1; simp [schwartzRealize_apply]
  map_smul' z p := by ext x : 1; simp [schwartzRealize_apply]

def hermiteLp (hh : 0 < hbar) : CorePoly n →ₗ[ℂ] Osc n :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).toLinearMap.comp (schwartzEmbedding hh)

theorem hermiteLp_ae (hh : 0 < hbar) (p : CorePoly n) :
    ∀ᵐ x ∂volume, hermiteLp hh p x = realize hbar p x :=
  (schwartzRealize hh p).coeFn_toLp 2 volume

variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

/-- A polynomial state in the actual carrier. -/
def core : CorePoly n →ₗ[ℂ] H.E :=
  U.symm.toLinearEquiv.toLinearMap.comp (hermiteLp hh)

theorem core_coord (p : CorePoly n) : U (core hh U p) = hermiteLp hh p :=
  U.apply_symm_apply _

theorem core_rep (p : CorePoly n) : Represents U (core hh U p) (realize hbar p) := by
  unfold Represents
  rw [core_coord]
  exact hermiteLp_ae hh p

theorem represents_iff (v : H.E) (p : CorePoly n) :
    Represents U v (realize hbar p) ↔ v = core hh U p := by
  constructor
  · intro h
    apply U.injective
    exact Lp.ext (Filter.EventuallyEq.trans h (Filter.EventuallyEq.symm (core_rep hh U p)))
  rintro rfl
  exact core_rep hh U p

theorem dense_core : DenseRange (core hh U) :=
  U.symm.surjective.denseRange.comp (dense_realization hh _ (hermiteLp_ae hh)) U.symm.continuous

theorem core_one_ne : core hh U 1 ≠ 0 := by
  intro h
  have he := core_rep hh U 1
  unfold Represents at he
  rw [h, map_zero, realize_one] at he
  obtain ⟨x, hx⟩ := (Filter.EventuallyEq.trans (Filter.EventuallyEq.symm
    (Lp.eq_zero_iff_ae_eq_zero.mp (rfl : (0 : Osc n) = 0))) he).exists
  exact (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) hx.symm

theorem schwartz_polyOp (v : Variable n) (p : CorePoly n) :
    schwartzRealize hh (polyOp hbar v p) = schwartzCanonical hbar v (schwartzRealize hh p) := by
  ext x : 1
  rw [schwartzCanonical_apply, schwartzRealize_apply, ← canonical_realize hh]
  rfl

theorem core_symmetric (v : Variable n) (p q : CorePoly n) :
    ⟪core hh U (polyOp hbar v p), core hh U q⟫_ℂ =
      ⟪core hh U p, core hh U (polyOp hbar v q)⟫_ℂ := by
  rw [← U.inner_map_map, ← U.inner_map_map (core hh U p)]
  simp only [core_coord]
  change ⟪(schwartzRealize hh _).toLp 2 volume, (schwartzRealize hh q).toLp 2 volume⟫_ℂ =
    ⟪(schwartzRealize hh p).toLp 2 volume, (schwartzRealize hh _).toLp 2 volume⟫_ℂ
  rw [schwartz_polyOp, schwartz_polyOp, schwartzCanonical_symmetric]

theorem core_quant_symmetric (q : SymbolPoly n) (p r : CorePoly n) :
    ⟪core hh U (polyQuant hbar q p), core hh U r⟫_ℂ =
      ⟪core hh U p, core hh U (polyQuant hbar q r)⟫_ℂ := by
  rw [← U.inner_map_map, ← U.inner_map_map (core hh U p)]
  simp only [core_coord]
  exact polyQuant_symmetric hh q p r

theorem onCore_iff (A : PartialOp H) (q : SymbolPoly n) :
    OnCore A U hbar (fun f w => Represents U w (quantize hbar q f)) ↔
      ∀ v w, Graph A v w ↔ (v, w) ∈ closure (Set.range fun p =>
        (core hh U p, core hh U (polyQuant hbar q p))) := by
  have hs : {a : H.E × H.E | ∃ f, Hermite hbar f ∧ Represents U a.1 f ∧
      Represents U a.2 (quantize hbar q f)} =
      Set.range (fun p => (core hh U p, core hh U (polyQuant hbar q p))) := by
    ext ⟨v, w⟩
    constructor
    · rintro ⟨f, hf, hv, hw⟩
      obtain ⟨p, rfl⟩ := hermite_iff.mp hf
      rw [quantize_realize hh] at hw
      exact ⟨p, Prod.ext ((represents_iff hh U _ _).mp hv).symm
        ((represents_iff hh U _ _).mp hw).symm⟩
    rintro ⟨p, he⟩
    rw [← he]
    exact ⟨_, hermite_iff.mpr ⟨p, rfl⟩, core_rep hh U p,
      by rw [quantize_realize hh]; exact core_rep hh U _⟩
  unfold OnCore
  rw [hs]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  intro f hf
  obtain ⟨p, rfl⟩ := hermite_iff.mp hf
  exact ⟨_, _, core_rep hh U p, by dsimp only; rw [quantize_realize hh]; exact core_rep hh U _,
    (h _ _).mpr (subset_closure ⟨p, rfl⟩)⟩

theorem core_create_inner (i : Fin n) (p q : CorePoly n) :
    ⟪core hh U (create hbar i p), core hh U q⟫_ℂ =
      ⟪core hh U p, core hh U (annihilate hbar i q)⟫_ℂ := by
  have hq := core_symmetric hh U (.inl i) p q
  have hp := core_symmetric hh U (.inr i) p q
  simp only [q_ladders hh, p_ladders hh, map_smul, map_add, map_sub, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.conj_I, neg_mul] at hq hp
  replace hq := mul_left_cancel₀ (scale_ne hh) hq
  rw [← mul_neg] at hp
  replace hp := mul_left_cancel₀ Complex.I_ne_zero hp
  rw [← mul_neg] at hp
  replace hp := mul_left_cancel₀ (scale_ne hh) hp
  linear_combination hq / 2 - hp / 2

theorem core_annihilate_inner (i : Fin n) (p q : CorePoly n) :
    ⟪core hh U (annihilate hbar i p), core hh U q⟫_ℂ =
      ⟪core hh U p, core hh U (create hbar i q)⟫_ℂ := by
  rw [← inner_conj_symm, ← core_create_inner, inner_conj_symm]

theorem packet_orthogonal {m k : Occupation n} (hne : m ≠ k) :
    ⟪core hh U (packet hbar m), core hh U (packet hbar k)⟫_ℂ = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have e := core_create_inner hh U i (annihilate hbar i (packet hbar m)) (packet hbar k)
  rw [core_annihilate_inner, create_annihilate_packet hh, create_annihilate_packet hh,
    map_smul, map_smul, inner_smul_left, inner_smul_right, map_natCast] at e
  exact (mul_eq_mul_right_iff.mp e).resolve_left (by exact_mod_cast hi)

theorem packet_norm_step (m : Occupation n) (i : Fin n) :
    ‖core hh U (packet hbar (m + step i))‖ =
      Real.sqrt (m i + 1) * ‖core hh U (packet hbar m)‖ := by
  have e := core_create_inner hh U i (packet hbar m) (packet hbar (m + step i))
  rw [create_packet, annihilate_packet_succ hh, map_smul, inner_smul_right,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  apply Complex.ofReal_injective
  push_cast
  exact e

theorem packet_norm_pos (m : Occupation n) : 0 < ‖core hh U (packet hbar m)‖ := by
  induction m using occupation_induction with
  | zero => rw [packet_zero]; exact norm_pos_iff.mpr (core_one_ne hh U)
  | succ m i ih => rw [packet_norm_step]; positivity

/-- Normalization takes place in the prescribed Lebesgue norm. -/
def unitPoly (m : Occupation n) : CorePoly n :=
  (‖core hh U (packet hbar m)‖ : ℂ)⁻¹ • packet hbar m

theorem unitPoly_norm (m : Occupation n) : ‖core hh U (unitPoly hh U m)‖ = 1 := by
  rw [unitPoly, map_smul, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (packet_norm_pos hh U m).ne']

theorem unitPoly_orthonormal : Orthonormal ℂ (fun m => core hh U (unitPoly hh U m)) := by
  refine ⟨unitPoly_norm hh U, fun m k hmk => ?_⟩
  simp only [unitPoly, map_smul, inner_smul_left, inner_smul_right,
    packet_orthogonal hh U hmk, mul_zero]

theorem span_unitPoly : Submodule.span ℂ (Set.range (unitPoly hh U)) = ⊤ := by
  apply top_unique
  rw [← span_packet hh]
  apply Submodule.span_le.mpr
  rintro _ ⟨m, rfl⟩
  have hm : unitPoly hh U m ∈ Submodule.span ℂ (Set.range (unitPoly hh U)) :=
    Submodule.subset_span (Set.mem_range_self m)
  have hp := (Submodule.span ℂ _).smul_mem (‖core hh U (packet hbar m)‖ : ℂ) hm
  rwa [unitPoly, smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (packet_norm_pos hh U m).ne')] at hp

theorem core_range :
    Submodule.span ℂ (Set.range fun m => core hh U (unitPoly hh U m)) = (core hh U).range := by
  change Submodule.span ℂ (Set.range (core hh U ∘ unitPoly hh U)) = _
  rw [Set.range_comp, Submodule.span_image, span_unitPoly, Submodule.map_top]

/-- A complete basis, including arbitrarily high occupations on each retained axis. -/
def occupationBasis : HilbertBasis (Occupation n) ℂ H.E :=
  HilbertBasis.mk (unitPoly_orthonormal hh U) (by
    rw [core_range]
    intro x _
    exact dense_core hh U x)

theorem occupationBasis_apply (m : Occupation n) :
    occupationBasis hh U m = core hh U (unitPoly hh U m) := by
  simp [occupationBasis]

theorem span_occupationBasis :
    Submodule.span ℂ (Set.range (occupationBasis hh U)) = (core hh U).range := by
  simp only [occupationBasis, HilbertBasis.coe_mk]
  exact core_range hh U

theorem unitPoly_create (m : Occupation n) (i : Fin n) :
    create hbar i (unitPoly hh U m) =
      (Real.sqrt (m i + 1) : ℂ) • unitPoly hh U (m + step i) := by
  rw [unitPoly, map_smul, create_packet, unitPoly, packet_norm_step, Complex.ofReal_mul,
    smul_smul]
  congr 1
  have hs : (Real.sqrt (m i + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

theorem unitPoly_annihilate (m : Occupation n) (i : Fin n) :
    annihilate hbar i (unitPoly hh U m) =
      (Real.sqrt (m i) : ℂ) • unitPoly hh U (m - step i) := by
  by_cases hi : m i = 0
  · simp [unitPoly, annihilate_packet_zero hh hi, hi]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + step i :=
    ⟨_, (tsub_add_cancel_of_le (step_le (Nat.pos_of_ne_zero hi))).symm⟩
  rw [add_tsub_cancel_right, unitPoly, map_smul, annihilate_packet_succ hh, packet_norm_step,
    Pi.add_apply, step_self, Nat.cast_add, Nat.cast_one, unitPoly, smul_smul, smul_smul,
    Complex.ofReal_mul]
  congr 1
  have hs : (Real.sqrt (k i + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hx : (Real.sqrt (k i + 1) : ℂ) ^ 2 = (k i : ℂ) + 1 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  rw [← hx, mul_inv]
  field_simp

end QG.Oscillator
