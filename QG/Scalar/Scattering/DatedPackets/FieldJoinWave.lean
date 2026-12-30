import QG.Scalar.Scattering.Radial.Injections
import QG.Scalar.Scattering.Products.OrderedProductPair
import QG.Scalar.Scattering.Products.OrderedSplit
import QG.Scalar.Scattering.PhaseSpace.Spectator

/-! The wave of the adjoint ordered split is the binary Bose product. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

open private config_total from QG.Boson.Removal.Extension
open private orderedCount_wave_same orderedCount_wave_other
  from QG.Scalar.Scattering.Products.OrderedPower

private def fieldJoinAppend (r s : ℕ) : (Shell r × Shell s) ≃ᵐ Shell (r+s) where
  toEquiv := Fin.appendEquiv r s
  measurable_toFun := (fin_append_volume_preserving (V := Space3) r s).measurable
  measurable_invFun :=
    (Measurable.of_eval fun i => measurable_pi_apply (Fin.castAdd s i)).prodMk
      (Measurable.of_eval fun i => measurable_pi_apply (Fin.natAdd r i))

private theorem fieldJoinAppend_preserving (r s : ℕ) :
    MeasurePreserving (fieldJoinAppend r s) ((volume : Measure (Shell r)).prod volume) volume :=
  fin_append_volume_preserving r s

/-- Concatenating two ordered waves preserves component square integrability and the screens. -/
theorem ordered_addSlot {r s : ℕ} {f : Sector r} {g : Sector s}
    (hf : Ordered f) (hg : Ordered g) : Ordered (addSlot f g) := by
  let e := fieldJoinAppend r s
  have he := (fieldJoinAppend_preserving r s).symm e
  constructor
  · intro a
    let F (k : Shell r) := f k (a ∘ Fin.castAdd s)
    let G (k : Shell s) := g k (a ∘ Fin.natAdd r)
    have hF : MemLp F 2 volume := hf.1 _
    have hG : MemLp G 2 volume := hg.1 _
    have hFG : MemLp (fun z : Shell r × Shell s => F z.1 * G z.2) 2
        ((volume : Measure (Shell r)).prod volume) := by
      apply (memLp_two_iff_integrable_sq_norm
        (hF.aestronglyMeasurable.comp_fst.mul hG.aestronglyMeasurable.comp_snd)).2
      change Integrable (fun z : Shell r × Shell s => ‖F z.1 * G z.2‖ ^ 2)
        ((volume : Measure (Shell r)).prod volume)
      simp only [norm_mul, mul_pow]
      exact (hF.integrable_norm_pow (by decide : 2 ≠ 0)).mul_prod
        (hG.integrable_norm_pow (by decide : 2 ≠ 0))
    exact hFG.comp_measurePreserving he
  · have hl := (Measure.quasiMeasurePreserving_fst.comp he.quasiMeasurePreserving).ae hf.2
    have hr := (Measure.quasiMeasurePreserving_snd.comp he.quasiMeasurePreserving).ae hg.2
    filter_upwards [hl, hr] with k hk hl a i
    cases i using Fin.addCases with
    | left i =>
      have hNo : Fin.castAdd s i ∉ Set.range (Fin.natAdd r : Fin s → Fin (r+s)) := by
        rintro ⟨j, hj⟩
        have hVal : r + j.val = i.val := congrArg Fin.val hj
        omega
      have h := Boson.screen_smul (g (k ∘ Fin.natAdd r) (a ∘ Fin.natAdd r))
        (hk (a ∘ Fin.castAdd s) i)
      convert h using 1 <;> try rfl
      funext b
      change f (k ∘ Fin.castAdd s) (Function.update a (Fin.castAdd s i) b ∘ Fin.castAdd s) *
        g (k ∘ Fin.natAdd r) (Function.update a (Fin.castAdd s i) b ∘ Fin.natAdd r) = _
      rw [Function.update_comp_eq_of_injective _ (Fin.castAdd_injective r s),
        Function.update_comp_eq_of_notMem_range _ _ hNo]
      exact mul_comm _ _
    | right i =>
      have hNo : Fin.natAdd r i ∉ Set.range (Fin.castAdd s : Fin r → Fin (r+s)) := by
        rintro ⟨j, hj⟩
        have hVal : j.val = r + i.val := congrArg Fin.val hj
        omega
      have h := Boson.screen_smul (f (k ∘ Fin.castAdd s) (a ∘ Fin.castAdd s))
        (hl (a ∘ Fin.natAdd r) i)
      convert h using 1 <;> try rfl
      funext b
      change f (k ∘ Fin.castAdd s) (Function.update a (Fin.natAdd r i) b ∘ Fin.castAdd s) *
        g (k ∘ Fin.natAdd r) (Function.update a (Fin.natAdd r i) b ∘ Fin.natAdd r) = _
      rw [Function.update_comp_eq_of_injective _ (Fin.natAdd_injective s r),
        Function.update_comp_eq_of_notMem_range _ _ hNo]
      rfl

private theorem fieldJoin_sectorInner_addSlot {r s : ℕ} (f u : Sector r) (g v : Sector s) :
    sectorInner (addSlot f g) (addSlot u v) = sectorInner f u * sectorInner g v := by
  classical
  let F (k : Shell r) := ∑ i, conj (f k i) * u k i
  let G (k : Shell s) := ∑ i, conj (g k i) * v k i
  unfold sectorInner
  rw [← (fieldJoinAppend_preserving r s).integral_comp'
    (fun k => ∑ i, conj (addSlot f g k i) * addSlot u v k i)]
  rw [← integral_prod_mul F G]
  apply integral_congr_ae
  refine .of_forall fun k => ?_
  change (∑ i, conj (addSlot f g (Fin.append k.1 k.2) i) *
    addSlot u v (Fin.append k.1 k.2) i) = F k.1 * G k.2
  rw [← Equiv.sum_comp (Fin.appendEquiv r s)
    (fun i => conj (addSlot f g (Fin.append k.1 k.2) i) * addSlot u v (Fin.append k.1 k.2) i)]
  simp only [Fin.appendEquiv_apply, Fintype.sum_prod_type, addSlot, Fin.append_left,
    Fin.append_right, map_mul, F, G, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem fieldJoin_productSector (r s : ℕ) (h : Amp) :
    productSector (fun _ : Fin (r+s) => h) =
      addSlot (productSector (fun _ : Fin r => h)) (productSector (fun _ : Fin s => h)) := by
  funext k i
  simp only [productSector, addSlot, Fin.prod_univ_add]

private theorem fieldJoin_normalization (r s : ℕ) :
    (Real.sqrt ((r+s).choose r) : ℂ) * (Real.sqrt (r+s).factorial : ℂ)⁻¹ =
      (Real.sqrt r.factorial : ℂ)⁻¹ * (Real.sqrt s.factorial : ℂ)⁻¹ := by
  have hNat := Nat.add_choose_mul_factorial_mul_factorial s r
  rw [Nat.add_comm s r, mul_right_comm _ s.factorial r.factorial] at hNat
  have hReal : ((r+s).choose r : ℝ) * ((r.factorial : ℝ) * (s.factorial : ℝ)) =
      ((r+s).factorial : ℝ) := by
    rw [← mul_assoc]
    exact_mod_cast hNat
  have hRoot : Real.sqrt ((r+s).choose r) * (Real.sqrt r.factorial * Real.sqrt s.factorial) =
      Real.sqrt (r+s).factorial := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg r.factorial),
      ← Real.sqrt_mul (Nat.cast_nonneg ((r+s).choose r)), hReal]
  have hne (n : ℕ) : (Real.sqrt n.factorial : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n)))
  have hr := hne r
  have hs := hne s
  have ht := hne (r+s)
  field_simp
  have hCast : (Real.sqrt ((r+s).choose r) : ℂ) *
      ((Real.sqrt r.factorial : ℂ) * (Real.sqrt s.factorial : ℂ)) =
      (Real.sqrt (r+s).factorial : ℂ) := by exact_mod_cast hRoot
  simpa only [mul_assoc] using hCast

private theorem fieldJoin_power_pair {H : Hilbert} (S : Sectors H) (n : ℕ)
    (h : realFrameSpace) (a : H.E) :
    ⟪orderedPower S n h, a⟫_ℂ =
      sectorInner (exponentialSector (configuration h) n) (S.wave n a) := by
  rw [orderedPower, ← ContinuousLinearMap.adjoint_inner_right, orderedCount_adjoint]
  change ⟪S.expVec (configuration h), orderedCount S n a⟫_ℂ = _
  rw [Fields.sector_only_pairing S (fun _ hm => orderedCount_wave_other S hm _)]
  exact sectorInner_congr (S.exponential (config_valid h) n) (orderedCount_wave_same S n a)

/-- The adjoint of the ordered split joins the two selected occupations by
Bose symmetrization with the square root of the binomial coefficient. -/
theorem orderedSplit_adjoint_wave {H : Hilbert} (S : Sectors H) (r s : ℕ) (a b : H.E) :
    S.wave (r+s) ((orderedSplit S r s).adjoint (orderedPure a b)) =ᵐ[volume]
      Real.sqrt (((r+s).choose r : ℕ) : ℝ) • symmetrize (addSlot (S.wave r a) (S.wave s b)) := by
  let F := addSlot (S.wave r a) (S.wave s b)
  have hF : Ordered F := ordered_addSlot ⟨(S.valid r a).1, (S.valid r a).2.2⟩
    ⟨(S.valid s b).1, (S.valid s b).2.2⟩
  obtain ⟨v, hv, hOther⟩ := Fields.single_sector S (ordered_symmetrize hF)
  let d : ℂ := (Real.sqrt ((r+s).choose r) : ℝ)
  have hEq : (orderedSplit S r s).adjoint (orderedPure a b) = d • v := by
    apply eqByTotal (config_total S)
    intro h
    rw [ContinuousLinearMap.adjoint_inner_right, orderedSplit_exp, orderedPure_inner,
      inner_smul_right, Fields.sector_only_pairing S hOther,
      sectorInner_congr (S.exponential (config_valid h) (r+s)) hv,
      sectorInner_symmetrize_right (exponential_valid (config_valid h) (r+s)) hF.1,
      fieldJoin_power_pair S r h a, fieldJoin_power_pair S s h b]
    simp only [exponential_factor, sector_smul_left, map_inv₀, Complex.conj_ofReal]
    rw [fieldJoin_productSector r s, fieldJoin_sectorInner_addSlot]
    dsimp only [d, F]
    rw [← mul_assoc (Real.sqrt ((r+s).choose r) : ℂ), fieldJoin_normalization r s]
    ring
  rw [hEq, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact (S.wave_smul (r+s) d v).trans (hv.const_smul d)

end QG.Scalar.Scattering
