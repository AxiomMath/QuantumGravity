import QG.Scalar.Scattering.Transport.FieldCutExhaust
import QG.Scalar.Scattering.Transport.FieldMarkerFactor
import QG.Scalar.Fields.Occupation.TripleForm

/-! On each retained rounded cell, a guard average depends only on the spectators
and the total momentum of the three selected legs. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering

open ScalarModel BH Fields Canonical.BH

set_option autoImplicit false

private abbrev GuardCellIndex := ℕ × (Axis → ℤ)

private def guardCellValue (d : GuardCellIndex) : ℝ × (Axis → ℤ) :=
  ((64 / (1 + (d.1 : ℝ))) ^ 16, d.2)

private theorem guardCell_has_index (c : Constants) (j : ℕ) (Q : Mat3)
    (k : Space3) (hk : Guard.band c j k) :
    ∃ d : GuardCellIndex, Guard.cell c j Q k = guardCellValue d := by
  have hr : 0 < r j := by unfold r; positivity
  have hr₁ : 1 ≤ r j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hlog : 0 ≤ Real.log (r j) := Real.log_nonneg hr₁
  have hlog' : Real.log (r j) < r j := by
    by_cases he : r j = 1
    · simp [he]
    · linarith [Real.log_lt_sub_one_of_pos hr he]
  have hleg : 0 < Guard.leg c k :=
    (mul_pos_iff_of_pos_left hr).mp ((inv_nonneg.mpr hlog).trans_lt hk.1)
  have hfreq₀ : 0 ≤ frequency c k := by unfold frequency Constants.length; positivity
  have hfreq : 0 < frequency c k :=
    hleg.trans_le (rounded_bounds hfreq₀).2.1
  have hsmall : frequency c k < 1 := by
    by_contra! h
    have he : Guard.leg c k = frequency c k := by
      simp [Guard.leg, rounded, h.not_gt]
    have hup : r j * frequency c k < Real.log (r j) := he ▸ hk.2
    exact ((le_mul_of_one_le_right hr.le h).trans_lt (hup.trans hlog')).false
  refine ⟨(⌊64 * (frequency c k) ^ (-1 / 16 : ℝ)⌋₊, (Guard.cell c j Q k).2), ?_⟩
  exact Prod.ext (by simp [Guard.cell, Guard.leg, rounded, hfreq, hsmall, guardCellValue]) rfl

private theorem guardCell_patch_measurable (c : Constants) (j : ℕ) (Q : Mat3)
    (d : Fin 3 → GuardCellIndex) :
    MeasurableSet {q : Shell 3 | Guard.retained c j q ∧
      ∀ r, Guard.cell c j Q (q r) = guardCellValue (d r)} := by
  let C (r : Fin 3) := {q : Shell 3 | Guard.cell c j Q (q r) = guardCellValue (d r)}
  have hC (r : Fin 3) : MeasurableSet (C r) := by
    have hMap : Measurable (fun q : Shell 3 => (Q, q r)) :=
      measurable_const.prodMk (measurable_pi_apply r)
    have hLeft := (measurable_guardCell c j).comp hMap
    have hRight : Measurable (fun _ : Shell 3 => guardCellValue (d r)) := measurable_const
    exact measurableSet_eq_fun hLeft hRight
  have hSet : {q : Shell 3 | Guard.retained c j q ∧
      ∀ r, Guard.cell c j Q (q r) = guardCellValue (d r)} =
      {q | Guard.retained c j q} ∩ ⋂ r, C r := by
    ext q
    simp [C]
  rw [hSet]
  exact (measurable_guardRetained c j).inter (MeasurableSet.iInter hC)

private theorem guardAverage_relabel_insert {m : ℕ} (a : Fin 3 ↪ Fin (m + 3))
    (σ : Equiv.Perm (Fin (m + 3))) (hσ : ∀ i, σ (Fin.natAdd m i) = a i)
    (q : Shell (m + 3)) (u : Shell 3) :
    Guard.insertThree (q ∘ σ.symm) a u = Fin.append (q ∘ Fin.castAdd 3) u ∘ σ.symm := by
  let k := Guard.insertThree (q ∘ σ.symm) a u
  have hLeft (i : Fin m) : k (σ (Fin.castAdd 3 i)) = q (Fin.castAdd 3 i) := by
    have hi : σ (Fin.castAdd 3 i) ∉ Set.range a := by
      rintro ⟨l, hl⟩
      have he := congrArg Fin.val (σ.injective ((hσ l).trans hl))
      simp only [Fin.val_natAdd, Fin.val_castAdd] at he
      omega
    rw [show k (σ (Fin.castAdd 3 i)) = (q ∘ σ.symm) (σ (Fin.castAdd 3 i)) from
      guardInsertThree_spectator _ _ _ hi]
    simp
  have hRight (i : Fin 3) : k (σ (Fin.natAdd m i)) = u i := by
    rw [hσ i]
    exact guardInsertThree_apply _ _ _ i
  have hk : k ∘ σ = Fin.append (q ∘ Fin.castAdd 3) u := by
    calc
      _ = Fin.append ((k ∘ σ) ∘ Fin.castAdd 3) ((k ∘ σ) ∘ Fin.natAdd m) :=
        Fin.append_castAdd_natAdd.symm
      _ = _ := congrArg₂ Fin.append (funext hLeft) (funext hRight)
  funext i
  simpa only [k, Function.comp_apply, Equiv.apply_symm_apply] using
    congrFun hk (σ.symm i)

/-- Every fixed-frame guard average sends a bounded shell family to a cut test. -/
theorem FieldCutTest.guardAverage {c : Constants} {g n : ℕ} (j : ℕ) (Q : Mat3)
    (a : Fin 3 ↪ Fin n) (l : Spins n) (v : ℕ → Fields.GuardShellL2 n)
    (hv : ∃ C : ℝ, ∀ i, ‖v i‖ ≤ C) :
    FieldCutTest c g (fun i => ⇑(Fields.guardAverageOp c j Q a l (v i))) := by
  classical
  have hn : 3 ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.natAdd m) a
    (fun i k h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))) a.injective
  let L (i : ℕ) := guardAverageOp c j Q a l (v i)
  let u (i : ℕ) (q : Shell (m + 3)) := L i (q ∘ σ.symm)
  let k (q : Shell (m + 3)) : Shell 3 := q ∘ Fin.natAdd m
  let w (q : Shell (m + 3)) : Shell m := q ∘ Fin.castAdd 3
  let t (q : Shell (m + 3)) : Space3 := ∑ r, k q r
  have hActive (q : Shell (m + 3)) : (q ∘ σ.symm) ∘ a = k q := by
    funext r
    change q (σ.symm (a r)) = q (Fin.natAdd m r)
    rw [← hσ r, Equiv.symm_apply_apply]
  have hPerm := Boson.shell_perm_preserving σ.symm
  have hMem (i : ℕ) : MemLp (u i) 2 volume := (Lp.memLp (L i)).comp_measurePreserving hPerm
  have hBound : ∃ C : ℝ, ∀ i, (∫ q, ‖u i q‖ ^ 2) ≤ C := by
    obtain ⟨C, hC⟩ := hv
    refine ⟨C ^ 2, fun i => ?_⟩
    have hm : AEStronglyMeasurable (fun q => ‖L i q‖ ^ 2)
        ((volume : Measure (Shell (m + 3))).map (fun q => q ∘ σ.symm)) :=
      hPerm.map_eq.symm ▸ ((Lp.memLp (L i)).integrable_norm_pow (by decide)).aestronglyMeasurable
    have hLp := Lp.memLp (L i)
    change (∫ q, ‖L i (q ∘ σ.symm)‖ ^ 2) ≤ C ^ 2
    rw [← integral_map hPerm.measurable.aemeasurable hm, hPerm.map_eq,
      ← Recognition.sqNorm hLp, Recognition.sqRepEq hLp, Lp.toLp_coeFn (L i) hLp]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (guardAverageOp_norm_le_one c j Q a l))).trans (hC i)
  have hFormula (i : ℕ) : ∀ᵐ q ∂volume, u i q =
      Guard.average c j Q (fun q' _ => v i q') a (q ∘ σ.symm) l :=
    hPerm.quasiMeasurePreserving.ae (guardAverageOp_apply_ae c j Q a l (v i))
  let D (d : Fin 3 → GuardCellIndex) : Set (Shell (m + 3)) :=
    {q | Guard.retained c j (k q) ∧ ∀ r, Guard.cell c j Q (k q r) = guardCellValue (d r)}
  have hk : Measurable k := Measurable.of_eval fun r => measurable_pi_apply (Fin.natAdd m r)
  have hD (d : Fin 3 → GuardCellIndex) : MeasurableSet (D d) :=
    (guardCell_patch_measurable c j Q d).preimage hk
  have hTest : FieldCutTest c g u := by
    refine FieldCutTest.of_cover D hD hMem hBound ?_ ?_
    · intro i
      filter_upwards [hFormula i] with q hq hu
      have hr : Guard.retained c j (k q) := by
        by_contra h
        apply hu
        simpa [Guard.average, hActive q, h] using hq
      choose d hd using fun r => guardCell_has_index c j Q (k q r) (hr.1 r)
      exact ⟨d, hr, hd⟩
    · intro d
      let W := (D d).indicator (fun _ => (1 : ℂ))
      let F (T : Space3) : Set TripleFree :=
        {p | Guard.retained c j (tripleAt T p) ∧
          ∀ r, Guard.cell c j Q (tripleAt T p r) = guardCellValue (d r)}
      refine FieldCutTest.of_marker_factor c g m _ (fun i => (hMem i).indicator (hD d).nullMeasurableSet)
        ?_ W ?_
      · obtain ⟨C, hC⟩ := hBound
        refine ⟨C, fun i => (integral_mono
          (((hMem i).indicator (hD d).nullMeasurableSet).integrable_norm_pow (by decide))
          ((hMem i).integrable_norm_pow (by decide)) ?_).trans (hC i)⟩
        intro q
        by_cases hq : q ∈ D d <;> simp [hq]
      · intro i
        let coefficient (s : Shell m) (T : Space3) : ℂ :=
          let T' := c.length⁻¹ • T
          if ∀ r, l (a r) = sc then
            (∫ p in F T', v i (Fin.append s (tripleAt T' p) ∘ σ.symm)) / volume.real (F T')
          else 0
        refine ⟨coefficient, ?_⟩
        filter_upwards [hFormula i] with q hq
        by_cases hd : q ∈ D d
        · have hthird (p : TripleFree) : Guard.third ((q ∘ σ.symm) ∘ a) p = tripleAt (t q) p := by
            rw [hActive, guardThird_eq_tripleAt]
          have hF : Guard.fibre c j Q (k q) = F (t q) := by
            ext p
            simp only [Guard.fibre, F, Set.mem_ofPred_eq, guardThird_eq_tripleAt, t, hd.2]
          have hscale : c.length⁻¹ • (c.length • t q) = t q :=
            inv_smul_smul₀ (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)).ne' _
          rw [indicator_of_mem hd, show W q = 1 from indicator_of_mem hd _, one_mul, hq]
          change Guard.average c j Q (fun q' _ => v i q') a (q ∘ σ.symm) l =
            coefficient (w q) (c.length • t q)
          simp only [Guard.average, hActive q, hd.1, and_true, coefficient, hscale, hF,
            guardThird_eq_tripleAt, guardAverage_relabel_insert a σ hσ q, w, t]
        · simp [W, hd]
  have hUndo (q : Shell (m + 3)) : (q ∘ σ) ∘ σ.symm = q :=
    funext fun i => congrArg q (σ.apply_symm_apply i)
  simpa only [u, L, hUndo] using hTest.relabel σ

end QG.Scalar.Scattering
