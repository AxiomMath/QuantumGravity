import QG.Scalar.Scattering.DatedPackets.FieldJoin
import QG.Scalar.Scattering.DatedPackets.FieldJoinWave
import QG.Scalar.Scattering.Products.FieldPhaseAppend
import QG.Scalar.Scattering.Products.FieldPhaseSum
import QG.Scalar.Scattering.Products.FieldPhaseSymmetry
import QG.Scalar.Scattering.Products.PoleSingleTest

/-! A finite join with a spatially dated non-vacuum vector adds one field block. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

open private orderedSplit_adjoint_count from QG.Scalar.Scattering.DatedPackets.FieldJoin
open private fieldJoinAppend fieldJoinAppend_preserving from QG.Scalar.Scattering.DatedPackets.FieldJoinWave
open private orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower
open private fock_charge_bounded_wave from QG.Scalar.Scattering.Products.PoleSingleTest

private theorem fieldJoin_symmetrize_addSlot_congr_right {i j : ℕ}
    (a : Sector i) {b d : Sector j} (h : b =ᵐ[volume] d) :
    symmetrize (addSlot a b) =ᵐ[volume] symmetrize (addSlot a d) := by
  let e := fieldJoinAppend i j
  have he := (fieldJoinAppend_preserving i j).symm e
  have hAdd : addSlot a b =ᵐ[volume] addSlot a d := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd.comp he.quasiMeasurePreserving).ae h]
      with k hk
    have hk' : b (k ∘ Fin.natAdd i) = d (k ∘ Fin.natAdd i) := hk
    funext spin
    simp only [addSlot, ← Function.comp_def, hk']
  have hPerm (σ : Equiv.Perm (Fin (i+j))) : ∀ᵐ k ∂volume,
      addSlot a b (k ∘ σ) = addSlot a d (k ∘ σ) :=
    (Boson.shell_perm_preserving σ).quasiMeasurePreserving.ae hAdd
  filter_upwards [ae_all_iff.mpr hPerm] with k hk
  funext spin
  simp only [symmetrize, hk]

/-- A finite join with a dated vector of zero vacuum wave preserves the
support obtained by appending its admitted positive occupations. -/
theorem fieldJoin_phaseOn {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (r s : ℕ) {u : ℝ → x.H.E} {v : x.H.E}
    {P Q : (n : ℕ) → SignedPhasePartition n → Prop}
    (hu : ∀ n, FieldPhaseOn c (P n) (fun t => x.F.wave n (u t)))
    (hv : x.F.wave 0 v =ᵐ[volume] 0)
    (hAttach : ∀ i j, 0 < j → j ≤ s → ∀ p, P i p → Q (i+j) (signedPhaseAttachChanged p ∅ false j))
    (hRelabel : ∀ n p σ, Q n p → Q n (signedPhaseRelabel σ p)) (n : ℕ) :
    FieldPhaseOn c (Q n) (fun t => x.F.wave n
      (fieldJoin S r s (orderedPure (u t)
        (x.F.charge.bounded (fun P : Four => forward c.hbar t ‖P.2‖) v)))) := by
  classical
  let A (t : ℝ) (P : Four) := forward c.hbar t ‖P.2‖
  let B (t : ℝ) := x.F.charge.bounded (A t) v
  have hW : x.F.wave = S.wave := by rw [hF]; rfl
  rw [hW] at hu hv ⊢
  have hCharge (j : ℕ) (t : ℝ) :
      S.wave j (B t) =ᵐ[volume] fun k => A t (freeTotal c.hbar k) • S.wave j v k := by
    rw [← hW]
    have hA : IsBoundedBorel (A t) :=
      Boson.bb_comp (f := forward c.hbar t) (g := fun P : Four => ‖P.2‖)
        (forwardBB c.hbar t) measurable_snd.norm
    exact fock_charge_bounded_wave x.F hA v j
  let W (i j : ℕ) (t : ℝ) := (orderedSplit S i j).adjoint (orderedPure (u t) (B t))
  have hPhase (i j : ℕ) (hjs : j ≤ s) :
      FieldPhaseOn c (Q n) (fun t => S.wave n (W i j t)) := by
    by_cases hCount : n = i+j
    · subst n
      by_cases hj : j = 0
      · subst j
        refine (FieldPhaseOn.zero c (Q (i+0))).congr fun t => ?_
        have hB : S.wave 0 (B t) =ᵐ[volume] 0 := by
          filter_upwards [hCharge 0 t, hv] with k hk hvk
          change S.wave 0 (B t) k = 0
          rw [show S.wave 0 (B t) k = A t (freeTotal c.hbar k) • S.wave 0 v k from hk,
            show S.wave 0 v k = 0 from hvk, smul_zero]
        have hZero : ScalarModel.symmetrize (addSlot (S.wave i (u t)) (0 : Sector 0)) = 0 := by
          funext k a
          simp [ScalarModel.symmetrize, addSlot]
        have hSymm := fieldJoin_symmetrize_addSlot_congr_right (S.wave i (u t)) hB
        rw [hZero] at hSymm
        have hWave := orderedSplit_adjoint_wave S i 0 (u t) (B t)
        have hScaled := hSymm.const_smul (Real.sqrt ((i+0).choose i))
        rw [smul_zero] at hScaled
        exact (hWave.trans hScaled).symm
      · let d : ℝ := Real.sqrt ((i+j).choose i)
        have hjpos := Nat.pos_of_ne_zero hj
        have hAppend := (hu i).append hjpos (S.valid j v).1 (hAttach i j hjpos hjs)
        refine ((hAppend.symmetrize (hRelabel (i+j))).smul (d : ℂ)).congr fun t => ?_
        have hSymm :=
          (fieldJoin_symmetrize_addSlot_congr_right (S.wave i (u t)) (hCharge j t)).const_smul d
        have hWave := orderedSplit_adjoint_wave S i j (u t) (B t)
        change (d : ℂ) • ScalarModel.symmetrize (addSlot (S.wave i (u t))
          (fun k => A t (freeTotal c.hbar k) • S.wave j v k)) =ᵐ[volume] S.wave (i+j) (W i j t)
        filter_upwards [(hWave.trans hSymm).symm] with k hk
        funext spin
        let q := ScalarModel.symmetrize (addSlot (S.wave i (u t))
          (fun k => A t (freeTotal c.hbar k) • S.wave j v k))
        have hEntry : d • q k spin = S.wave (i+j) (W i j t) k spin := congrFun hk spin
        change (d : ℂ) * q k spin = _
        exact (RCLike.real_smul_eq_coe_mul (K := ℂ) d (q k spin)).symm.trans hEntry
    · refine (FieldPhaseOn.zero c (Q n)).congr fun t => ?_
      have hOther := orderedCount_wave_other S hCount (W i j t)
      change S.wave n (orderedCount S (i+j) ((orderedSplit S i j).adjoint
        (orderedPure (u t) (B t)))) =ᵐ[volume] 0 at hOther
      rw [orderedSplit_adjoint_count S i j] at hOther
      exact hOther.symm
  let I := (Finset.range (r+1)).product (Finset.range (s+1))
  have hSummands (ij : ℕ × ℕ) (hij : ij ∈ I) :
      FieldPhaseOn c (Q n) (fun t => S.wave n (W ij.1 ij.2 t)) := by
    have hj : ij.2 ∈ Finset.range (s+1) := (Finset.mem_product.mp hij).2
    exact hPhase ij.1 ij.2 (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  refine (FieldPhaseOn.sum I (fun ij t => S.wave n (W ij.1 ij.2 t)) hSummands).congr fun t => ?_
  have hJoin : (∑ ij ∈ I, W ij.1 ij.2 t) = fieldJoin S r s (orderedPure (u t) (B t)) := by
    simp only [fieldJoin, sum_apply]
    exact Finset.sum_product' _ _ (fun i j => W i j t)
  simpa only [Finset.sum_apply, hJoin] using (Fields.wave_sum S I (fun ij => W ij.1 ij.2 t) n).symm

/-- Each occupation of the finite join has one more positive group when the
second factor is spatially dated and has zero vacuum wave. -/
theorem fieldJoin_phase {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (r s : ℕ) {g : ℕ} {u : ℝ → x.H.E} {v : x.H.E}
    (hu : ∀ n, FieldPhase c g (fun t => x.F.wave n (u t)))
    (hv : x.F.wave 0 v =ᵐ[volume] 0) (n : ℕ) :
    FieldPhase c (g+1) (fun t => x.F.wave n
      (fieldJoin S r s (orderedPure (u t)
        (x.F.charge.bounded (fun P : Four => forward c.hbar t ‖P.2‖) v)))) :=
  fieldJoin_phaseOn S hF r s (P := fun _ => FieldBlocks g) (Q := fun _ => FieldBlocks (g+1))
    hu hv (fun _ _ hj _ _ hp => hp.append hj) (fun _ _ σ hp => hp.relabel σ) n

end QG.Scalar.Scattering
