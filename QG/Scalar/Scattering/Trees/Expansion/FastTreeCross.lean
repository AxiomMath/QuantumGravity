import QG.Scalar.Scattering.Trees.Expansion.FastTreeDown
import QG.Scalar.Scattering.Trees.Expansion.FastTreePhysical
import QG.Scalar.Scattering.Trees.Expansion.FastTreeTranspose
import QG.Scalar.Scattering.DatedPackets.DatedGapIntertwine
import QG.Scalar.Scattering.Collision.Angular.MixedChartInjection
import QG.Scalar.Scattering.Products.OrderedExtension

/-! Ordered waves of the contracted leg in the flight recursion. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition

open private fieldJoin_sectorInner_addSlot
  from QG.Scalar.Scattering.DatedPackets.FieldJoinWave
open private fastTreeLift_cast_apply fastTreeLift_symmLinear fastTreeLift_cast_wave fastTreeLift_cast_symm
  from QG.Scalar.Scattering.Trees.Expansion.FastTreeLift
open private orderedCount_wave_same orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower
open private orderedSplit_adjoint_count from QG.Scalar.Scattering.DatedPackets.FieldJoin
open private sectorInner_swap from QG.Scalar.Scattering.DatedPackets.FieldOpeningTest
open private symmetrize_ae_congr from QG.Scalar.Scattering.PairComparison.PairLossSupport
open private config_total from QG.Boson.Removal.Extension
open private sectorInner_add_right_of_memLp from QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra

/-- Attach a marked head while keeping the existing ordered list intact. -/
def fastTreeCross_cons {n : ℕ} (R : Sector 1) (u : Sector n) : Sector (n+1) :=
  fun k i => R (fun _ => k 0) (fun _ => i 0) * u (Fin.tail k) (Fin.tail i)

private theorem fastTreeCross_cons_cast {n : ℕ} (R : Sector 1) (u : Sector n) :
    fastTreeCross_cons R u = ((Nat.add_comm 1 n ▸ addSlot R u) : Sector (n+1)) := by
  let e := finCongr (Nat.add_comm 1 n)
  have hHead (i : Fin 1) : e (Fin.castAdd n i) = 0 := by
    have hi : i = 0 := by omega
    subst i
    apply Fin.ext
    rfl
  have hTail (i : Fin n) : e (Fin.natAdd 1 i) = i.succ := by
    apply Fin.ext
    change 1 + i.val = i.val + 1
    omega
  funext k i
  rw [fastTreeLift_cast_apply]
  change fastTreeCross_cons R u k i = addSlot R u (k ∘ e) (i ∘ e)
  simp only [fastTreeCross_cons, addSlot, Function.comp_apply, hHead, hTail]
  rfl

private theorem fastTreeCross_cast_ordered {l n : ℕ} (e : l = n)
    {u : Sector l} (hu : Ordered u) : Ordered ((e ▸ u) : Sector n) := by
  cases e
  exact hu

private theorem fastTreeCross_cast_inner {l n : ℕ} (e : l = n) (u v : Sector l) :
    sectorInner ((e ▸ u) : Sector n) ((e ▸ v) : Sector n) = sectorInner u v := by
  cases e
  rfl

private theorem fastTreeCross_cons_ordered {n : ℕ} {R : Sector 1} {u : Sector n}
    (hR : Ordered R) (hu : Ordered u) : Ordered (fastTreeCross_cons R u) := by
  rw [fastTreeCross_cons_cast]
  exact fastTreeCross_cast_ordered _ (ordered_addSlot hR hu)

private theorem fastTreeCross_cons_inner {n : ℕ} (R Q : Sector 1) (u v : Sector n) :
    sectorInner (fastTreeCross_cons R u) (fastTreeCross_cons Q v) =
      sectorInner R Q * sectorInner u v := by
  rw [fastTreeCross_cons_cast, fastTreeCross_cons_cast, fastTreeCross_cast_inner,
    fieldJoin_sectorInner_addSlot]

private theorem fastTreeCross_cons_congr {n : ℕ} {R R' : Sector 1} {u u' : Sector n}
    (hR : R =ᵐ[volume] R') (hu : u =ᵐ[volume] u') :
    fastTreeCross_cons R u =ᵐ[volume] fastTreeCross_cons R' u' := by
  have hHead : Measure.QuasiMeasurePreserving
      (fun k : Shell (n+1) => fun _ : Fin 1 => k 0) volume volume :=
    ((volume_preserving_funUnique (Fin 1) Space3).symm
      (MeasurableEquiv.funUnique (Fin 1) Space3)).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_fst.comp (fastTreeHead_preserving n).quasiMeasurePreserving)
  have hTail : Measure.QuasiMeasurePreserving (Fin.tail : Shell (n+1) → Shell n) volume volume :=
    Measure.quasiMeasurePreserving_snd.comp (fastTreeHead_preserving n).quasiMeasurePreserving
  filter_upwards [hHead.ae hR, hTail.ae hu] with k hk ht
  change R (fun _ => k 0) = R' (fun _ => k 0) at hk
  funext i
  simp only [fastTreeCross_cons, hk, ht]

private theorem fastTreeCross_perm_ordered {n : ℕ} {u : Sector n}
    (hu : Ordered u) (σ : Equiv.Perm (Fin n)) : Ordered (fastTreePerm σ u) := by
  refine ⟨fun i => (hu.1 (i ∘ σ)).comp_measurePreserving (shell_perm_preserving σ), ?_⟩
  filter_upwards [(shell_perm_preserving σ).quasiMeasurePreserving.ae hu.2] with k hk i j
  have hs := hk (i ∘ σ) (σ.symm j)
  change Screen (k (σ (σ.symm j))) _ at hs
  rw [Equiv.apply_symm_apply] at hs
  have hUpdate (a : Component) :
      Function.update i j a ∘ σ = Function.update (i ∘ σ) (σ.symm j) a := by
    simpa only [Equiv.apply_symm_apply] using
      Function.update_comp_eq_of_injective i (f := ⇑σ) σ.injective (σ.symm j) a
  simpa only [fastTreePerm, hUpdate] using hs

/-- Average over the two active daughter labels, leaving all spectator
labels in their original order. -/
def fastTreeCross_average {m : ℕ} (u : Sector (m+2)) : Sector (m+2) :=
  (2 : ℂ)⁻¹ • (u + fastTreePerm (Equiv.swap 0 1) u)

private theorem fastTreeCross_average_ordered {m : ℕ} {u : Sector (m+2)} (hu : Ordered u) :
    Ordered (fastTreeCross_average u) := by
  have hp := fastTreeCross_perm_ordered hu (Equiv.swap 0 1)
  refine ⟨fun i => ((hu.1 i).add (hp.1 i)).const_mul _, ?_⟩
  filter_upwards [hu.2, hp.2] with k hk hp i j
  exact screen_smul _ (screen_add (hk i j) (hp i j))

private theorem fastTreeCross_average_congr {m : ℕ} {u v : Sector (m+2)}
    (h : u =ᵐ[volume] v) : fastTreeCross_average u =ᵐ[volume] fastTreeCross_average v := by
  filter_upwards [h, (shell_perm_preserving (Equiv.swap (0 : Fin (m+2)) 1)).quasiMeasurePreserving.ae h]
    with k hk hs
  funext i
  simp only [fastTreeCross_average, fastTreePerm, Pi.smul_apply, Pi.add_apply, hk,
    show u (k ∘ Equiv.swap 0 1) = v (k ∘ Equiv.swap 0 1) from hs]

private theorem fastTreeCross_join_congr (K : FastTreeKernel) {m : ℕ} {u v : Sector (m+2)}
    (h : u =ᵐ[volume] v) : fastTreeJoin K u =ᵐ[volume] fastTreeJoin K v := by
  have hChart := (fastTreeChart_preserving m).symm (fastTreeChart m)
  rw [Measure.volume_eq_prod] at hChart
  have hProd : ∀ᵐ q : Shell (m+1) × Space3 ∂(volume : Measure (Shell (m+1))).prod volume,
      u (fastTreeDaughters q.1 q.2) = v (fastTreeDaughters q.1 q.2) := by
    simpa only [fastTreeChart_symm] using hChart.quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_prod hProd] with k hk
  funext i
  unfold fastTreeJoin
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => integral_congr_ae ?_
  exact hk.mono fun p hp => by dsimp only; rw [hp]

private theorem fastTreeCross_join_smul (K : FastTreeKernel) {m : ℕ} (z : ℂ) (u : Sector (m+2)) :
    fastTreeJoin K (z • u) = z • fastTreeJoin K u := by
  funext k i
  simp only [fastTreeJoin, Pi.smul_apply, smul_eq_mul, mul_left_comm _ z, integral_const_mul,
    ← Finset.mul_sum]

private theorem fastTreeCross_symm_smul {n : ℕ} (z : ℂ) (u : Sector n) :
    symmetrize (z • u) = z • symmetrize u :=
  (fastTreeLift_symmLinear n).map_smul z u

private theorem fastTreeCross_average_two (u : Sector 2) :
    fastTreeCross_average (m := 0) u = symmetrize u := by
  funext k i
  rw [symmetrize_two_slots]
  simp only [fastTreeCross_average, Pi.smul_apply, smul_eq_mul, Pi.add_apply, fastTreePerm, div_eq_inv_mul]

private theorem fastTreeCross_orderedWave {H : Hilbert} (S : Sectors H) (n : ℕ) (v : H.E) :
    Ordered (S.wave n v) := ⟨(S.valid n v).1, (S.valid n v).2.2⟩

/-- The single crossed mark, with the two daughter orders averaged. -/
theorem fastTreeCross_single_wave {c : Constants} {x : Realized c} (p : Packets x)
    {S : Sectors x.H} {T : Op x.H} (hT : OrderedVertex S (lateShear c) T)
    (hF : x.F = S.fock c.hbar) (D : RareGapCut) (j : ℕ) (r v : x.H.E) :
    S.wave 1 (((orderedOpening S T).adjoint ∘L orderedInsert r) v) =ᵐ[volume]
      (Real.sqrt 2 : ℂ) • symmetrize
        (fastTreeJoin (FastTreeVertex.shear.kernel c (lateShear c).cut D j)
          (fastTreeCross_average (fastTreeCross_cons (S.wave 1 r) (S.wave 1 v)))) := by
  let K := FastTreeVertex.shear.kernel c (lateShear c).cut D j
  let z := (orderedSplit S 1 1).adjoint (orderedPure r v)
  have hz : orderedCount S 2 z = z := orderedSplit_adjoint_count S 1 1 _
  have hTAdj : orderedCount S 1 (T.adjoint z) = T.adjoint z := by
    have h := congrArg (fun A : Op x.H => A.adjoint)
      (show T.comp (orderedCount S 1) = T from ContinuousLinearMap.ext hT.input)
    rw [adjoint_comp, orderedCount_adjoint] at h
    exact DFunLike.congr_fun h z
  have hDown := (fastTreePhysical_shear p hT hF D j).down hF
    (FastTreeVertex.shear.regular c (lateShear c) D j) 0 z
  rw [datedGap_block_zero_adjoint, hz, hTAdj] at hDown
  have hInput := orderedSplit_adjoint_wave S 1 1 r v
  have hCons : fastTreeCross_cons (S.wave 1 r) (S.wave 1 v) =
      addSlot (S.wave 1 r) (S.wave 1 v) := by
    rw [fastTreeCross_cons_cast]
  change S.wave 2 z =ᵐ[volume] _ at hInput
  rw [← hCons, ← fastTreeCross_average_two, RCLike.real_smul_eq_coe_smul (K := ℂ)] at hInput
  have hScale : Real.sqrt (((1+1).choose 1 : ℕ) : ℝ) = Real.sqrt 2 := by norm_num
  rw [hScale] at hInput
  have he := symmetrize_ae_congr (fastTreeCross_join_congr K hInput)
  rw [comp_apply, orderedOpening, adjoint_comp, comp_apply, orderedInsert_apply]
  change S.wave 1 (T.adjoint z) =ᵐ[volume] _
  norm_num [show (0+2).choose 2 = 1 by decide] at hDown
  rw [fastTreeCross_join_smul, fastTreeCross_symm_smul] at he
  have hOut : S.wave 1 (T.adjoint z) =ᵐ[volume]
      symmetrize (fastTreeJoin (m := 0) K (S.wave 2 z)) := hDown
  exact hOut.trans he

private def fastTreeCross_pair {m : ℕ} (F : Sector 2) (G : Sector m) : Sector (m+2) :=
  fun k i => F (Fin.cons (k 0) (fun _ => k 1)) (Fin.cons (i 0) (fun _ => i 1)) *
    G (Fin.tail (Fin.tail k)) (Fin.tail (Fin.tail i))

private theorem fastTreeCross_cons_cons {m : ℕ} (R Q : Sector 1) (G : Sector m) :
    fastTreeCross_cons R (fastTreeCross_cons Q G) =
      fastTreeCross_pair (fastTreeCross_cons R Q) G := by
  funext k i
  simp only [fastTreeCross_cons, fastTreeCross_pair, Fin.cons_zero, Fin.tail_cons,
    ← Fin.succ_zero_eq_one, mul_assoc]
  rfl

private theorem fastTreeCross_swap_pair {m : ℕ} (F : Sector 2) (G : Sector m) :
    fastTreePerm (Equiv.swap 0 1) (fastTreeCross_pair F G) =
      fastTreeCross_pair (fastTreePerm (Equiv.swap 0 1) F) G := by
  have hTail {α : Type} (k : Fin (m+2) → α) :
      Fin.tail (Fin.tail (k ∘ Equiv.swap 0 1)) = Fin.tail (Fin.tail k) := by
    funext j
    have h₀ : (j.succ.succ : Fin (m+2)) ≠ 0 := Fin.succ_ne_zero _
    have h₁ : (j.succ.succ : Fin (m+2)) ≠ 1 := by
      intro h
      have h' : j.succ = 0 := Fin.succ_inj.mp (h.trans Fin.succ_zero_eq_one.symm)
      exact Fin.succ_ne_zero j h'
    simp only [Fin.tail, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h₀ h₁]
  have hHead {α : Type} (k : Fin (m+2) → α) :
      Fin.cons (k 1) (fun _ : Fin 1 => k 0) =
        Fin.cons (k 0) (fun _ : Fin 1 => k 1) ∘ Equiv.swap 0 1 := by
    funext j
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp only [Fin.succ_zero_eq_one, Function.comp_apply, Equiv.swap_apply_right, Fin.cons_zero]
      rfl
  funext k i
  simp only [fastTreePerm, fastTreeCross_pair, Function.comp_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right, hTail, hHead]

private theorem fastTreeCross_average_pair {m : ℕ} (F : Sector 2) (G : Sector m) :
    fastTreeCross_average (fastTreeCross_pair F G) =
      fastTreeCross_pair (fastTreeCross_average F) G := by
  funext k i
  simp only [fastTreeCross_average, fastTreeCross_swap_pair, fastTreeCross_pair, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, add_mul, mul_assoc]

private theorem fastTreeCross_join_pair (K : FastTreeKernel) {m : ℕ} (F : Sector 2)
    (G : Sector m) :
    fastTreeJoin K (fastTreeCross_pair F G) =
      fastTreeCross_cons (fastTreeJoin K F) G := by
  have hOne {α : Type} (x : α) (e : Fin 0 → α) :
      Fin.cons x e = (fun _ : Fin 1 => x) := by
    funext j
    have hj : j = 0 := by
      apply Fin.ext
      exact Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.zero_le _)
    rw [hj]
    rfl
  funext k i
  simp only [fastTreeJoin, fastTreeCross_pair, fastTreeCross_cons, fastTreeDaughters,
    Fin.cons_zero, ← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.tail_cons, hOne, ← mul_assoc,
    integral_mul_const, Finset.sum_mul]

private theorem fastTreeCross_cons_smul {m : ℕ} (z : ℂ) (R : Sector 1) (G : Sector m) :
    fastTreeCross_cons (z • R) G = z • fastTreeCross_cons R G := by
  funext k i
  simp only [fastTreeCross_cons, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem fastTreeCross_cons_smul_right {m : ℕ} (z : ℂ) (R : Sector 1) (G : Sector m) :
    fastTreeCross_cons R (z • G) = z • fastTreeCross_cons R G := by
  funext k i
  simp only [fastTreeCross_cons, Pi.smul_apply, smul_eq_mul, mul_left_comm]

private theorem fastTreeCross_average_smul {m : ℕ} (z : ℂ) (u : Sector (m+2)) :
    fastTreeCross_average (z • u) = z • fastTreeCross_average u := by
  funext k i
  simp only [fastTreeCross_average, fastTreePerm, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    ← mul_add, mul_left_comm]

private theorem fastTreeCross_symm_one (u : Sector 1) : symmetrize u = u := by
  have h (σ : Equiv.Perm (Fin 1)) : σ = Equiv.refl (Fin 1) :=
    Equiv.ext fun _ => Subsingleton.elim _ _
  funext k i
  simp [symmetrize, h]

private theorem fastTreeCross_exponential (f : Amp) (m : ℕ) :
    fastTreeCross_cons (exponentialSector f 1) (exponentialSector f m) =
      (Real.sqrt (m+1 : ℝ) : ℂ) • exponentialSector f (m+1) := by
  have hRoot : (Real.sqrt (m+1).factorial : ℂ) =
      (Real.sqrt (m+1 : ℝ) : ℂ) * (Real.sqrt m.factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Complex.ofReal_mul, Nat.cast_add, Nat.cast_one]
  have hCount : (Real.sqrt (m+1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hFactorial : (Real.sqrt m.factorial : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m)))
  funext k i
  have hOne (q : Shell 1) (s : Spins 1) : exponentialSector f 1 q s = f (q 0) (s 0) := by
    simp [exponentialSector]
  simp only [fastTreeCross_cons, hOne, Pi.smul_apply, smul_eq_mul]
  simp only [exponentialSector, Fin.prod_univ_succ, Fin.tail, hRoot]
  field_simp [hCount, hFactorial]

private theorem fastTreeCross_coherent {c : Constants} {x : Realized c} (p : Packets x)
    {S : Sectors x.H} {T : Op x.H} (hT : OrderedVertex S (lateShear c) T)
    (hF : x.F = S.fock c.hbar) (D : RareGapCut) (j m : ℕ) (r : x.H.E)
    (a : realFrameSpace) :
    let A := orderedBlock S 1 1 ((orderedOpening S T).adjoint ∘L orderedInsert r) m
    let K := FastTreeVertex.shear.kernel c (lateShear c).cut D j
    S.wave (m+1) (A (S.expVec (configuration a))) =ᵐ[volume]
      ((Real.sqrt 2 : ℂ) * (m+1 : ℂ)) • symmetrize
        (fastTreeJoin K (fastTreeCross_average
          (fastTreeCross_cons (S.wave 1 r) (S.wave (m+1) (S.expVec (configuration a)))))) := by
  intro A K
  let v := S.expVec (configuration a)
  let C := (orderedOpening S T).adjoint ∘L orderedInsert r
  let R := S.wave 1 r
  let E := exponentialSector (configuration a)
  let J := fastTreeJoin K (fastTreeCross_average (fastTreeCross_cons R (E 1)))
  let d : ℂ := (Real.sqrt (m+1 : ℝ) : ℂ)
  have hBlock : A v =
      (orderedSplit S 1 m).adjoint (orderedPure (C (orderedPower S 1 a)) (orderedPower S m a)) := by
    simp only [A, C, v, orderedBlock, comp_apply, orderedSplit_exp, orderedTensorMap_pure, id_apply]
  have hE (n : ℕ) : S.wave n (orderedPower S n a) =ᵐ[volume] E n :=
    (orderedCount_wave_same S n v).trans (S.exponential (config_valid a) n)
  have hRow := fastTreeCross_single_wave p hT hF D j r (orderedPower S 1 a)
  have hRow' : S.wave 1 (C (orderedPower S 1 a)) =ᵐ[volume] (Real.sqrt 2 : ℂ) • J := by
    refine hRow.trans ?_
    simp only [fastTreeCross_symm_one]
    exact (fastTreeCross_join_congr K (fastTreeCross_average_congr
      (fastTreeCross_cons_congr EventuallyEq.rfl (hE 1)))).const_smul _
  have hLift : S.wave (m+1) (A v) =ᵐ[volume]
      (d * (Real.sqrt 2 : ℂ)) • symmetrize (fastTreeCross_cons J (E m)) := by
    have h := orderedSplit_adjoint_wave S 1 m (C (orderedPower S 1 a)) (orderedPower S m a)
    have hCoeff : (Real.sqrt ((1+m : ℕ) : ℝ) : ℂ) = d := by
      rw [Nat.add_comm 1 m, Nat.cast_add, Nat.cast_one]
    rw [← hBlock, RCLike.real_smul_eq_coe_smul (K := ℂ), Nat.choose_one_right,
      RCLike.ofReal_eq_complex_ofReal, hCoeff] at h
    have h' := fastTreeLift_cast_wave S (Nat.add_comm 1 m) h
    rw [fastTreeLift_cast_symm] at h'
    have hCast : ((Nat.add_comm 1 m ▸ addSlot (S.wave 1 (C (orderedPower S 1 a)))
        (S.wave m (orderedPower S m a))) : Sector (m+1)) =
        fastTreeCross_cons (S.wave 1 (C (orderedPower S 1 a))) (S.wave m (orderedPower S m a)) :=
      (fastTreeCross_cons_cast _ _).symm
    rw [hCast] at h'
    refine h'.trans ?_
    have he := (symmetrize_ae_congr (fastTreeCross_cons_congr hRow' (hE m))).const_smul d
    rw [fastTreeCross_cons_smul, fastTreeCross_symm_smul, smul_smul] at he
    exact he
  have hFactor : fastTreeCross_cons J (E m) = d •
      fastTreeJoin K (fastTreeCross_average (fastTreeCross_cons R (E (m+1)))) := by
    have he := congrArg
      (fun U => fastTreeJoin K (fastTreeCross_average (fastTreeCross_cons R U)))
      (fastTreeCross_exponential (configuration a) m)
    change fastTreeJoin K (fastTreeCross_average (fastTreeCross_cons R
      (fastTreeCross_cons (E 1) (E m)))) =
        fastTreeJoin K (fastTreeCross_average (fastTreeCross_cons R (d • E (m+1)))) at he
    rwa [fastTreeCross_cons_cons, fastTreeCross_average_pair, fastTreeCross_join_pair,
      fastTreeCross_cons_smul_right, fastTreeCross_average_smul, fastTreeCross_join_smul] at he
  have hd : d * d = (m+1 : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (Real.mul_self_sqrt (by positivity))
  rw [hFactor, fastTreeCross_symm_smul, smul_smul, mul_comm d (Real.sqrt 2 : ℂ), mul_assoc, hd] at hLift
  exact hLift.trans ((symmetrize_ae_congr (fastTreeCross_join_congr K
    (fastTreeCross_average_congr (fastTreeCross_cons_congr EventuallyEq.rfl
      (S.exponential (config_valid a) (m+1)).symm)))).const_smul _)

private theorem fastTreeCross_cons_add {n : ℕ} (R : Sector 1) (u v : Sector n) :
    fastTreeCross_cons R (u+v) = fastTreeCross_cons R u + fastTreeCross_cons R v := by
  funext k i
  simp only [fastTreeCross_cons, Pi.add_apply, mul_add]

open private orderedLp orderedLp_inner from QG.Scalar.Scattering.Products.OrderedExtension

private theorem fastTreeCross_cons_norm {n : ℕ} {R : Sector 1} {u : Sector n}
    (hR : Ordered R) (hu : Ordered u) :
    ‖orderedLp (fastTreeCross_cons R u)‖ = ‖orderedLp R‖ * ‖orderedLp u‖ := by
  have hZ := (fastTreeCross_cons_ordered hR hu).1
  have he := fastTreeCross_cons_inner R R u u
  rw [← orderedLp_inner hZ hZ, ← orderedLp_inner hR.1 hR.1, ← orderedLp_inner hu.1 hu.1,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at he
  have hs := congrArg norm he
  simp only [norm_mul, norm_pow, RCLike.norm_ofReal, abs_norm, ← mul_pow] at hs
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hs

private def fastTreeCross_pair_clm {c : Constants} {x : Realized c} {S : Sectors x.H}
    (hF : x.F = S.fock c.hbar) {n : ℕ} {R : Sector 1} (hR : Ordered R)
    {w : Sector (n+1)} (hw : FastTreeL2 w) : x.H.E →L[ℂ] ℂ := by
  let L : x.H.E →ₗ[ℂ] ℂ :=
    { toFun := fun v => sectorInner w (fastTreeCross_cons R (S.wave n v))
      map_add' := fun u v => by
        rw [sectorInner_congr EventuallyEq.rfl
          (fastTreeCross_cons_congr EventuallyEq.rfl (S.wave_add n u v)), fastTreeCross_cons_add]
        exact sectorInner_add_right_of_memLp hw
          (fastTreeCross_cons_ordered hR (fastTreeCross_orderedWave S n u)).1
          (fastTreeCross_cons_ordered hR (fastTreeCross_orderedWave S n v)).1
      map_smul' := fun z u => by
        rw [sectorInner_congr EventuallyEq.rfl
          (fastTreeCross_cons_congr EventuallyEq.rfl (S.wave_smul n z u)),
          fastTreeCross_cons_smul_right, sectorInner_const_smul_right]
        rfl }
  refine L.mkContinuous (‖orderedLp w‖ * ‖orderedLp R‖) fun v => ?_
  have hOrd := fastTreeCross_orderedWave S n v
  have hCons := fastTreeCross_cons_ordered hR hOrd
  have hNorm := sectorInner_le_norm x n v
  have hWave : x.F.wave = S.wave := by rw [hF]; rfl
  rw [hWave, ← orderedLp_inner hOrd.1 hOrd.1] at hNorm
  change RCLike.re ⟪orderedLp (S.wave n v), orderedLp (S.wave n v)⟫_ℂ ≤ ‖v‖ ^ 2 at hNorm
  rw [← norm_sq_eq_re_inner] at hNorm
  have hv : ‖orderedLp (S.wave n v)‖ ≤ ‖v‖ := le_of_sq_le_sq hNorm (norm_nonneg _)
  change ‖sectorInner w (fastTreeCross_cons R (S.wave n v))‖ ≤ _
  rw [← orderedLp_inner hw hCons.1]
  apply (norm_inner_le_norm _ _).trans
  rw [fastTreeCross_cons_norm hR hOrd, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) (norm_nonneg _)

private theorem fastTreeCross_join_pairing {c : Constants} {x : Realized c}
    {S : Sectors x.H} (hF : x.F = S.fock c.hbar) (m : ℕ) {K : FastTreeKernel}
    (hK : FastTreeRegular K) {R : Sector 1} (hR : Ordered R) (u : x.H.E) :
    ∃ L : x.H.E →L[ℂ] ℂ, ∀ v, L v = sectorInner (S.wave (m+1) u)
      (symmetrize (fastTreeJoin K (fastTreeCross_average (fastTreeCross_cons R (S.wave (m+1) v))))) := by
  let σ := Equiv.swap (0 : Fin (m+2)) 1
  let W := fastTreeSplit K (S.wave (m+1) u)
  have hW : FastTreeL2 W := hK.split (S.valid (m+1) u).1
  have hW' : FastTreeL2 (fastTreePerm σ.symm W) := fun i =>
    (hW (i ∘ σ.symm)).comp_measurePreserving (shell_perm_preserving σ.symm)
  refine ⟨(2 : ℂ)⁻¹ •
    (fastTreeCross_pair_clm (S := S) hF hR hW + fastTreeCross_pair_clm (S := S) hF hR hW'), ?_⟩
  intro v
  let V := fastTreeCross_cons R (S.wave (m+1) v)
  have hV : Ordered V := fastTreeCross_cons_ordered hR (fastTreeCross_orderedWave S _ v)
  have hAvg := (fastTreeCross_average_ordered hV).1
  rw [sectorInner_symmetrize_right (S.valid (m+1) u) (hK.join hAvg)]
  have hDual := congrArg conj (hK.dual (S.valid (m+1) u).1 hAvg)
  rw [sectorInner_swap, sectorInner_swap] at hDual
  rw [← hDual, smul_apply, add_apply, smul_eq_mul]
  change (2 : ℂ)⁻¹ * (sectorInner W V + sectorInner (fastTreePerm σ.symm W) V) =
    sectorInner W (fastTreeCross_average V)
  rw [fastTreeCross_average, sectorInner_const_smul_right, sectorInner_add_right_of_memLp hW hV.1
    (fastTreeCross_perm_ordered hV σ).1, fastTreePerm_dual]

/-- The crossed flight block on every Fock vector, with the two daughter
orders averaged and the spectator labels unchanged before symmetrizing. -/
theorem fastTreeCross_wave {c : Constants} {x : Realized c} (p : Packets x)
    {S : Sectors x.H} {T : Op x.H} (hT : OrderedVertex S (lateShear c) T)
    (hF : x.F = S.fock c.hbar) (D : RareGapCut) (j m : ℕ) (r v : x.H.E) :
    S.wave (m+1) (orderedBlock S 1 1 ((orderedOpening S T).adjoint ∘L orderedInsert r) m v)
      =ᵐ[volume] ((Real.sqrt 2 : ℂ) * (m+1 : ℂ)) • symmetrize
        (fastTreeJoin (FastTreeVertex.shear.kernel c (lateShear c).cut D j)
          (fastTreeCross_average (fastTreeCross_cons (S.wave 1 r) (S.wave (m+1) v)))) := by
  let A := orderedBlock S 1 1 ((orderedOpening S T).adjoint ∘L orderedInsert r) m
  let K := FastTreeVertex.shear.kernel c (lateShear c).cut D j
  let R := S.wave 1 r
  let d : ℂ := (Real.sqrt 2 : ℂ) * (m+1 : ℂ)
  let F (z : x.H.E) := symmetrize (fastTreeJoin K (fastTreeCross_average
    (fastTreeCross_cons R (S.wave (m+1) z))))
  have hK := FastTreeVertex.shear.regular c (lateShear c) D j
  have hR := fastTreeCross_orderedWave S 1 r
  have hOut (z : x.H.E) (n : ℕ) (hn : n ≠ m+1) : S.wave n (A z) =ᵐ[volume] 0 := by
    have hCount : orderedCount S (m+1) (A z) = A z := by
      rw [Nat.add_comm m 1]
      exact orderedBlock_output S 1 1 _ m z
    rw [← hCount]
    exact orderedCount_wave_other S hn _
  have hFv : SymmetricSector (F v) :=
    ordered_symmetrize (hK.join_ordered (fastTreeCross_average_ordered
      (fastTreeCross_cons_ordered hR (fastTreeCross_orderedWave S _ v))))
  obtain ⟨w, hw, hwOther⟩ := Fields.single_sector S hFv
  have hEq : A v = d • w := by
    apply ext_inner_left ℂ
    intro u
    obtain ⟨L, hL⟩ := fastTreeCross_join_pairing hF m hK hR u
    let M : x.H.E →L[ℂ] ℂ := innerSL ℂ u ∘L A
    have hML : M = d • L := by
      apply onTotal (config_total S)
      intro a
      have he := fastTreeCross_coherent p hT hF D j m r a
      change S.wave (m+1) (A (S.expVec (configuration a))) =ᵐ[volume]
        d • F (S.expVec (configuration a)) at he
      change ⟪u, A (S.expVec (configuration a))⟫_ℂ = d * L (S.expVec (configuration a))
      rw [Fields.sector_only_pairing S (hOut _), sectorInner_congr EventuallyEq.rfl he,
        sectorInner_const_smul_right, hL]
    change M v = ⟪u, d • w⟫_ℂ
    rw [hML, smul_apply, smul_eq_mul, hL, inner_smul_right,
      Fields.sector_only_pairing S hwOther, sectorInner_congr EventuallyEq.rfl hw]
  change S.wave (m+1) (A v) =ᵐ[volume] d • F v
  rw [hEq]
  exact (S.wave_smul (m+1) d w).trans (hw.const_smul d)

/-- The chronological double mark contracts its two one-particle inputs
with one join, with the same daughter average as the spectator block. -/
theorem fastTreeCross_double_wave {c : Constants} {x : Realized c} (p : Packets x)
    {S : Sectors x.H} {T : Op x.H} (hT : OrderedVertex S (lateShear c) T)
    (hF : x.F = S.fock c.hbar) (D : RareGapCut) (j : ℕ) (r s : x.H.E) :
    S.wave 1 (((orderedOpening S T).adjoint ∘L orderedInsert r) s) =ᵐ[volume]
      (Real.sqrt 2 : ℂ) •
        fastTreeJoin (FastTreeVertex.shear.kernel c (lateShear c).cut D j)
          (fastTreeCross_average (fastTreeCross_cons (S.wave 1 r) (S.wave 1 s))) := by
  simpa only [fastTreeCross_symm_one] using fastTreeCross_single_wave p hT hF D j r s

/-- Insert the double mark before symmetrizing with the unchanged spectators. -/
theorem fastTreeCross_double_insert_wave {c : Constants} {x : Realized c} (p : Packets x)
    {S : Sectors x.H} {T : Op x.H} (hT : OrderedVertex S (lateShear c) T)
    (hF : x.F = S.fock c.hbar) (D : RareGapCut) (j m : ℕ) (r s v : x.H.E) :
    S.wave (m+1) ((orderedSplit S 1 m).adjoint
      (orderedPure (((orderedOpening S T).adjoint ∘L orderedInsert r) s) v)) =ᵐ[volume]
      ((Real.sqrt (m+1 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ)) • symmetrize
        (fastTreeCross_cons (fastTreeJoin (FastTreeVertex.shear.kernel c (lateShear c).cut D j)
          (fastTreeCross_average (fastTreeCross_cons (S.wave 1 r) (S.wave 1 s)))) (S.wave m v)) := by
  let w := ((orderedOpening S T).adjoint ∘L orderedInsert r) s
  have h := orderedSplit_adjoint_wave S 1 m w v
  have hCoeff : (Real.sqrt ((1+m : ℕ) : ℝ) : ℂ) = (Real.sqrt (m+1 : ℝ) : ℂ) := by
    rw [Nat.add_comm 1 m, Nat.cast_add, Nat.cast_one]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), Nat.choose_one_right,
    RCLike.ofReal_eq_complex_ofReal, hCoeff] at h
  have hs := fastTreeLift_cast_wave S (Nat.add_comm 1 m) h
  rw [fastTreeLift_cast_symm, ← fastTreeCross_cons_cast] at hs
  refine hs.trans ?_
  have hRow := fastTreeCross_double_wave p hT hF D j r s
  change S.wave 1 w =ᵐ[volume] _ at hRow
  have he := (symmetrize_ae_congr (fastTreeCross_cons_congr hRow
    (EventuallyEq.rfl : S.wave m v =ᵐ[volume] S.wave m v))).const_smul
      (Real.sqrt (m+1 : ℝ) : ℂ)
  rw [fastTreeCross_cons_smul, fastTreeCross_symm_smul, smul_smul] at he
  exact he

end QG.Scalar.Scattering
