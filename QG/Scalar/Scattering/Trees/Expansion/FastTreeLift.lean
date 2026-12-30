import QG.Scalar.Scattering.Trees.Expansion.FastTreeChart
import QG.Scalar.Scattering.DatedPackets.DatedGapBlock
import QG.Scalar.Scattering.DatedPackets.FieldJoinWave
import QG.Scalar.Scattering.PairComparison.PairLossSupport
import QG.Scalar.Scattering.Reserves.ReserveClosed

/-! The wave of a realized one-to-two row with an arbitrary spectator sector. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields Recognition

open private config_total from QG.Boson.Removal.Extension
open private reserve_wave_subsequence from QG.Scalar.Scattering.Reserves.ReserveClosed
open private orderedCount_wave_same from QG.Scalar.Scattering.Products.OrderedPower
open private fieldJoinAppend fieldJoinAppend_preserving from QG.Scalar.Scattering.DatedPackets.FieldJoinWave
open private symmetrize_ae_congr from QG.Scalar.Scattering.PairComparison.PairLossSupport

/-- A linear wave operation which preserves a.e. sequential limits
also preserves a.e. equality. -/
theorem fastTreeLift_ae_eq {l n : ℕ} (F : Sector l →ₗ[ℂ] Sector n)
    (hF : ∀ (u : ℕ → Sector l) (v : Sector l),
      (∀ᵐ k ∂volume, Tendsto (fun j => u j k) atTop (𝓝 (v k))) →
        ∀ᵐ k ∂volume, Tendsto (fun j => F (u j) k) atTop (𝓝 (F v k)))
    {u v : Sector l} (he : u =ᵐ[volume] v) : F u =ᵐ[volume] F v := by
  have h := hF (fun _ => u) v (he.mono fun k hk => hk ▸ tendsto_const_nhds)
  exact h.mono fun k hk => tendsto_nhds_unique tendsto_const_nhds hk

/-- A bounded operator's coherent wave formula determines its wave on
the Hilbert space when the formula is linear and preserves a.e. sequential limits. -/
theorem fastTreeLift_wave_ext {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hS : x.F = S.fock c.hbar) {l n : ℕ} (A : Op x.H)
    (F : Sector l →ₗ[ℂ] Sector n)
    (hF : ∀ (u : ℕ → Sector l) (v : Sector l),
      (∀ᵐ k ∂volume, Tendsto (fun j => u j k) atTop (𝓝 (v k))) →
        ∀ᵐ k ∂volume, Tendsto (fun j => F (u j) k) atTop (𝓝 (F v k)))
    (h : ∀ f : realFrameSpace, S.wave n (A (S.expVec (configuration f))) =ᵐ[volume]
      F (S.wave l (S.expVec (configuration f)))) (v : x.H.E) :
    S.wave n (A v) =ᵐ[volume] F (S.wave l v) := by
  let D := Submodule.span ℂ (range fun f : realFrameSpace => S.expVec (configuration f))
  have hSpan {u : x.H.E} (hu : u ∈ D) : S.wave n (A u) =ᵐ[volume] F (S.wave l u) := by
    induction hu using Submodule.span_induction with
    | mem _ hu =>
      obtain ⟨f, rfl⟩ := hu
      exact h f
    | zero =>
      rw [map_zero]
      exact (Fields.wave_zero S n).trans
        (by simpa only [map_zero] using (fastTreeLift_ae_eq F hF (Fields.wave_zero S l)).symm)
    | add u w _ _ hu hw =>
      rw [map_add]
      refine (S.wave_add n (A u) (A w)).trans ((hu.add hw).trans ?_)
      rw [← map_add]
      exact (fastTreeLift_ae_eq F hF (S.wave_add l u w)).symm
    | smul a u _ hu =>
      rw [map_smul]
      refine (S.wave_smul n a (A u)).trans ((hu.const_smul a).trans ?_)
      rw [← map_smul]
      exact (fastTreeLift_ae_eq F hF (S.wave_smul l a u)).symm
  have hDense : Dense (D : Set x.H.E) := (totalSpan _).mp (config_total S)
  obtain ⟨w, hw, ht⟩ := mem_closure_iff_seq_limit.mp (hDense v)
  have hWave : x.F.wave = S.wave := by rw [hS]; rfl
  obtain ⟨a, ha, hIn⟩ := reserve_wave_subsequence x l ht
  obtain ⟨b, hb, hOut⟩ := reserve_wave_subsequence x n
    (((A.continuous.tendsto v).comp ht).comp ha.tendsto_atTop)
  rw [hWave] at hIn hOut
  have hIn' := hF (fun j => S.wave l (w (a (b j)))) (S.wave l v)
    (hIn.mono fun _ hk => hk.comp hb.tendsto_atTop)
  filter_upwards [hIn', hOut, ae_all_iff.mpr fun j => hSpan (hw (a (b j)))] with k hi ho he
  exact tendsto_nhds_unique ho (hi.congr fun j => (he j).symm)

private def fastTreeLift_symmLinear (n : ℕ) : Sector n →ₗ[ℂ] Sector n where
  toFun := symmetrize
  map_add' u v := by
    funext k s
    simp only [symmetrize, Pi.add_apply, Finset.sum_add_distrib, add_div]
  map_smul' a u := by
    funext k s
    simp only [symmetrize, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum,
      mul_div_assoc]

private def fastTreeLift_splitLinear (K : FastTreeKernel) (m : ℕ) :
    Sector (m+1) →ₗ[ℂ] Sector (m+2) where
  toFun := fastTreeSplit K
  map_add' u v := by
    funext k s
    simp only [fastTreeSplit, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a u := by
    funext k s
    simp only [fastTreeSplit, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Symmetrization preserves a.e. pointwise limits by finite relabelling
of the product Lebesgue measure. -/
theorem fastTreeLift_symmetrize_tendsto {n : ℕ} {u : ℕ → Sector n} {v : Sector n}
    (h : ∀ᵐ k ∂volume, Tendsto (fun j => u j k) atTop (𝓝 (v k))) :
    ∀ᵐ k ∂volume, Tendsto (fun j => symmetrize (u j) k) atTop (𝓝 (symmetrize v k)) := by
  have hPerm (σ : Equiv.Perm (Fin n)) : ∀ᵐ k : Shell n ∂volume,
      Tendsto (fun j => u j (k ∘ σ)) atTop (𝓝 (v (k ∘ σ))) :=
    (shell_perm_preserving σ).quasiMeasurePreserving.ae h
  filter_upwards [ae_all_iff.mpr hPerm] with k hk
  apply tendsto_pi_nhds.mpr
  intro s
  unfold symmetrize
  refine Tendsto.div_const (tendsto_finsetSum _ fun σ _ => ?_) _
  exact tendsto_pi_nhds.mp (hk σ) (s ∘ σ)

private theorem fastTreeLift_split_tendsto (K : FastTreeKernel) (m : ℕ)
    {u : ℕ → Sector (m+1)} {v : Sector (m+1)}
    (h : ∀ᵐ k ∂volume, Tendsto (fun j => u j k) atTop (𝓝 (v k))) :
    ∀ᵐ k ∂volume, Tendsto (fun j => fastTreeSplit K (u j) k) atTop (𝓝 (fastTreeSplit K v k)) := by
  have hInc : ∀ᵐ k : Shell (m+2) ∂volume,
      Tendsto (fun j => u j (fastTreeIncident k)) atTop (𝓝 (v (fastTreeIncident k))) :=
    (fastTreeIncident_quasi m).ae h
  filter_upwards [hInc] with k hk
  apply tendsto_pi_nhds.mpr
  intro s
  unfold fastTreeSplit
  exact tendsto_finsetSum _ fun d _ =>
    tendsto_const_nhds.mul (tendsto_pi_nhds.mp hk (Fin.cons d (Fin.tail (Fin.tail s))))

private theorem fastTreeLift_active_average {r s : ℕ} (a : Sector r) (b : Sector s) (z : ℂ) :
    symmetrize (addSlot (z • symmetrize a) b) = z • symmetrize (addSlot a b) := by
  funext k i
  let P := Equiv.Perm (Fin (r+s))
  let Q := Equiv.Perm (Fin r)
  let L (π : P) := addSlot a b (k ∘ π) (i ∘ π)
  let F (π : P) (τ : Q) :=
    a (k ∘ π ∘ Fin.castAdd s ∘ τ) (i ∘ π ∘ Fin.castAdd s ∘ τ) *
      b (k ∘ π ∘ Fin.natAdd r) (i ∘ π ∘ Fin.natAdd r)
  have hSum (τ : Q) : (∑ π : P, F π τ) = ∑ π : P, L π := by
    let e : Fin r ⊕ Fin s ≃ Fin (r+s) := finSumFinEquiv
    let t : P := e.symm.trans ((Equiv.sumCongr τ (Equiv.refl (Fin s))).trans e)
    have hLeft (j : Fin r) : t (Fin.castAdd s j) = Fin.castAdd s (τ j) := by
      change e (Equiv.sumCongr τ (Equiv.refl (Fin s)) (e.symm (e (.inl j)))) = e (.inl (τ j))
      rw [Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
    have hRight (j : Fin s) : t (Fin.natAdd r j) = Fin.natAdd r j := by
      change e (Equiv.sumCongr τ (Equiv.refl (Fin s)) (e.symm (e (.inr j)))) = e (.inr j)
      rw [Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]
    calc
      _ = ∑ π : P, L ((Equiv.mulRight t) π) := by
        refine Finset.sum_congr rfl fun π _ => ?_
        change F π τ = L (π * t)
        have hMul (j : Fin (r+s)) : (π * t) j = π (t j) := rfl
        simp only [F, L, addSlot, Function.comp_def, hMul, hLeft, hRight]
      _ = _ := Equiv.sum_comp (Equiv.mulRight t) L
  have hExpand (π : P) :
      addSlot (z • symmetrize a) b (k ∘ π) (i ∘ π) =
        (z / r.factorial) * (∑ τ : Q, F π τ) := by
    simp only [F, addSlot, symmetrize, Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul, Function.comp_def]
    ring
  change (∑ π : P, addSlot (z • symmetrize a) b (k ∘ π) (i ∘ π)) / (r+s).factorial =
    z * ((∑ π : P, L π) / (r+s).factorial)
  simp_rw [hExpand]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hCard : Fintype.card Q = r.factorial := by
    simp only [Q, Fintype.card_perm, Fintype.card_fin]
  have hNZ : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  simp only [hSum, Finset.sum_const, Finset.card_univ, hCard, nsmul_eq_mul, ← mul_assoc,
    div_mul_cancel₀ _ hNZ, mul_div_assoc]

private theorem fastTreeLift_cast_wave {H : Hilbert} (S : Sectors H)
    {l n : ℕ} (he : l = n) {v : H.E} {u : Sector l} (h : S.wave l v =ᵐ[volume] u) :
    S.wave n v =ᵐ[volume] ((he ▸ u) : Sector n) := by
  cases he
  exact h

private theorem fastTreeLift_cast_symm {l n : ℕ} (he : l = n) (u : Sector l) (z : ℂ) :
    ((he ▸ (z • symmetrize u)) : Sector n) = z • symmetrize ((he ▸ u) : Sector n) := by
  cases he
  rfl

private theorem fastTreeLift_cast_apply {l n : ℕ} (he : l = n) (u : Sector l)
    (k : Shell n) (i : Spins n) :
    ((he ▸ u) : Sector n) k i = u (k ∘ finCongr he) (i ∘ finCongr he) := by
  cases he
  rfl

private theorem fastTreeLift_exponential (V : FastTreeVertex) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (j m : ℕ) (f : Amp) :
    ((Nat.add_comm 2 m ▸ addSlot (V.row c cut D j (exponentialSector f 1))
      (exponentialSector f m)) : Sector (m+2)) =
      (Real.sqrt (m+1 : ℝ) : ℂ) •
        fastTreeSplit (V.kernel c cut D j) (exponentialSector f (m+1)) := by
  let e := finCongr (Nat.add_comm 2 m)
  have hZero : e (Fin.castAdd m (0 : Fin 2)) = 0 := by apply Fin.ext; rfl
  have hOne : e (Fin.castAdd m (1 : Fin 2)) = 1 := by apply Fin.ext; rfl
  have hTail (i : Fin m) : e (Fin.natAdd 2 i) = i.succ.succ := by
    apply Fin.ext
    change 2 + i.val = i.val + 1 + 1
    omega
  have hRoot : (Real.sqrt (m+1).factorial : ℂ) =
      (Real.sqrt (m+1 : ℝ) : ℂ) * (Real.sqrt m.factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Complex.ofReal_mul, Nat.cast_add, Nat.cast_one]
  have hCount : (Real.sqrt (m+1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hFactorial : (Real.sqrt m.factorial : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m)))
  have hSingle (k : Shell 1) (i : Spins 1) :
      exponentialSector f 1 k i = f (k 0) (i 0) := by
    simp [exponentialSector]
  funext k i
  rw [fastTreeLift_cast_apply]
  change addSlot _ _ (k ∘ e) (i ∘ e) = _
  simp only [addSlot, FastTreeVertex.row, Function.comp_apply, hZero, hOne, hTail, hSingle,
    Pi.smul_apply, smul_eq_mul, fastTreeSplit, FastTreeVertex.kernel]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [exponentialSector, Fin.prod_univ_succ, fastTreeIncident, Fin.cons_zero, Fin.cons_succ,
    Fin.tail, hRoot]
  field_simp [hCount, hFactorial]

private theorem fastTreeLift_coherent {c : Constants} {H : Hilbert} {S : Sectors H}
    {V : FastTreeVertex} {cut : ShearCut} {D : RareGapCut} {j : ℕ} {β : ℂ} {B : Op H}
    (h : V.Realizes S c cut D j β B) (m : ℕ) (a : realFrameSpace) :
    S.wave (m+2) (datedGapBlock S m B (S.expVec (configuration a))) =ᵐ[volume]
      ((Real.sqrt ((m+2).choose 2 : ℝ) : ℂ) * (Real.sqrt (m+1 : ℝ) : ℂ) * β) •
        symmetrize (fastTreeSplit (V.kernel c cut D j) (exponentialSector (configuration a) (m+1))) := by
  let f := configuration a
  let v := S.expVec f
  let u := V.row c cut D j (exponentialSector f 1)
  let g := exponentialSector f m
  have hRow : S.wave 2 (B (orderedPower S 1 a)) =ᵐ[volume] β • symmetrize u := by
    have hInput := S.exponential (config_valid a) 1
    have hRel : V.row c cut D j (S.wave 1 v) =ᵐ[volume] u := by
      have hIncident : ∀ᵐ k : Shell 2 ∂volume,
          S.wave 1 v (fastTreeIncident (m := 0) k) =
            exponentialSector f 1 (fastTreeIncident (m := 0) k) :=
        (fastTreeIncident_quasi 0).ae hInput
      filter_upwards [hIncident] with k hk
      have he : fastTreeIncident (m := 0) k = fun _ => k 0 + k 1 := by
        funext i
        have hi : i = 0 := by omega
        rw [hi]
        rfl
      rw [he] at hk
      funext i
      simp only [u, FastTreeVertex.row, hk]
    exact (h v).trans ((symmetrize_ae_congr hRel).const_smul β)
  have hSpec : S.wave m (orderedPower S m a) =ᵐ[volume] g :=
    (orderedCount_wave_same S m v).trans (S.exponential (config_valid a) m)
  have hProd : addSlot (S.wave 2 (B (orderedPower S 1 a))) (S.wave m (orderedPower S m a)) =ᵐ[volume]
      addSlot (β • symmetrize u) g := by
    have hAppend := (fieldJoinAppend_preserving 2 m).symm (fieldJoinAppend 2 m)
    filter_upwards [(Measure.quasiMeasurePreserving_fst.comp hAppend.quasiMeasurePreserving).ae hRow,
      (Measure.quasiMeasurePreserving_snd.comp hAppend.quasiMeasurePreserving).ae hSpec] with k h₀ h₁
    change S.wave 2 (B (orderedPower S 1 a)) (k ∘ Fin.castAdd m) =
      (β • symmetrize u) (k ∘ Fin.castAdd m) at h₀
    change S.wave m (orderedPower S m a) (k ∘ Fin.natAdd 2) = g (k ∘ Fin.natAdd 2) at h₁
    funext i
    simp only [addSlot, ← Function.comp_def, h₀, h₁]
  have hBlock : datedGapBlock S m B v =
      (orderedSplit S 2 m).adjoint (orderedPure (B (orderedPower S 1 a)) (orderedPower S m a)) := by
    simp only [v, f, datedGapBlock, orderedBlock, ContinuousLinearMap.comp_apply, orderedSplit_exp,
      orderedTensorMap_pure, ContinuousLinearMap.id_apply]
  have hWave := (orderedSplit_adjoint_wave S 2 m (B (orderedPower S 1 a)) (orderedPower S m a)).trans
    ((symmetrize_ae_congr hProd).const_smul (Real.sqrt ((2+m).choose 2 : ℝ)))
  rw [← hBlock, fastTreeLift_active_average, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul] at hWave
  have hOut := fastTreeLift_cast_wave S (Nat.add_comm 2 m) hWave
  dsimp only [u, g] at hOut
  rw [fastTreeLift_cast_symm, fastTreeLift_exponential] at hOut
  have hScale (z : ℂ) (w : Sector (m+2)) :
      symmetrize (z • w) = z • symmetrize w := (fastTreeLift_symmLinear (m+2)).map_smul z w
  rw [hScale, smul_smul, mul_right_comm _ β,
    show (2+m).choose 2 = (m+2).choose 2 from congrArg (fun k => k.choose 2) (Nat.add_comm 2 m)] at hOut
  exact hOut

/-- A realized active row lifts to every spectator occupation with the
Bose factor of the ordered split and the square root of the incident count. -/
theorem FastTreeVertex.Realizes.up {c : Constants} {x : Realized c} {S : Sectors x.H}
    {V : FastTreeVertex} {cut : ShearCut} {D : RareGapCut} {j : ℕ} {β : ℂ} {B : Op x.H}
    (h : V.Realizes S c cut D j β B) (hF : x.F = S.fock c.hbar) (m : ℕ) (v : x.H.E) :
    S.wave (m+2) (datedGapBlock S m B v) =ᵐ[volume]
      ((Real.sqrt ((m+2).choose 2 : ℝ) : ℂ) * (Real.sqrt (m+1 : ℝ) : ℂ) * β) •
        symmetrize (fastTreeSplit (V.kernel c cut D j) (S.wave (m+1) v)) := by
  let K := V.kernel c cut D j
  let ζ := (Real.sqrt ((m+2).choose 2 : ℝ) : ℂ) * (Real.sqrt (m+1 : ℝ) : ℂ) * β
  let F := ζ • (fastTreeLift_symmLinear (m+2)).comp (fastTreeLift_splitLinear K m)
  have hF' (u : ℕ → Sector (m+1)) (w : Sector (m+1))
      (hu : ∀ᵐ k ∂volume, Tendsto (fun j => u j k) atTop (𝓝 (w k))) :
      ∀ᵐ k ∂volume, Tendsto (fun j => F (u j) k) atTop (𝓝 (F w k)) := by
    filter_upwards [fastTreeLift_symmetrize_tendsto (fastTreeLift_split_tendsto K m hu)] with k hk
    apply tendsto_pi_nhds.mpr
    intro i
    exact tendsto_const_nhds.mul (tendsto_pi_nhds.mp hk i)
  apply fastTreeLift_wave_ext S hF (datedGapBlock S m B) F hF' (v := v)
  intro a
  exact (fastTreeLift_coherent h m a).trans
    (fastTreeLift_ae_eq F hF' (S.exponential (config_valid a) (m+1)).symm)

end QG.Scalar.Scattering
