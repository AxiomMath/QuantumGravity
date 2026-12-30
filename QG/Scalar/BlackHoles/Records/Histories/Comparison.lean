import QG.Scalar.BlackHoles.Records.Histories.GuideRead
import QG.Scalar.BlackHoles.Records.Histories.LoadedPaths

/-! A finite isometry into the joint radiation and residual-level system.
All paths retain the same old isometry and use the same phase offset. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness
open Canonical.BodyLaunch Canonical.GuideOffset

variable {H K Y : Hilbert}

def innerIso (f : H.E → K.E) (hf : ∀ v w, ⟪f v,f w⟫_ℂ = ⟪v,w⟫_ℂ) : Iso H K :=
  let T : H.E →ₗ[ℂ] K.E :=
    { toFun := f
      map_add' := fun x y => by
        apply sub_eq_zero.mp
        apply (inner_self_eq_zero (𝕜 := ℂ)).mp
        simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,hf]
        ring
      map_smul' := fun c x => by
        rw [RingHom.id_apply]
        apply sub_eq_zero.mp
        apply (inner_self_eq_zero (𝕜 := ℂ)).mp
        simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,hf]
        ring }
  T.isometryOfInner hf

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape}
variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {A : Canonical.BH.Occupation B} {h : R ≥ A.first} {ε δ : ℝ}

abbrev Residual (d : Mesh) (R : ℝ) (s₀ : ℕ) :=
  Fin (s₀+1) × Fin (D d R s₀)

def residualKet (d : Mesh) (R : ℝ) (s₀ s j : ℕ) : (Register (Residual d R s₀)).E :=
  if hs : s ≤ s₀ then
    if hj : j < D d R s₀ then ket (⟨s,Nat.lt_succ_of_le hs⟩,⟨j,hj⟩) else 0
  else 0

theorem residualKet_inner (hR : 0 < R) (s : ℕ) (hs : s ≤ s₀) (j : ℕ) (hj : j < D d R s)
    (u : ℕ) (hu : u ≤ s₀) (k : ℕ) (hk : k < D d R u) :
    ⟪residualKet d R s₀ s j, residualKet d R s₀ u k⟫_ℂ =
      if (s,j) = (u,k) then 1 else 0 := by
  simp only [residualKet,dite_eq_left hs,dite_eq_left hu,
    dite_eq_left (hj.trans_le (dimension_mono d hR hs)),
    dite_eq_left (hk.trans_le (dimension_mono d hR hu))]
  rw [ket_inner]
  simp only [Prod.mk.injEq,Fin.mk.injEq]

variable (a : Canonical.BH.Driven.Load A i h d s₀ ε δ)
variable (D₀ : Receiver t L P) (old : Iso (Dits a.old) (OldRegister D₀))
variable (W : Window D₀ ε) (z : Draw t)
variable (S : Split P.H (Register (Residual d R s₀)) Y)

def pathColumn (ρ : ℝ) (π : Path t) (j : ℕ) (l : Fin a.old) : Y.E :=
  S.pair (offsetGuide D₀ old W ρ π (ket l)) (residualKet d R s₀ (endLevel t π) j)

theorem pathColumn_inner (hR : 0 < R) (ρ : ℝ) (π τ : Path t)
    (j k : ℕ) (hj : j < D d R (endLevel t π)) (hk : k < D d R (endLevel t τ))
    (l m : Fin a.old) :
    ⟪pathColumn a D₀ old W S ρ π j l,pathColumn a D₀ old W S ρ τ k m⟫_ℂ =
      if π = τ then if j = k then if l = m then 1 else 0 else 0 else 0 := by
  rw [pathColumn,pathColumn,S.inner,offsetGuide_orthogonal]
  by_cases he : π = τ
  · subst τ
    have hs : endLevel t π ≤ s₀ := Nat.sub_le _ _
    rw [ite_eq_left rfl,ite_eq_left rfl,ket_inner,residualKet_inner hR _ hs j hj _ hs k hk]
    simp only [Prod.mk.injEq,eq_self,true_and,mul_ite,mul_zero,mul_one]
    split_ifs <;> rfl
  · simp [he]

def coherentOutput (ρ : ℝ) (v : Letters.E) : Y.E :=
  ∑ π : Path t, ∑ j ∈ Finset.range (D d R (endLevel t π)), ∑ l : Fin a.old,
    a.amplitudes t z v l π j ρ • pathColumn a D₀ old W S ρ π j l

theorem pathColumn_read (hR : 0 < R) (ρ : ℝ) (v : Letters.E)
    (π : Path t) (j : ℕ) (hj : j < D d R (endLevel t π)) (l : Fin a.old) :
    ⟪pathColumn a D₀ old W S ρ π j l,coherentOutput a D₀ old W z S ρ v⟫_ℂ =
      a.amplitudes t z v l π j ρ := by
  simp only [coherentOutput,inner_sum,inner_smul_right]
  rw [Finset.sum_eq_single π]
  · rw [Finset.sum_eq_single j]
    · simp only [pathColumn_inner a D₀ old W S hR ρ π π j j hj hj,ite_true,eq_self,
        mul_ite,mul_zero,mul_one,Finset.sum_ite_eq,Finset.mem_univ]
    · intro k hk hne
      exact Finset.sum_eq_zero fun m _ => by
        rw [pathColumn_inner a D₀ old W S hR ρ π π j k hj (Finset.mem_range.mp hk),
          ite_eq_left rfl,ite_eq_right hne.symm,mul_zero]
    · exact fun h => (h (Finset.mem_range.mpr hj)).elim
  · intro τ _ hne
    refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun m _ => ?_
    rw [pathColumn_inner a D₀ old W S hR ρ π τ j k hj (Finset.mem_range.mp hk),
      ite_eq_right hne.symm,mul_zero]
  · simp

theorem coherentOutput_inner (hR : 0 < R) (ρ : ℝ) (v w : Letters.E) :
    ⟪coherentOutput a D₀ old W z S ρ v,coherentOutput a D₀ old W z S ρ w⟫_ℂ =
      ⟪v,w⟫_ℂ := by
  conv_lhs => lhs; unfold coherentOutput
  rw [← loadedPair_sum t a hR z w v ρ,sum_inner]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [sum_inner]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_left,pathColumn_read a D₀ old W z S hR ρ w π j (Finset.mem_range.mp hj),mul_comm]

def comparison (z : Draw t) : Canonical.BH.Driven.GuideComparison a D₀ z :=
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  let U := registerSplit (Equiv.refl (P.String × Residual d R s₀))
  { K := Register (Residual d R s₀)
    Y := Register (P.String × Residual d R s₀)
    divide := U
    env := residualKet d R s₀
    leftOver := residualKet_inner hR
    oldInput := old
    guide := guideFromOld D₀ old
    oldCoefficients := guideFromOld_coeff D₀ old
    old := guideFromOld_old D₀ old
    counts := fun π v b hb => by rw [guideFromOld_coeff,ite_eq_right hb]
    offsetGuide := offsetGuide D₀ old W
    offsetColumns := offsetGuide_columns D₀ old W
    transfer := fun ρ => innerIso _ (coherentOutput_inner a D₀ old W z U hR ρ)
    coherent := fun _ _ => rfl }

end QG.Scalar.Records
