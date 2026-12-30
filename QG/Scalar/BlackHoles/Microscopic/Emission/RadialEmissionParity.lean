import QG.Scalar.BlackHoles.Microscopic.Emission.RadialEmissionBank
import QG.Scalar.BlackHoles.Microscopic.Emission.RadialFrameCuts
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingPhysicalInsert

/-! Supply the actual Cartesian coefficient map for a full recoil
source and join its two scalar parities on the radial vacancy bank. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical
open QG.Canonical.BindingRanges QG.Scalar.Binding
open QG.Scalar.Microscopic.RadialInsertion
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.RadialEmissionBank

open EmissionBanks (Key radius depthPatch price)
open BindingPhysicalSource (SourceAtRadius)
open private frameFamily count cone slot term from QG.Scalar.BlackHoles.Microscopic.Emission.RadialEmissionBank
open private profile_smul_add from QG.Scalar.BlackHoles.Microscopic.Emission.RadialRealBankReads

private theorem extend_sq {ι κ E : Type*} [NormedAddCommGroup E]
    (e : ι ↪ κ) (f : lp (fun _ : ι => E) 2) :
    HasSum (fun k => ‖Function.extend e f 0 k‖ ^ (2 : ℝ))
      (∑' j, ‖f j‖ ^ (2 : ℝ)) := by
  have hf := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp f)
  have hs := (hasSum_extend_zero e.injective).mpr
    ((show Summable (fun j : ι => ‖f j‖ ^ (2 : ℝ)) by simpa only [ENNReal.toReal_ofNat] using hf).hasSum)
  apply hs.congr_fun
  intro k
  by_cases hk : k ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hk
    simp only [e.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk]
    simp

private def extendLp {ι κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : ι ↪ κ) : lp (fun _ : ι => E) 2 →ₗᵢ[ℂ] lp (fun _ : κ => E) 2 where
  toFun f := ⟨Function.extend e f 0, (memℓp_gen_iff (by norm_num)).mpr
    (by simpa only [ENNReal.toReal_ofNat] using (extend_sq e f).summable)⟩
  map_add' f g := by
    ext k
    change Function.extend e (f + g : lp (fun _ : ι => E) 2) 0 k =
      Function.extend e f 0 k + Function.extend e g 0 k
    by_cases hk : k ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hk
      simp only [e.injective.extend_apply, lp.coeFn_add, Pi.add_apply]
    · simp only [Function.extend_apply' _ _ _ hk, Pi.zero_apply, add_zero]
  map_smul' a f := by
    ext k
    change Function.extend e (a • f : lp (fun _ : ι => E) 2) 0 k =
      a • Function.extend e f 0 k
    by_cases hk : k ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hk
      simp only [e.injective.extend_apply, lp.coeFn_smul, Pi.smul_apply]
    · simp only [Function.extend_apply' _ _ _ hk, Pi.zero_apply, smul_zero]
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat]
    change (∑' k, ‖Function.extend e f 0 k‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      (∑' j, ‖f j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
    rw [(extend_sq e f).tsum_eq]

private def plans (i : Key) (d : ℕ) : BindingPhysicalInsert.PlansAtRadius (radius i) where
  plan even := { EmissionBanks.plan BindingSourceBasis.slot i d false with even := even }
  parity _ := rfl
  radius _ := rfl
  window := rfl
  labels := rfl

variable {c : Constants} (x : Realized c) (i : Key) (d : ℕ)
variable (Q : SourceAtRadius (x := x) (radius i))

private abbrev sourcePiece (even : Bool) := BindingPhysicalInsert.pieceInputs (plans i d) Q even

private def pieceCoefficients (even : Bool) :
    (Q.parity even).space →ₗᵢ[ℂ] lp (fun _ : ℕ => VacancyMomentumFrameL2 (radius i)) 2 :=
  (extendLp BindingSourceBasis.slot).comp (sourcePiece x i d Q even).coefficients

private def piece (even : Bool) : (Q.parity even).space →ₗᵢ[ℂ] x.H.E :=
  embedding x i d even (sourcePiece x i d Q even).sourceMate (pieceCoefficients x i d Q even)

private theorem piece_sign (even : Bool) (v : (Q.parity even).space) :
    x.θ.boundary.symmetry.sign (piece x i d Q even v) =
      RowSign.eigenvalue even • piece x i d Q even v := by
  let J := (sourcePiece x i d Q even).sourceMate
  let C := pieceCoefficients x i d Q even
  have hs := insertRealFrameSum_hasSum (frameFamily even) c (radius i) (emissionPrice i.1 i.2)
    (count even) (cone i) x (slot i d even) J C v
  have ha := hs.mapL (unitaryOp x.θ.boundary.symmetry.sign)
  have hm := hs.const_smul (RowSign.eigenvalue even)
  apply ha.unique (hm.congr_fun ?_)
  intro k
  symm
  change RowSign.eigenvalue even • term x i d even J C v k =
    x.θ.boundary.symmetry.sign (term x i d even J C v k)
  let U := x.θ.boundary.symmetry
  let a := insertFrame (frameFamily even) (slot i d even k) c (radius i) x
    (count even) (emissionPrice i.1 i.2) (cone i)
  have he : (-1 : ℂ) ^ ((if even then 4 else 3) + 2 : ℕ) = RowSign.eigenvalue even := by
    cases even <;> norm_num [RowSign.eigenvalue]
  have hsign (f : VacancyMomentumFrameL2 (radius i)) :
      U.sign (a f) = RowSign.eigenvalue even • a f :=
    (insertFrame_sign _ _ _ _ _ _ _ x f).trans (congrArg (fun t : ℂ => t • a f) he)
  have hmate : U.sign (U.mate (a (C (J v) k))) =
      RowSign.eigenvalue even • U.mate (a (C (J v) k)) := by
    rw [← RowSign.mate_sign x, hsign]
    let M := RowMate.mateOp U
    change M (RowSign.eigenvalue even • a (C (J v) k)) =
      RowSign.eigenvalue even • M (a (C (J v) k))
    rw [map_smulₛₗ]
    cases even <;> norm_num [RowSign.eigenvalue]
  change RowSign.eigenvalue even • (bindingRealWeight • (a (C v k) + U.mate (a (C (J v) k)))) =
    U.sign (bindingRealWeight • (a (C v k) + U.mate (a (C (J v) k))))
  rw [map_smul, map_add, hsign, hmate, ← smul_add, smul_comm]

/-- Full physical source, including both scalar parities and all
Cartesian fibre multiplicities, in this exact radial vacancy bank. -/
def embedSource : Q.space →ₗᵢ[ℂ] x.H.E :=
  BindingParityInsert.assemble x.θ.boundary.symmetry Q.space Q.sign
    (piece x i d Q) (piece_sign x i d Q)

theorem embedSource_reads (v : Q.space) :
    (depthPatch x i d).reads (embedSource x i d Q v) := by
  let T := x.θ.boundary.symmetry
  let V := depthPatch x i d
  let U := VacancyPatchBanks.readSubspace x V measurableSet_Ico
  let q := BindingParityInsert.coordinate T Q.space Q.sign
  apply (VacancyPatchBanks.mem_readSubspace x V measurableSet_Ico _).mp
  change piece x i d Q false (q false v) + piece x i d Q true (q true v) ∈ U
  refine U.add_mem ?_ ?_
  · exact (VacancyPatchBanks.mem_readSubspace x V measurableSet_Ico _).mpr
      (embedding_reads x i d false _ _ (q false v))
  · exact (VacancyPatchBanks.mem_readSubspace x V measurableSet_Ico _).mpr
      (embedding_reads x i d true _ _ (q true v))

theorem embedSource_radial (v : Q.space) :
    (profiles i).reads x (embedSource x i d Q v) := by
  let T := x.θ.boundary.symmetry
  let q := BindingParityInsert.coordinate T Q.space Q.sign
  have h₀ := embedding_radial x i d false (sourcePiece x i d Q false).sourceMate
    (pieceCoefficients x i d Q false) (q false v)
  have h₁ := embedding_radial x i d true (sourcePiece x i d Q true).sourceMate
    (pieceCoefficients x i d Q true) (q true v)
  change (profiles i).reads x (piece x i d Q false (q false v) + piece x i d Q true (q true v))
  constructor
  · simpa only [one_smul, piece] using profile_smul_add (1 : ℂ) h₀.1 h₁.1
  · simpa only [one_smul, piece] using profile_smul_add (1 : ℂ) h₀.2 h₁.2

end QG.Scalar.Microscopic.RadialEmissionBank
