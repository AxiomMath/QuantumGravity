import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateJetMass
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePositionRemoval

/-! Sum each mixed-degree term on its disjoint position blocks. -/

noncomputable section

open QG.ScalarModel
open scoped ENNReal

namespace QG.Scalar.Laboratory

open private coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private moment_mono from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePositionRemoval
open private jetCount_le_indexCount from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCubicWordExpansion

variable {n r : ℕ}

private theorem relabel_eq (J : OneDateCubicJet r) (a b : Fin r → Fin n)
    (h : ∀ i ∈ J.indices, a i = b i) : J.relabel a = J.relabel b := by
  cases J with
  | first i =>
    have hi := h i (by simp [OneDateCubicJet.indices])
    simp [OneDateCubicJet.relabel, hi]
  | second i j =>
    have hi := h i (by simp [OneDateCubicJet.indices])
    have hj := h j (by simp [OneDateCubicJet.indices])
    simp [OneDateCubicJet.relabel, hi, hj]
  | third i j k =>
    have hi := h i (by simp [OneDateCubicJet.indices])
    have hj := h j (by simp [OneDateCubicJet.indices])
    have hk := h k (by simp [OneDateCubicJet.indices])
    simp [OneDateCubicJet.relabel, hi, hj, hk]

/-- A uniform squared price for each block, including the number-order loss. -/
def oneDateJetBlockBound (r : ℕ) (t : ℝ) (K : ℝ≥0∞) : ℝ≥0∞ :=
  max 1 (ENNReal.ofReal ((6 * (3 : ℝ)^r)^2) * (ENNReal.ofReal ((6*t)^2) * K))

private theorem blockSum (B : CoordinateCubic n) (t : ℝ) (s : ℕ)
    (Js : List (OneDateCubicJet r)) (is : List (Fin r)) (a : Fin r → Fin n)
    (W : Fin r → Fin n → ℝ≥0∞) (v : Fin n → ℝ≥0∞) (K : ℝ≥0∞)
    (hv : ∀ i, 1 ≤ v i) (hW : ∀ p i, W p i ≤ v i) (hK : oneDateCubicTensorSq B v ≤ K)
    (hn : (Js.flatMap OneDateCubicJet.indices ++ is).Nodup)
    (hs : s + Js.length ≤ r) (F : (Fin r → Fin n) → ℝ≥0∞) (hF : OneDateDependsOn is F) :
    oneDateWordSum W (Js.flatMap OneDateCubicJet.indices ++ is) a
      (fun b => ENNReal.ofReal ((oneDateMixedJetPrice B t s (Js.map (OneDateCubicJet.relabel b)))^2) *
        F b) ≤ (oneDateJetBlockBound r t K)^Js.length * oneDateWordSum W is a F := by
  induction Js generalizing s with
  | nil => simp [oneDateMixedJetPrice]
  | cons J Js ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.nodup_append'] at hn
    let js := Js.flatMap OneDateCubicJet.indices ++ is
    let fj := fun b : Fin r → Fin n => ENNReal.ofReal (((J.relabel b).price B t)^2)
    let fs := fun b : Fin r → Fin n =>
      ENNReal.ofReal ((oneDateMixedJetPrice B t (s+1) (Js.map (OneDateCubicJet.relabel b)))^2) * F b
    have hf : OneDateDependsOn js fs := by
      intro x y h
      have hJ : Js.map (OneDateCubicJet.relabel x) = Js.map (OneDateCubicJet.relabel y) :=
        List.map_congr_left (fun J hJ => relabel_eq J x y
          (fun i hi => h i (List.mem_append_left _ (List.mem_flatMap.mpr ⟨J, hJ, hi⟩))))
      simp only [fs, hJ, hF x y (fun i hi => h i (List.mem_append_right _ hi))]
    have hRelabel (b : Fin r → Fin n) :
        ENNReal.ofReal
          ((oneDateMixedJetPrice B t s ((J :: Js).map (OneDateCubicJet.relabel b)))^2) * F b =
          ENNReal.ofReal ((6 * (3 : ℝ)^s)^2) * (fj b * fs b) := by
      simp only [List.map_cons, oneDateMixedJetPrice, mul_pow, ENNReal.ofReal_mul (sq_nonneg _), fj, fs, mul_assoc]
    simp_rw [hRelabel]
    simp only [List.flatMap_cons, List.append_assoc, List.length_cons]
    rw [oneDateWordSum_mul, oneDateWordSum_split W J.indices js a fj fs hn.2.2
      (oneDateJet_depends B t J) hf, ← mul_assoc, pow_succ' (oneDateJetBlockBound r t K) Js.length,
      mul_assoc (oneDateJetBlockBound r t K)]
    have hs' : s + 1 + Js.length ≤ r := by
      simp only [List.length_cons] at hs
      omega
    have hpow : (3 : ℝ)^s ≤ 3^r := pow_le_pow_right₀ (by norm_num) (by omega)
    have hprice : ENNReal.ofReal ((6 * (3 : ℝ)^s)^2) ≤ ENNReal.ofReal ((6 * (3 : ℝ)^r)^2) :=
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hpow (by norm_num)) _)
    exact mul_le_mul' (le_max_of_le_right (mul_le_mul' hprice
      ((oneDateJet_sum_le B t J hn.1 a W v hv hW).trans (mul_le_mul' le_rfl hK))))
      (ih (s+1) (List.nodup_append'.mpr hn.2.1) hs')

/-- Each product term from a word of length at most r has a dimension-
independent bound at input moment 2(m+r). The same argument covers both
phase signs, and no extra weight is put on the remaining input slots. -/
theorem oneDateCubicTerm_sum_le (B : CoordinateCubic n) (hB : CubicSymmetric B) (t : ℝ)
    (m : ℕ) (hm : 0 < m) (w : Fin n → ℝ) (hw : ∀ i, 1 ≤ w i)
    (mark : Option (Fin r)) (is : List (Fin r)) (a : Fin r → Fin n)
    (hi : is.Nodup) (hl : is.length ≤ r) (T : OneDateCubicTerm r) (hT : T ∈ oneDateCubicWordTerms is)
    (f : SchwartzMap (Coord n) ℂ) (K : ℝ≥0∞)
    (hK : oneDateCubicTensorSq B (fun i => ENNReal.ofReal (((w i)^m)^2)) ≤ K) :
    oneDateWordSum (fun p i => ENNReal.ofReal ((oneDateSlotWeight mark w m p i)^2)) is a (fun b =>
      ENNReal.ofReal (‖coordL2 ((T.relabel b).apply B t f)‖^2)) ≤
      (oneDateJetBlockBound r t K)^r *
        oneDateSchwartzOccupationMass (fun v => (1 + ∑ i, w i * (v i : ℝ))^(2*(m+r))) f := by
  let js := T.jets.flatMap OneDateCubicJet.indices
  let rs := T.removals.reverse
  let W := fun p i => ENNReal.ofReal ((oneDateSlotWeight mark w m p i)^2)
  let F := fun b => ENNReal.ofReal
    (‖coordL2 (oneDateSchwartzNumberPower T.jets.length (oneDateRemoveAssigned rs b f))‖^2)
  have hF : OneDateDependsOn rs F := fun x y h => by
    dsimp only [F]
    rw [oneDateRemoveAssigned_depends rs x y f h]
  have hP : (js ++ rs).Perm is :=
    (T.removals.reverse_perm.append_left js).trans (oneDateCubicWordTerms_indices is T hT)
  have hn := hP.nodup_iff.mpr hi
  have hLen : T.jets.length + rs.length ≤ r := by
    have h := hP.length_eq
    rw [List.length_append] at h
    have hJ : T.jets.length ≤ js.length := jetCount_le_indexCount _
    omega
  rw [← oneDateWordSum_perm W hP hn]
  calc
    _ ≤ oneDateWordSum W (js ++ rs) a (fun b =>
        ENNReal.ofReal ((oneDateMixedJetPrice B t 0
          (T.jets.map (OneDateCubicJet.relabel b)))^2) * F b) := by
      apply oneDateWordSum_mono
      intro b
      have hh := oneDateCubicJetProduct_power B hB t 0
        (T.jets.map (OneDateCubicJet.relabel b)) (oneDateRemoveAssigned rs b f)
      simp only [oneDateSchwartzNumberPower, zero_add, List.length_map] at hh
      have hf : oneDateRemoveAssigned rs b f = (T.relabel b).removals.foldr coordinateLowerSchwartz f := by
        simp [rs, oneDateRemoveAssigned, OneDateCubicTerm.relabel, List.map_reverse, List.foldl_reverse]
      dsimp only [F]
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
      apply ENNReal.ofReal_le_ofReal
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [hf] at hh ⊢
      exact hh
    _ ≤ (oneDateJetBlockBound r t K)^T.jets.length * oneDateWordSum W rs a F :=
      blockSum B t 0 T.jets rs a W _ K
        (fun i => by exact_mod_cast (ENNReal.ofReal_le_ofReal
          (show (1 : ℝ) ≤ ((w i)^m)^2 from one_le_pow₀ (one_le_pow₀ (hw i)))))
        (oneDateSlotWeight_sq_le mark w hw m) hK hn (by omega) F hF
    _ ≤ _ := by
      apply mul_le_mul'
      · exact pow_le_pow_right₀ (le_max_left _ _) (by omega)
      · exact (oneDateWordSum_remove_le mark w hw m hm rs
          (List.nodup_append'.mp hn).2.1 a T.jets.length f).trans
          (moment_mono w hw f (by omega))

end QG.Scalar.Laboratory
