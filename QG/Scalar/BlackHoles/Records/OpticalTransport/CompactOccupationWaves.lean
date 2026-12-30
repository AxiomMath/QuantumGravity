import QG.Canonical.BlackHoles.CompactModes
import QG.Boson.Coherent

/-! Ordinary pure waves extracted from the coherent law of the same
compact occupation frame, including the installed vacuum spectator. -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal Classical

namespace QG.Scalar.Records

open ScalarModel Boson Recognition
open QG.Canonical.CompactModes

variable {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]
variable {δ : ℝ} {C : Control x δ} {axis : ι → Amp} {U : Algebra x.H}
variable {F : Columns x.H (ι → ℕ)}

def axisOccupation (i : ι) (n : ℕ) : ι → ℕ := Pi.single i n

omit [Fintype ι] in
private theorem axisOccupation_injective (i : ι) :
    Function.Injective (axisOccupation i) := fun _ _ h => by
  simpa only [axisOccupation, Pi.single_eq_same] using congrFun h i

private theorem occupationCoefficient_axis (i : ι) (z : ℂ) (n : ℕ) :
    (∏ j : ι, ((Pi.single i z : ι → ℂ) j) ^ axisOccupation i n j /
      (Real.sqrt ((axisOccupation i n j).factorial) : ℂ)) = z ^ n / Real.sqrt n.factorial := by
  rw [Finset.prod_eq_single i]
  · simp only [axisOccupation, Pi.single_eq_same]
  · intro j _ hj
    simp [axisOccupation, Pi.single_eq_of_ne hj]
  · simp

private theorem occupationCoefficient_axis_zero (i : ι) (z : ℂ) {a : ι → ℕ}
    (ha : a ∉ Set.range (axisOccupation i)) :
    (∏ j : ι, ((Pi.single i z : ι → ℂ) j) ^ a j / (Real.sqrt ((a j).factorial) : ℂ)) = 0 := by
  have he : ∃ j, j ≠ i ∧ a j ≠ 0 := by
    by_contra! hn
    apply ha
    refine ⟨a i, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      simp [axisOccupation]
    · rw [axisOccupation, Pi.single_eq_of_ne hj, hn j hj]
  obtain ⟨j, hj, ha⟩ := he
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Pi.single_eq_of_ne hj, zero_pow ha])

private theorem installed_coherent_axis (I : Installed C axis U F) (v₀ : F.rem.E)
    (hv₀ : F.V 0 v₀ = C.put x.F.o) (i : ι) (z : ℂ) :
    HasSum (fun n => (z ^ n / (Real.sqrt n.factorial : ℂ)) •
      C.put.symm (F.V (axisOccupation i n) v₀)) (x.F.expVec (z • axis i)) := by
  have hf : Amplitude (axis i) := (I.orthogonal i i).1
  have hz : Amplitude (z • axis i) := amplitude_smul z hf
  have hsum : (∑ j : ι, (Pi.single i z : ι → ℂ) j • axis j) = z • axis i := by
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_smul]
    · simp
  have hsq : (∑ j : ι, ‖(Pi.single i z : ι → ℂ) j‖^2) = ‖z‖^2 := by
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have hpair : pairAmp (z • axis i) (z • axis i) = (‖z‖ ^ 2 : ℝ) := by
    rw [pair_smul_left, pair_smul_right, (I.orthogonal i i).2, ite_eq_left rfl, mul_one]
    simpa only [Complex.ofReal_pow] using Complex.conj_mul' z
  have hzero : pairAmp (z • axis i) 0 = 0 := by simp [pairAmp]
  have hs := I.coherent (Pi.single i z) v₀
  dsimp only at hs
  rw [hsum, hsq, hv₀, LinearIsometryEquiv.symm_apply_apply, Fock.o,
    x.F.ordinary _ _ hz zero_amplitude, hzero, sub_zero, add_zero, hpair,
    ← Complex.coe_smul, Complex.ofReal_exp, smul_smul, ← Complex.exp_add] at hs
  have he : ((‖z‖ ^ 2 / 2 : ℝ) : ℂ) + -((‖z‖ ^ 2 : ℝ) : ℂ) / 2 = 0 := by
    push_cast
    ring
  rw [he, Complex.exp_zero, one_smul] at hs
  have hres := ((axisOccupation_injective i).hasSum_iff
    (fun a h => by rw [occupationCoefficient_axis_zero i z h, zero_smul])).mpr hs
  exact hres.congr_fun fun n => by rw [Function.comp_apply, occupationCoefficient_axis]

private theorem installed_axis_pair (I : Installed C axis U F) (v₀ : F.rem.E)
    (hv₀ : F.V 0 v₀ = C.put x.F.o) (i : ι) (w : x.H.E) (n : ℕ) :
    ⟪w,C.put.symm (F.V (axisOccupation i n) v₀)⟫_ℂ =
      sectorInner (x.F.wave n w) (productSector (fun _ : Fin n => axis i)) := by
  let a := fun n => (Real.sqrt n.factorial : ℂ)⁻¹ *
    ⟪w,C.put.symm (F.V (axisOccupation i n) v₀)⟫_ℂ
  let b := fun n => sectorInner (x.F.wave n w) (exponentialSector (axis i) n)
  have hA (z : ℂ) : HasSum (fun n => a n * z ^ n) ⟪w,x.F.expVec (z • axis i)⟫_ℂ := by
    have hi := (innerSL ℂ w).hasSum (installed_coherent_axis I v₀ hv₀ i z)
    refine hi.congr_fun fun n => ?_
    simp only [innerSL_apply_apply, inner_smul_right, a, div_eq_mul_inv]
    ring
  have hB (z : ℂ) : HasSum (fun n => b n * z ^ n) ⟪w,x.F.expVec (z • axis i)⟫_ℂ := by
    refine (x.F.inner w _).congr_fun fun n => ?_
    rw [sectorInner_congr EventuallyEq.rfl (x.F.exponential _ (amplitude_smul z (I.orthogonal i i).1) n),
      exponential_scale, sector_smul_right, mul_comm]
  have hzero (z : ℂ) : HasSum (fun n => (a n - b n) * z ^ n) 0 := by
    simpa only [sub_self, sub_mul] using (hA z).sub (hB z)
  have he : a n = b n := sub_eq_zero.mp (power_coeff_zero hzero n)
  change a n = sectorInner (x.F.wave n w) (exponentialSector (axis i) n) at he
  rw [exponential_factor, sector_smul_right] at he
  exact mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))) he

/-- A single occupied axis on the installed vacuum spectator has the exact
ordinary sector wave after removing the compact conjugation. -/
theorem compactOccupation_axis_wave (I : Installed C axis U F) (v₀ : F.rem.E)
    (hv₀ : F.V 0 v₀ = C.put x.F.o) (i : ι) (n : ℕ) :
    let v := C.put.symm (F.V (axisOccupation i n) v₀)
    (∀ m, m ≠ n → x.F.wave m v =ᵐ[volume] 0) ∧
      x.F.wave n v =ᵐ[volume] productSector (fun _ : Fin n => axis i) := by
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  let p := productSector (fun _ : Fin n => axis i)
  have hp : SymmetricSector p :=
    ⟨product_mem (fun _ => (I.orthogonal i i).1), fun σ => ae_of_all _ (fun k j =>
      Equiv.prod_comp σ (fun r => axis i (k r) (j r))), product_screen (fun _ => (I.orthogonal i i).1)⟩
  let target (m : ℕ) : Sector m := if h : n = m then h ▸ p else 0
  have ht (m : ℕ) : SymmetricSector (target m) := by
    by_cases hm : n = m
    · subst m
      simpa only [target,dite_eq_left rfl] using hp
    · simp only [target, dite_eq_right hm]
      exact ⟨fun _ => MemLp.zero', fun _ => ae_of_all _ (fun _ _ => rfl),
        ae_of_all _ (fun k _ j => screen_zero (k j))⟩
  have hs : Summable (fun m => (sectorInner (target m) (target m)).re) := by
    apply summable_of_ne_finset_zero (s := {n})
    intro m hm
    have hm' : n ≠ m := fun hm' => hm (Finset.mem_singleton.mpr hm'.symm)
    simp [target, hm', sectorInner]
  obtain ⟨v, hv⟩ := S.full target ht hs
  have hv₁ : x.F.wave n v =ᵐ[volume] p := by simpa only [target, dite_eq_left rfl] using hv n
  have hz (m : ℕ) (hm : m ≠ n) : x.F.wave m v =ᵐ[volume] 0 := by
    simpa only [target, dite_eq_right hm.symm] using hv m
  have he : C.put.symm (F.V (axisOccupation i n) v₀) = v := by
    apply ext_inner_left ℂ
    intro w
    rw [installed_axis_pair I v₀ hv₀ i w n, ← (x.F.inner w v).tsum_eq,
      tsum_eq_single n, sectorInner_congr EventuallyEq.rfl hv₁]
    intro m hm
    rw [sectorInner_congr EventuallyEq.rfl (hz m hm)]
    simp [sectorInner]
  dsimp only
  rw [he]
  exact ⟨hz,hv₁⟩

/-- The full graph weight of an ordinary pure occupation, with the
original particle number projection at every integer. -/
theorem compactOccupation_numberGraph {v : x.H.E} {n : ℕ}
    (hv : ∀ m, m ≠ n → x.F.wave m v =ᵐ[volume] 0) :
    numberGraph x v (Real.sqrt ((1 + (n : ℝ))^3) * ‖v‖) := by
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hp (m : ℕ) : x.F.number.P {(m : ℝ)} v = if m = n then v else 0 := by
    apply S.ext
    intro l
    change x.F.wave l (x.F.number.P {(m : ℝ)} v) =ᵐ[volume]
      x.F.wave l (if m = n then v else 0)
    have hcount := x.F.count {(m : ℝ)} (measurableSet_singleton _) l v
    by_cases hm : m = n
    · subst m
      rw [ite_eq_left rfl]
      by_cases hl : l = n
      · subst l
        filter_upwards [hcount] with k hc
        simpa only [Set.mem_singleton_iff, eq_self, ite_true] using hc
      · filter_upwards [hcount, hv l hl] with k hc hz
        simp only [hc, hz, Pi.zero_apply, ite_self]
    · rw [ite_eq_right hm]
      have hzero : x.F.wave l 0 =ᵐ[volume] 0 := by
        have hn (m : ℕ) : SymmetricSector (0 : Sector m) :=
          ⟨fun _ => MemLp.zero', fun _ => ae_of_all _ (fun _ _ => rfl),
            ae_of_all _ (fun k _ j => screen_zero (k j))⟩
        obtain ⟨z, hz⟩ := S.full (fun m => (0 : Sector m)) hn
          (by simp [sectorInner])
        have he := S.zero_of_wave z hz
        exact he ▸ hz l
      by_cases hl : l = m
      · subst l
        filter_upwards [hcount, hzero, hv m hm] with k hc hz hw
        simp only [hc, hz, hw, Pi.zero_apply, ite_self]
      · have hcast : (l : ℝ) ≠ (m : ℝ) := by exact_mod_cast hl
        filter_upwards [hcount, hzero] with k hc hz
        rw [hc, hz]
        simp only [Set.mem_singleton_iff, ite_eq_right hcast, Pi.zero_apply]
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have he (m : ℕ) :
      (1 + (m : ℝ)) ^ 3 * ‖x.F.number.P {(m : ℝ)} v‖ ^ 2 =
        if m = n then (1 + (n : ℝ)) ^ 3 * ‖v‖ ^ 2 else 0 := by
    rw [hp]
    by_cases hm : m = n
    · simp [hm]
    · simp [hm]
  simp_rw [he]
  exact hasSum_ite_eq _ _

/-- The ordinary wave reconstructed from the installed pure column lies
within the explicit full number-graph cost of that same column. -/
theorem compactOccupation_axis_unplaced_bound (I : Installed C axis U F) (v₀ : F.rem.E)
    (hv₀ : F.V 0 v₀ = C.put x.F.o) (i : ι) (n : ℕ) :
    let v := C.put.symm (F.V (axisOccupation i n) v₀)
    ‖F.V (axisOccupation i n) v₀ - x.J v‖ ≤
      δ * (Real.sqrt ((1 + (n : ℝ))^3) * ‖v₀‖) := by
  let v := C.put.symm (F.V (axisOccupation i n) v₀)
  have h := (compactOccupation_axis_wave I v₀ hv₀ i n).1
  have hclose := (C.close v _ (compactOccupation_numberGraph h)).1
  have hE : x.J (C.V v) = F.V (axisOccupation i n) v₀ :=
    C.put.apply_symm_apply _
  change ‖F.V (axisOccupation i n) v₀ - x.J v‖ ≤ _
  rw [← hE, ← x.J.map_sub, x.J.norm_map]
  simpa only [v, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map] using hclose

end QG.Scalar.Records
