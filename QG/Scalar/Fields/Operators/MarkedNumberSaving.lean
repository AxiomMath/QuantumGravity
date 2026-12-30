import QG.Boson.GraphCore
import QG.Spectral.Powers

/-! Inverse occupation weights on a moved column with a one-leg frequency
bound. A normalized centered energy moment pays the unlikely region where
the energy is below half its classical centre. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert}

/-- The two observables are read on the same ordinary symmetric sectors. -/
def markedEnergyOccupation (h : ℝ) : ShellObservable (ℝ × ℝ) where
  value n k := ((freeTotal h k).1, n)
  measurable n := (measurable_fst.comp ((ShellObservable.charge h).measurable n)).prodMk measurable_const
  perm n σ k := congrArg (fun q : Four => (q.1,(n : ℝ))) ((ShellObservable.charge h).perm n σ k)

private theorem markedEnergyOccupation_cut_support (S : Sectors H) {h b : ℝ}
    (hh : 0 ≤ h) {v : H.E}
    (hv : ∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, b < h * ‖k i‖) → S.wave n v k = 0) :
    ∀ᵐ q ∂((markedEnergyOccupation h).spectral S).law v, 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 ≤ b*q.2 := by
  let A := markedEnergyOccupation h
  let D : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 ≤ b*q.2}
  have hD : MeasurableSet D := (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_fst (measurable_const.mul measurable_snd)))
  have hP : (A.spectral S).P Dᶜ v = 0 := by
    apply S.ext
    intro n
    have hz : S.wave n 0 =ᵐ[volume] 0 := by simpa using S.wave_smul n (0 : ℂ) v
    filter_upwards [A.spectral_event S Dᶜ hD.compl n v, hv n, hz] with k hk hvk hz'
    rw [hk,hz']
    by_cases hi : A.value n k ∈ Dᶜ
    · rw [ite_eq_left hi]
      apply hvk
      by_contra! hc
      apply hi
      change 0 ≤ (freeTotal h k).1 ∧ 0 ≤ (n : ℝ) ∧ (freeTotal h k).1 ≤ b * n
      rw [freeTotal_time]
      refine ⟨Finset.sum_nonneg (fun _ _ => by positivity), Nat.cast_nonneg _, ?_⟩
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using
        (Finset.sum_le_sum (fun i _ => hc i) : ∑ i : Fin n, h * ‖k i‖ ≤ ∑ _ : Fin n, b)
    · exact ite_eq_right hi
  let := (A.spectral S).finite v
  have hm : ((A.spectral S).law v).real Dᶜ = 0 := by
    rw [(A.spectral S).mass _ _ hD.compl, hP, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  change D ∈ ae ((A.spectral S).law v)
  simpa only [compl_compl] using compl_mem_ae_iff.mpr ((measureReal_eq_zero_iff (by finiteness)).mp hm)

/-- The joint multiplier whose output is `(1+E)^m (1+N)^(-j)`. -/
def markedNumberSavingSymbol (m j : ℕ) (q : ℝ × ℝ) : ℂ :=
  (((1 + q.1) ^ m / (1 + q.2) ^ j : ℝ) : ℂ)

/-- The centered multiplier includes the coherent energy radius. -/
def markedCenteredEnergySymbol (M : ℝ) (p : ℕ) (q : ℝ × ℝ) : ℂ :=
  (((1 + (q.1 - M) ^ 2 / (1 + M)) ^ p : ℝ) : ℂ)

private theorem marked_number_scalar {e n b M : ℝ}
    (he : 0 ≤ e) (hn : 0 ≤ n) (hM : 0 ≤ M) (hSupport : e ≤ b*n)
    (m p j : ℕ) (hj : m + p ≤ j) :
    (1+M)^p * ((1+e)^m / (1+n)^j) ≤
      (max 1 b)^m * (max 4 (2 * max 1 b))^p * (1+(e-M)^2/(1+M))^p := by
  let K := max 1 b
  let Z := 1+(e-M)^2/(1+M)
  let D := max 4 (2*K)
  have hK : 1 ≤ K := le_max_left _ _
  have hZ : 1 ≤ Z := le_add_of_nonneg_right (by positivity)
  have hD : 4 ≤ D := le_max_left _ _
  have hbase : 1+e ≤ K * (1+n) := by
    have hb := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) b) hn
    linarith
  have hmain : 1+M ≤ D * ((1+n) * Z) := by
    by_cases h : M ≤ 2*e
    · have h₂ : 1+M ≤ (2*K)*(1+n) := by linarith
      have h₃ : (2*K)*(1+n) ≤ D*(1+n) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      exact h₂.trans (h₃.trans (by
        rw [← mul_assoc]
        exact le_mul_of_one_le_right (by positivity) hZ))
    · have hLow : 1+M ≤ 4*Z := by
        have hmc : M / 2 ≤ M-e := by linarith
        have hs := pow_le_pow_left₀ (by positivity : 0 ≤ M/2) hmc 2
        have heq : (M-e)^2 = (e-M)^2 := by ring
        rw [heq] at hs
        dsimp [Z]
        apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+M)
        calc
          (1+M)*(1+M) ≤ 4*(1+M) + 4*(e-M)^2 := by nlinarith
          _ = 4*(1+(e-M)^2/(1+M))*(1+M) := by
            field_simp
      exact hLow.trans ((mul_le_mul_of_nonneg_right hD (by positivity)).trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (by linarith)) (by positivity)))
  have hProd : (1+e)^m * (1+M)^p ≤ K^m * D^p * Z^p * (1+n)^(m+p) := by
    calc
      _ ≤ (K*(1+n))^m * (D*((1+n)*Z))^p :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hbase _) (pow_le_pow_left₀ (by positivity) hmain _)
          (by positivity) (by positivity)
      _ = _ := by rw [pow_add]; simp only [mul_pow]; ring
  have hnPow : (1+n)^(m+p) ≤ (1+n)^j := pow_le_pow_right₀ (by linarith) hj
  change (1+M)^p * ((1+e)^m / (1+n)^j) ≤ K^m * D^p * Z^p
  rw [← mul_div_assoc, mul_comm ((1+M)^p)]
  apply (div_le_iff₀ (by positivity : 0 < (1+n)^j)).mpr
  exact hProd.trans (mul_le_mul_of_nonneg_left hnPow (by positivity))

/-- The number-saving estimate in the maximal joint spectral graph. The
hypothesis is the actual Lebesgue sector support of the reached vector, with
no restriction on total occupation. The constant is independent of the
centre `M`, cutoff rank and particle number. -/
theorem marked_number_saving (S : Sectors H) {h b M : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M)
    (m p j : ℕ) (hj : m + p ≤ j) {v z : H.E}
    (hCut : ∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, b < h * ‖k i‖) → S.wave n v k = 0)
    (hz : Graph (((markedEnergyOccupation h).spectral S).mult (markedCenteredEnergySymbol M p)) v z) :
    ∃ w, Graph (((markedEnergyOccupation h).spectral S).mult (markedNumberSavingSymbol m j)) v w ∧
      (1+M)^p * ‖w‖ ≤
        (max 1 b)^m * (max 4 (2 * max 1 b))^p * ‖z‖ := by
  let E := (markedEnergyOccupation h).spectral S
  let C := (max 1 b)^m * (max 4 (2 * max 1 b))^p
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hscale : 0 < (1+M)^p := by positivity
  have hf : Measurable (markedNumberSavingSymbol m j) := by
    unfold markedNumberSavingSymbol
    fun_prop
  have hg : Measurable (markedCenteredEnergySymbol M p) := by
    unfold markedCenteredEnergySymbol
    fun_prop
  have hDom : ∀ᵐ q ∂E.law v,
      ‖markedNumberSavingSymbol m j q‖ ≤ C/(1+M)^p * ‖markedCenteredEnergySymbol M p q‖ := by
    filter_upwards [markedEnergyOccupation_cut_support S hh hCut] with q hq
    obtain ⟨h₁,h₂,h₃⟩ := hq
    rw [markedNumberSavingSymbol, markedCenteredEnergySymbol, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (1+q.1)^m / (1+q.2)^j),
      Real.norm_of_nonneg (by positivity : 0 ≤ (1+(q.1-M)^2/(1+M))^p)]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hscale).mpr
    rw [mul_comm _ ((1+M)^p)]
    exact marked_number_scalar h₁ h₂ hM h₃ m p j hj
  obtain ⟨w, hw, hn⟩ := graphOfDomination hf hg hz (div_nonneg hC hscale.le) hDom
  refine ⟨w,hw,?_⟩
  exact (mul_le_mul_of_nonneg_left hn hscale.le).trans_eq (by change (1+M)^p * (C / (1+M)^p * ‖z‖) = C * ‖z‖; field_simp)

end QG.Scalar.Fields
