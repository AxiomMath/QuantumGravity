import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicNumberNormalization
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicCutoffOscillation
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicCutoffAssembly

/-! Relative number commutators on the exact adjacent Fock sectors. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private countNumberSector countNumberSector_adjoint from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

private theorem wickVertexDyadic_numberDegree (s : Finset ℕ) (n : ℕ) :
    (s.filter fun m => m+1 = n ∨ n+1 = m).card ≤ 2 := by
  apply (Finset.card_le_card (t := ({n-1,n+1} : Finset ℕ)) ?_).trans
    ((Finset.card_insert_le _ _).trans (by simp))
  intro m hm
  have h := (Finset.mem_filter.mp hm).2
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

set_option maxHeartbeats 800000 in
/-- One shell retains both normalized number weights, with relative
price independent of the total occupation and both cutoff heights. -/
theorem wickVertexDyadic_numberRelative_shell {H : Hilbert} (S : Sectors H)
    {ħ r ℓ D : ℝ} (hħ : 0 < ħ) (hr : 0 < r) (hℓ : 1 ≤ ℓ)
    (T : Op H) {δ : ℝ} (hδ : 0 ≤ δ)
    (hT : ∀ x y : H.E, ‖⟪x,T y⟫_ℂ‖ ≤ δ *
      (‖wickVertexDyadic_clippedCountWeight S ħ r ℓ D x‖ *
        ‖wickVertexDyadic_clippedCountWeight S ħ r ℓ D y‖))
    (hBand : ∀ m n : ℕ, ¬(m+1=n ∨ n+1=m) →
      (countNumberSector S m).comp (T.comp (countNumberSector S n)) = 0)
    {p L : ℝ} (hp : 0 ≤ p) (hL : 0 < L) (q : ℕ) (hq : p ≤ (q : ℝ))
    (x y : H.E) :
    let F := (S.fock ħ).number.bounded (fun z => wickVertexDyadic_homogeneousCut p L (1+|z|))
    let Y := wickVertexDyadic_numberWeight S r ℓ
    ‖⟪x,F (T y) - T (F y)⟫_ℂ‖ ≤
      (8 * δ * (q : ℝ) * ℓ * 2^q) * (‖Y x‖ * ‖Y (F y)‖) := by
  intro F Y
  let N := (S.fock ħ).number
  let P := countNumberSector S
  let B := wickVertexDyadic_clippedCountWeight S ħ r ℓ D
  let f (z : ℝ) := min (z^p) L
  let g (z : ℝ) : ℂ := (f (1+|z|) : ℝ)
  let i (z : ℝ) : ℂ := (((f (1+|z|))⁻¹ : ℝ) : ℂ)
  let R := N.bounded i
  let edge (m n : ℕ) := m+1=n ∨ n+1=m
  let C := 4 * δ * (q : ℝ) * ℓ * 2^q
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hC : 0 ≤ C := by unfold C; positivity
  have hMono : MonotoneOn f (Ici 0) := fun _ ha _ _ hab =>
    min_le_min (Real.rpow_le_rpow ha hab hp) le_rfl
  have hPos (z : ℝ) (hz : 0 < z) : 0 < f z :=
    lt_min (Real.rpow_pos_of_pos hz _) hL
  have hf : Measurable fun z : ℝ => f (1+|z|) :=
    ((Real.continuous_rpow_const hp).comp (continuous_const.add continuous_abs)).min
      continuous_const |>.measurable
  have hg : IsBoundedBorel g := by
    refine ⟨Complex.continuous_ofReal.measurable.comp hf, L, fun z => ?_⟩
    simp only [g]
    rw [Complex.norm_real, Real.norm_of_nonneg (hPos _ (by positivity)).le]
    exact min_le_right _ _
  have hi : IsBoundedBorel i := by
    refine ⟨Complex.continuous_ofReal.measurable.comp hf.inv, (f 1)⁻¹, fun z => ?_⟩
    have hP : 0 < f (1+|z|) := hPos _ (by positivity)
    simp only [i]
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hP.le)]
    exact inv_anti₀ (hPos 1 one_pos)
      (min_le_min (Real.rpow_le_rpow zero_le_one (le_add_of_nonneg_right (abs_nonneg z)) hp) le_rfl)
  have hG : star g = g := by ext z; exact Complex.conj_ofReal _
  have hF : F = N.bounded g := by
    change N.bounded (fun z => wickVertexDyadic_homogeneousCut p L (1+|z|)) = N.bounded g
    apply congrArg N.bounded
    funext z
    simp only [wickVertexDyadic_homogeneousCut, g, f, abs_of_nonneg (by positivity : 0 ≤ 1+|z|)]
  have hInv (v : H.E) : R (F v) = v := by
    rw [hF, show R = N.bounded i from rfl, boundedMul N hi hg,
      show i*g = 1 by
        ext z
        change (↑((f (1+|z|))⁻¹) : ℂ) * ↑(f (1+|z|)) = 1
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hPos _ (by positivity)).ne', Complex.ofReal_one],
      boundedOne]
  have hNP (m : ℕ) : P m = N.P {(m : ℝ)} := rfl
  have hProj (m : ℕ) (v : H.E) : N.P {(m : ℝ)} (P m v) = P m v := by
    have heq := N.inter ({(m : ℝ)} : Set ℝ) {(m : ℝ)}
      (measurableSet_singleton _) (measurableSet_singleton _)
    rw [inter_self] at heq
    exact (DFunLike.congr_fun heq v).symm
  have hComB {g' : ℝ → ℂ} (hg' : IsBoundedBorel g') (v : H.E) :
      B (N.bounded g' v) = N.bounded g' (B v) := by
    let E := (S.fock ħ).energy
    let A := relativeEntry_countBandNumber (wickVertexDyadic_annulus r ℓ)
      (wickVertexDyadic_annulus_measurable _ _)
    let w := wickVertexDyadic_annularWeightSymbol (D/(ħ/(24*r*ℓ)))
    change (A.spectral S).bounded w (E.P (Iic D) (N.bounded g' v)) =
      N.bounded g' ((A.spectral S).bounded w (E.P (Iic D) v))
    have hCom : N.bounded g' (E.bounded (ind (Iic D)) v) =
        E.bounded (ind (Iic D)) (N.bounded g' v) :=
      wickVertexDyadic_energyShell_commute S ħ ShellObservable.number hg' (indBB measurableSet_Iic) v
    rw [← boundedInd E measurableSet_Iic, ← hCom]
    exact DFunLike.congr_fun (wickVertexDyadic_shellMultipliers_commute S A
      ShellObservable.number (wickVertexDyadic_annularWeightSymbol_borel _) hg').eq _
  have hComY (m : ℕ) (v : H.E) : Y (P m v) = P m (Y v) := by
    rw [hNP, ← boundedInd N (measurableSet_singleton _)]
    exact DFunLike.congr_fun (wickVertexDyadic_shellMultipliers_commute S
      (wickVertexDyadic_countAndCharge r ℓ {
        value := fun n _ => 1+(n : ℝ)
        measurable := fun _ => measurable_const
        perm := fun _ _ _ => rfl }) ShellObservable.number
      (wickVertexDyadic_overlapSymbol_borel _) (indBB (measurableSet_singleton _))).eq v
  have hBessel (s : Finset ℕ) (v : H.E) : ∑ n ∈ s, ‖Y (P n v)‖^2 ≤ ‖Y v‖^2 := by
    simp only [hComY]
    simp only [hNP, ← boundedInd N (measurableSet_singleton _)]
    rw [← one_mul (‖Y v‖^2)]
    apply wickVertexDyadic_fockBessel S s (fun _ => ShellObservable.number)
      (fun n => indBB (measurableSet_singleton (n : ℝ))) _ (Y v)
    intro m k
    change (∑ n ∈ s, ‖ind ({(n : ℝ)} : Set ℝ) (m : ℝ)‖^2) ≤ 1
    by_cases hm : m ∈ s
    · rw [Finset.sum_eq_single_of_mem m hm]
      · simp [ind]
      · intro n _ hn
        have hx : (m : ℝ) ∉ ({(n : ℝ)} : Set ℝ) := fun h =>
          hn (Nat.cast_injective (Set.mem_singleton_iff.mp h)).symm
        simp [ind, hx]
    · rw [Finset.sum_eq_zero]
      · norm_num
      · intro n hn
        have hx : (m : ℝ) ∉ ({(n : ℝ)} : Set ℝ) := fun h =>
          hm (Nat.cast_injective (Set.mem_singleton_iff.mp h) ▸ hn)
        simp [ind, hx]
  let Z := F.comp (T.comp R) - T
  have hLocal (m n : ℕ) (hmn : edge m n) (u v : H.E) :
      ‖⟪P m u,Z (P n v)⟫_ℂ‖ ≤ C * (‖Y (P m u)‖ * ‖Y (P n v)‖) := by
    let a : ℝ := 1+min (m : ℝ) (n : ℝ)
    let b : ℝ := 1+max (m : ℝ) (n : ℝ)
    have ha : 1 ≤ a := le_add_of_nonneg_right (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have ha₀ : 0 < a := zero_lt_one.trans_le ha
    have hab : a ≤ b := add_le_add (le_refl _) ((min_le_left _ _).trans (le_max_left _ _))
    have hb : b = a+1 := by
      rcases hmn with hm | hn
      · have hh : (n : ℝ) = (m : ℝ)+1 := by exact_mod_cast hm.symm
        simp only [a,b, min_eq_left (show (m : ℝ) ≤ n by linarith), max_eq_right (show (m : ℝ) ≤ n by linarith)]
        linarith
      · have hh : (m : ℝ) = (n : ℝ)+1 := by exact_mod_cast hn.symm
        simp only [a,b, min_eq_right (show (n : ℝ) ≤ m by linarith), max_eq_left (show (n : ℝ) ≤ m by linarith)]
        linarith
    have hLft : 1+(m : ℝ) ∈ Icc a b :=
      ⟨add_le_add (le_refl _) (min_le_left _ _), add_le_add (le_refl _) (le_max_left _ _)⟩
    have hRgt : 1+(n : ℝ) ∈ Icc a b :=
      ⟨add_le_add (le_refl _) (min_le_right _ _), add_le_add (le_refl _) (le_max_right _ _)⟩
    have hRatio : b/a ≤ 2 := (div_le_iff₀ ha₀).mpr (by linarith)
    let η := (q : ℝ) * ((b-a)/a) * (b/a)^q
    have hη : 0 ≤ η := by dsimp [η]; positivity [sub_nonneg.mpr hab]
    have hOsc (z : ℝ) (hz : z ∈ Icc a b) :=
      wickVertexDyadic_oscillation_bounds
        (fun _ hs _ ht h => hMono (ha₀.le.trans hs.1) (ha₀.le.trans ht.1) h)
        hz (hPos a ha₀) (wickVertexDyadic_capRatio hp ha₀ hab hL q hq)
    have h₁ (z : ℝ) (hz : z ∈ ({(m : ℝ)} : Set ℝ)) : ‖g z - (f a : ℂ)‖ ≤ f a * η := by
      rw [Set.mem_singleton_iff.mp hz]
      simpa only [g, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] using (hOsc _ hLft).1
    have h₂ (z : ℝ) (hz : z ∈ ({(n : ℝ)} : Set ℝ)) : ‖(f a : ℂ) * i z - 1‖ ≤ η := by
      rw [Set.mem_singleton_iff.mp hz]
      simpa only [i, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using (hOsc _ hRgt).2.1
    have h₃ (z : ℝ) (hz : z ∈ ({(n : ℝ)} : Set ℝ)) : ‖i z‖ ≤ (f a)⁻¹ := by
      rw [Set.mem_singleton_iff.mp hz]
      simpa only [i, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), Complex.norm_real] using (hOsc _ hRgt).2.2
    have hBase := wickVertexDyadic_relativeSpectralBlock N T B (measurableSet_singleton _)
      (measurableSet_singleton _) hg hi hG hδ hη (hPos a ha₀) (fun hg' v => hComB hg' v)
      hT h₁ h₂ h₃ (P m u) (P n v) (hProj m u) (hProj n v)
    rw [← hF] at hBase
    have hNorm (j : ℕ) (w : H.E) (hj : 1+(j : ℝ) ≤ b) :
        ‖B (P j w)‖ ≤ Real.sqrt (ℓ*b) * ‖Y (P j w)‖ :=
      (wickVertexDyadic_numberWeight_on_sector S hħ hr hℓ j w).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hj hℓ₀.le)) (norm_nonneg _))
    have hProd := mul_le_mul (hNorm m u hLft.2) (hNorm n v hRgt.2) (norm_nonneg _) (by positivity)
    refine hBase.trans ((mul_le_mul_of_nonneg_left hProd (by positivity)).trans ?_)
    rw [show (Real.sqrt (ℓ*b) * ‖Y (P m u)‖) * (Real.sqrt (ℓ*b) * ‖Y (P n v)‖) =
      (Real.sqrt (ℓ*b))^2 * (‖Y (P m u)‖ * ‖Y (P n v)‖) by ring,
      Real.sq_sqrt (by positivity [ha₀.trans_le hab]), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hId : 2 * δ * η * (ℓ*b) = (2*δ*(q : ℝ)*ℓ) * (b/a)^(q+1) := by
      rw [pow_succ]
      dsimp [η]
      rw [show b-a = 1 by linarith]
      ring
    rw [hId]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (ha₀.trans_le hab).le ha₀.le)
      hRatio (q+1)) (by positivity)).trans_eq ?_
    rw [pow_succ]
    dsimp [C]
    ring
  have hZero (m n : ℕ) (hmn : ¬edge m n) (u v : H.E) : ⟪P m u,Z (P n v)⟫_ℂ = 0 := by
    have hZ (a b : H.E) : ⟪P m a,T (P n b)⟫_ℂ = 0 := by
      unfold P
      rw [← countNumberSector_adjoint S m, ContinuousLinearMap.adjoint_inner_left]
      have he := DFunLike.congr_fun (hBand m n hmn) b
      change countNumberSector S m (T (countNumberSector S n b)) = 0 at he
      rw [he, inner_zero_right]
    change ⟪P m u,F (T (R (P n v))) - T (P n v)⟫_ℂ = 0
    have hAdj : F.adjoint = F := by rw [hF, boundedAdj N hg, hG]
    rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left, hAdj,
      hF, hNP, hNP,
      ← wickVertexDyadic_event_multiplier N (measurableSet_singleton _) hg,
      ← wickVertexDyadic_event_multiplier N (measurableSet_singleton _) hi]
    exact sub_eq_zero.mpr ((hZ _ _).trans (hZ _ _).symm)
  have hSum (s : Finset ℕ) (u v : H.E) :
      ‖⟪∑ j ∈ s, P j u, Z (∑ j ∈ s, P j v)⟫_ℂ‖ ≤
        ((2 : ℝ)*C) * (‖Y u‖ * ‖Y v‖) := by
    rw [sum_inner]
    simp_rw [map_sum, inner_sum]
    refine (wickVertexDyadic_bandedSum s s edge 2 ?_ ?_
      (fun m n => ⟪P m u,Z (P n v)⟫_ℂ) (fun m => ‖Y (P m u)‖) (fun n => ‖Y (P n v)‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hC
      (fun m _ n _ hmn => hZero m n hmn u v) (fun m _ n _ hmn => hLocal m n hmn u v)).trans ?_
    · intro m _
      have h := wickVertexDyadic_numberDegree s m
      simpa only [edge, or_comm] using h
    · intro n _
      convert wickVertexDyadic_numberDegree s n using 1
      rw [Finset.filter_congr_decidable]
    · have hu := Real.sqrt_le_sqrt (hBessel s u)
      have hv := Real.sqrt_le_sqrt (hBessel s v)
      rw [Real.sqrt_sq (norm_nonneg _)] at hu hv
      exact mul_le_mul_of_nonneg_left (mul_le_mul hu hv (Real.sqrt_nonneg _) (by positivity))
        (by positivity)
  have hLim (u v : H.E) : ‖⟪u,Z v⟫_ℂ‖ ≤ ((2 : ℝ)*C) * (‖Y u‖ * ‖Y v‖) := by
    apply le_of_tendsto (((wickVertexDyadic_numberSector_sum S u).tendsto_sum_nat.inner
      ((Z.continuous.tendsto v).comp (wickVertexDyadic_numberSector_sum S v).tendsto_sum_nat)).norm)
    exact Eventually.of_forall fun M => hSum (Finset.range M) u v
  have h := hLim x (F y)
  change ‖⟪x,F (T (R (F y))) - T (F y)⟫_ℂ‖ ≤ _ at h
  rw [hInv] at h
  exact h.trans_eq (by dsimp [C]; ring)

end QG.Scalar.Fields
