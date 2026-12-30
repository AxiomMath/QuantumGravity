import QG.Scalar.Scattering.Shifts.LateSpatialInput
import QG.Scalar.Scattering.Shifts.LateSpatialPhase
import QG.Scalar.Scattering.Shifts.LateSpatialCancel

/-! A smooth relative spatial row either transports the grouped phase
or is small uniformly on the outgoing box. Both bounds precede any
integration in the spectators or any choice of a physical date. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {c : Constants} {m l n : ℕ} {t E D L B η : ℝ}

/-- One output spin at a fixed spectator spin. -/
def LateManyImage (c : Constants) (t E ε D L : ℝ) (g : Shell n × Shell l → ℂ) : Prop :=
  (∀ k, g k ≠ 0 → ‖Fin.append k.2 k.1‖ ≤ 1 ∧ (freeTotal c.hbar (Fin.append k.2 k.1)).1 ≤ E) ∧
    ((∀ k, ‖g k‖ ≤ ε) ∨
      ∃ ρ : SignedPhasePartition (l+n), FieldMany ρ ∧ ∃ f : Shell n × Shell l → ℂ,
        (∀ k, g k = signedPhaseFactor c ρ t (Fin.append k.2 k.1) * f k) ∧
        (∀ k, ‖f k‖ ≤ D) ∧ ∀ k k', ‖f k - f k'‖ ≤ L*‖k-k'‖)

private theorem late_spatial_product (m l n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ {K : Shell l → Shell (m+1) → ℂ} {D L B E : ℝ},
      0 ≤ B → 0 ≤ L → 0 ≤ D → LateSpatialBound K B →
      ∀ {f : Sector (m+1+n)}, LateManyProfile c E D L f → ∀ i,
        let F := lateSpatialProduct K (fun p => f p i)
        (∀ k y, ‖F k y‖ ≤ B*D) ∧
          ∀ k k' y y', ‖F k y - F k' y'‖ ≤ C*B*(D+L) * max ‖k-k'‖ ‖y-y'‖ := by
  obtain ⟨C,hC,h⟩ := late_spatial_input_lip m l n
  refine ⟨C,hC,?_⟩
  intro K D L B E hB hL hD hK f hf i F
  constructor
  · intro k y
    change ‖K k.2 (lateSpatialPoint k.2 y) * f (lateSpatialInput k y) i‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hK.size _ _ (lateSpatialPoint_sum _ _)) (hf.size _ _) (norm_nonneg _) hB
  intro k k' y y'
  obtain ⟨ha,hb⟩ := h k k' y y'
  let M := C * max ‖k-k'‖ ‖y-y'‖
  have h₁ := (hK.lip _ _ _ _ (lateSpatialPoint_sum k.2 y) (lateSpatialPoint_sum k'.2 y')).trans
    (mul_le_mul_of_nonneg_left ha hB)
  have h₂ := (hf.lip _ _ i).trans (mul_le_mul_of_nonneg_left hb hL)
  let P := K k.2 (lateSpatialPoint k.2 y)
  let Q := K k'.2 (lateSpatialPoint k'.2 y')
  let a := f (lateSpatialInput k y) i
  let b := f (lateSpatialInput k' y') i
  have hc : 0 ≤ C := zero_le_one.trans hC
  change ‖P*a - Q*b‖ ≤ _
  rw [show P*a-Q*b = (P-Q)*a+Q*(a-b) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul h₁ (hf.size _ i) (norm_nonneg _)
    (show 0 ≤ B*M by unfold M; positivity)) (mul_le_mul
    (hK.size _ _ (lateSpatialPoint_sum _ _)) h₂ (norm_nonneg _) hB)).trans_eq (by ring)

private theorem late_spatial_integral_bound {F : Shell m → ℂ} {A : ℝ}
    (hs : ∀ y, 1 < ‖y‖ → F y = 0) (hf : ∀ y, ‖F y‖ ≤ A) :
    ‖∫ y, F y‖ ≤ (volume : Measure (Shell m)).real (Metric.closedBall 0 1)*A := by
  let U := Metric.closedBall (0 : Shell m) 1
  have hz : ∀ᵐ y ∂volume, y ∉ U → F y = 0 :=
    .of_forall fun y hy => hs y (lt_of_not_ge fun h => hy (mem_closedBall_zero_iff.mpr h))
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hz]
  have hi : IntegrableOn (fun _ => A) U volume := integrableOn_const measure_closedBall_lt_top.ne
  exact (norm_integral_le_of_norm_le hi (.of_forall hf)).trans_eq (by
    rw [setIntegral_const,smul_eq_mul])

private theorem late_spatial_integral_lip {A : ℝ} (ha : 0 ≤ A)
    {F : (Shell n × Shell l) → Shell m → ℂ}
    (hs : ∀ k y, 1 < ‖y‖ → F k y = 0)
    (hf : ∀ k k' y y', ‖F k y - F k' y'‖ ≤ A * max ‖k-k'‖ ‖y-y'‖) :
    ∀ k k', ‖(∫ y, F k y) - ∫ y, F k' y‖ ≤
      (volume : Measure (Shell m)).real (Metric.closedBall 0 1)*A * ‖k-k'‖ := by
  have hi (k) : Integrable (F k) volume := by
    have hLip : LipschitzWith ⟨A,ha⟩ (F k) := LipschitzWith.of_dist_le_mul fun y y' => by
      rw [dist_eq_norm,dist_eq_norm]
      change ‖F k y - F k y'‖ ≤ A * ‖y-y'‖
      simpa only [sub_self,norm_zero,max_eq_right (norm_nonneg _)] using hf k k y y'
    exact hLip.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall 0 1) fun y hy =>
        hs k y (lt_of_not_ge fun h => hy (mem_closedBall_zero_iff.mpr h)))
  intro k k'
  rw [← integral_sub (hi k) (hi k'),mul_assoc]
  apply late_spatial_integral_bound
  · intro y hy
    rw [hs _ _ hy,hs _ _ hy,sub_self]
  · intro y
    simpa only [sub_self,norm_zero,max_eq_left (norm_nonneg _)] using hf k k' y y

set_option maxHeartbeats 950000 in
/-- There is no Lipschitz loss involving the date on the transported
branch. On the other branch the derivative need only pay a translation
of size 1/(|t|η²) in one of the free legs. -/
theorem late_spatial_row (c : Constants) {m l : ℕ} (hm : 0 < m) (hl : 0 < l) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {K : Shell (l+1) → Shell (m+1) → ℂ} {t E D L B η : ℝ},
      0 ≤ B → 0 ≤ D → 0 ≤ L → 2*E ≤ c.hbar → η ∈ Ioc (0 : ℝ) 1 → 1 ≤ |t| *η^6 →
      L ≤ D*(|t| *η^3) → LateSpatialBound K B →
      ∀ {f : Sector (m+1+n)}, LateManyProfile c E D L f → ∀ i,
      ∀ {π : SignedPhasePartition (m+1+n)}, FieldMany π →
        LateManyImage c t (2*E) (C*B*D*η) (C*B*D) (C*B*(D+L))
          (lateSpatialRow K (fun p => signedPhaseFactor c π t p * f p i)) := by
  obtain ⟨A,hA,hp⟩ := late_spatial_product (c:=c) m (l+1) n
  obtain ⟨J,hJ,hc⟩ := late_spatial_cancel m
  let V := (volume : Measure (Shell m)).real (Metric.closedBall 0 1)
  let C := max (V*A) (J*(2*A))
  have hA₀ := zero_le_one.trans hA
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hC : V*A ≤ C := le_max_left _ _
  have hC₀ := (mul_nonneg hV hA₀).trans hC
  refine ⟨C,hC₀,?_⟩
  intro K t E D L B η hB hD hL hE hη ht hL' hK f hf i π hπ
  let F := lateSpatialProduct K (fun p => f p i)
  let G (k : Shell n × Shell (l+1)) y := signedPhaseFactor c π t (lateSpatialInput k y)
  let U := lateSpatialRow K (fun p => signedPhaseFactor c π t p * f p i)
  change LateManyImage c t (2*E) (C*B*D*η) (C*B*D) (C*B*(D+L)) U
  have he (k) : U k = ∫ y, G k y * F k y := by
    exact integral_congr_ae (.of_forall fun y => mul_left_comm _ _ _)
  obtain ⟨hsize,hlip⟩ := hp hB hL hD hK hf i
  have hs (k y) (hy : 1 < ‖y‖) : F k y = 0 := by
    by_contra h
    exact hy.not_ge (late_spatial_support hK hf hE i k y h).1
  constructor
  · intro k hk
    obtain ⟨y,hy⟩ : ∃ y, F k y ≠ 0 := by
      by_contra! hh
      exact hk (by rw [he]; simp only [hh,mul_zero,integral_zero])
    exact (late_spatial_support hK hf hE i k y hy).2.2
  rcases late_spatial_phase c hm hl hπ with ⟨ρ,hρ,hg⟩ | ⟨j,hg⟩
  · refine Or.inr ⟨ρ,hρ,fun k => ∫ y, F k y,?_,?_,?_⟩
    · intro k
      rw [he,← integral_const_mul]
      apply integral_congr_ae
      exact .of_forall fun y => congrArg (· * F k y)
        (hg _ _ _ (lateSpatialPoint_sum k.2 y) t)
    · intro k
      refine (late_spatial_integral_bound (hs k) (hsize k)).trans ?_
      rw [← mul_assoc]
      gcongr
      exact (le_mul_of_one_le_right hV hA).trans hC
    intro k k'
    refine (late_spatial_integral_lip (by positivity : 0 ≤ A*B*(D+L)) hs hlip k k').trans ?_
    rw [← mul_assoc,← mul_assoc]
    gcongr
  left
  intro k
  rw [he]
  have htime : 1 ≤ |t| *η^3 := ht.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hη.1.le hη.2 (by decide : 3 ≤ 6)) (abs_nonneg _))
  have hsum : D+L ≤ 2*D*(|t| *η^3) :=
    (add_le_add (le_mul_of_one_le_right hD htime) hL').trans_eq (by ring)
  let R := 2*A*B*D
  have hG : Measurable (G k) := by
    refine (signedPhaseFactor_measurable _ _ _).comp ?_
    exact (fin_append_volume_preserving (V := Space3) (m+1) n).measurable.comp
      (((trialWaveVectorChart m).measurable.comp (measurable_const.prodMk measurable_id)).prodMk
        measurable_const)
  have hprice : A*B*(D+L) ≤ R*(|t| *η^3) :=
    (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ A*B)).trans_eq (by unfold R; ring)
  have hR : 0 ≤ R := by unfold R; positivity
  refine (hc hη ht hR (by positivity) hprice j (G k) (F k) hG
    (fun _ => signedPhaseFactor_norm _ _ _ _) ?_ ?_ (hs k) ?_).trans ?_
  · intro y
    apply (hsize k y).trans
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hB (by linarith : 1 ≤ 2*A)) hD
  · intro y y'
    simpa only [sub_self,norm_zero,max_eq_right (norm_nonneg _)] using hlip k k y y'
  · intro y
    obtain ⟨q,d,hq⟩ := hg (∑ i, k.2 i) k.1 y
    exact ⟨q,d,fun w => ⟨fun hw => (hq w).1.trans
      (late_spatial_support hK hf hE i k _ hw).2.1,(hq w).2 t⟩⟩
  · unfold R
    rw [← mul_assoc J,← mul_assoc J]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show J*(2*A) ≤ C from le_max_right _ _) hB) hD) hη.1.le

end QG.Scalar.Scattering
