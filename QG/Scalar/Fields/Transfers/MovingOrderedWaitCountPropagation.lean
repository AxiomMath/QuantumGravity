import QG.Scalar.Fields.Transfers.MovingOrderedWaitCountDuhamel

/-! Count-order induction for a signed wait with mixed graph losses. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering

variable {H : Hilbert}

/-- On the bounded signed time interval, the occupation induction uses
one lower count order and two more free energy powers. -/
def trialCountWaitPrice (F : ℕ → ℝ) (M : ℕ → ℕ → ℝ) (T : ℝ) : ℕ → ℕ → ℝ
  | 0, p => F p
  | m+1, p => F p * (1 + T * M m p * trialCountWaitPrice F M T m (p+2))

/-- Propagation for the full Stone group given the bounded regulator
commutators on its domain and their uniform mixed estimate. The range of
`J p * W m` is the joint order-`(m,p)` graph. -/
theorem trial_signed_count_graph
    (G : BoundedInteraction.Group H) {X : Spectrum H} (hX : Stone X G.U)
    (J W : ℕ → Op H) (hW₀ : W 0 = 1)
    (hJW : ∀ p m, Commute (J p) (W m))
    (hSelf : ∀ p m, IsSelfAdjoint (J p * W m))
    (hDense : ∀ p m, DenseRange (J p * W m))
    (B : ℕ → ℕ → Op H) (C : ℕ → ℕ → H.E → H.E)
    {T : ℝ} (hT : 0 ≤ T) (F : ℕ → ℝ) (M : ℕ → ℕ → ℝ)
    (hF : ∀ p, 0 ≤ F p) (hM : ∀ m p, 0 ≤ M m p)
    (hEnergy : ∀ p t, |t| ≤ T → ∀ z,
      ∃ y, G.U t (J p z) = J p y ∧ ‖y‖ ≤ F p * ‖z‖)
    (hStep : ∀ m r z, ∃ y, (J r * W (m+1)) z = (J r * W m) y ∧ ‖y‖ ≤ ‖z‖)
    (hDom : ∀ m p z, ∃ w, Graph X.operator ((J (p+2*(m+1)) * W (m+1)) z) w)
    (hReg : ∀ m L u w, Graph X.operator u w →
      Graph X.operator (B m L u) (B m L w - C m L u))
    (hCont : ∀ m L u w, Graph X.operator u w → Continuous fun s => C m L (G.U s u))
    (hInitial : ∀ m p L z, ∃ y,
      B m L ((J (p+2*m) * W m) z) = J p y ∧ ‖y‖ ≤ ‖z‖)
    (hLimit : ∀ m v, Tendsto (fun L => W m (B m L v)) atTop (nhds v))
    (hMixed : ∀ m p L z, ∃ y,
      C (m+1) L ((J (p+2) * W m) z) = J p y ∧ ‖y‖ ≤ M m p * ‖z‖) :
    ∀ m p t, |t| ≤ T → ∀ z, ∃ y,
      G.U t ((J (p+2*m) * W m) z) = (J p * W m) y ∧
        ‖y‖ ≤ trialCountWaitPrice F M T m p * ‖z‖ := by
  have hPrice : ∀ m p, 0 ≤ trialCountWaitPrice F M T m p := by
    intro m
    induction m with
    | zero => exact hF
    | succ m ih =>
        intro p
        exact mul_nonneg (hF p) (add_nonneg zero_le_one
          (mul_nonneg (mul_nonneg hT (hM m p)) (ih (p+2))))
  intro m
  induction m with
  | zero =>
      intro p t ht z
      simpa only [trialCountWaitPrice, hW₀, mul_one, mul_zero, add_zero] using hEnergy p t ht z
  | succ m ih =>
      intro p t ht z
      let v := (J (p+2*(m+1)) * W (m+1)) z
      let P := trialCountWaitPrice F M T m (p+2)
      obtain ⟨z₀,hz₀,hzN⟩ := hStep m (p+2*(m+1)) z
      have hz₀' : v = (J (p+2+2*m) * W m) z₀ := by
        rw [show p+2+2*m = p+2*(m+1) by omega]
        exact hz₀
      obtain ⟨v',hv⟩ := hDom m p z
      have htime (s : ℝ) (hs : s ∈ uIcc 0 t) : |s| ≤ T ∧ |t-s| ≤ T := by
        rw [uIcc, mem_Icc] at hs
        rcases le_total 0 t with h | h
        · simp only [min_eq_left h, max_eq_right h] at hs
          rw [abs_of_nonneg hs.1, abs_of_nonneg (sub_nonneg.mpr hs.2)]
          have ht' := (abs_of_nonneg h ▸ ht)
          exact ⟨hs.2.trans ht', by linarith only [ht',hs.1]⟩
        · simp only [min_eq_right h, max_eq_left h] at hs
          rw [abs_of_nonpos hs.2, abs_of_nonpos (sub_nonpos.mpr hs.1)]
          have ht' := (abs_of_nonpos h ▸ ht)
          exact ⟨by linarith only [ht',hs.1],by linarith only [ht',hs.2]⟩
      let K := F p * (M m p * (P * ‖z‖))
      have hK : 0 ≤ K := mul_nonneg (hF p) (mul_nonneg (hM m p)
        (mul_nonneg (hPrice m (p+2)) (norm_nonneg _)))
      apply trial_joint_graph_of_regulator (J p) (W (m+1)) (hJW p (m+1))
        (hSelf p (m+1)) (hDense p (m+1)) (B (m+1)) (hLimit _ _)
        (mul_nonneg (hPrice (m+1) p) (norm_nonneg _))
      apply Eventually.of_forall
      intro L
      obtain ⟨b,hb,hbN⟩ := hInitial (m+1) p L z
      obtain ⟨a,ha,haN⟩ := hEnergy p t ht b
      rw [← hb] at ha
      have hTransport (s : ℝ) (hs : s ∈ uIcc 0 t) : ∃ w,
          G.U (t-s) (Complex.I • C (m+1) L (G.U s v)) = J p w ∧ ‖w‖ ≤ K := by
        obtain ⟨d,hd,hdN⟩ := ih (p+2) s (htime s hs).1 z₀
        obtain ⟨c,hc,hcN⟩ := hMixed m p L d
        obtain ⟨w,hw,hwN⟩ := hEnergy p (t-s) (htime s hs).2 (Complex.I • c)
        refine ⟨w, ?_, ?_⟩
        · rw [hz₀',hd,hc,← map_smul,hw]
        · rw [norm_smul, Complex.norm_I, one_mul] at hwN
          exact hwN.trans (mul_le_mul_of_nonneg_left
            (hcN.trans (mul_le_mul_of_nonneg_left
              (hdN.trans (mul_le_mul_of_nonneg_left hzN (hPrice m (p+2)))) (hM m p))) (hF p))
      obtain ⟨y,hy,hyN⟩ := trial_signed_regulator_graph_bound G hX (B (m+1) L) (C (m+1) L)
        (hReg (m+1) L) hv t (hCont _ _ _ _ hv) (J p)
        (by simpa only [hW₀, mul_one] using hSelf p 0)
        (by simpa only [hW₀, mul_one] using hDense p 0) ha hK hTransport
      refine ⟨y, hy,hyN.trans ?_⟩
      calc
        _ ≤ F p * ‖z‖ + K*T := add_le_add
          (haN.trans (mul_le_mul_of_nonneg_left hbN (hF p)))
          (mul_le_mul_of_nonneg_left ht hK)
        _ = _ := by simp only [trialCountWaitPrice, K, P]; ring

end QG.Scalar.Fields
