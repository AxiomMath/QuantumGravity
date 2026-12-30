import QG.Scalar.Measurements.Survey.Estimation.PilotRefinementFits
import QG.Scalar.Measurements.Survey.Estimation.PilotRiskRates

/-! Chord secants and rank for the actual phase pair on the fitting domain. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations Filter
open QG.ScalarModel.Stations (Record frequency faceSlopes)
open QG.Scalar.Laboratory.PilotChordInverse

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}

private theorem chosenDerivative_lower {A D : Param →L[ℝ] ℝ × ℝ} {s ε : ℝ}
    (hA : ∀ v, s * ‖v‖ ≤ ‖A v‖) (hD : ‖D - A‖ ≤ ε) (v : Param) :
    (s-ε) * ‖v‖ ≤ ‖D v‖ := by
  have hError := ((D-A).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hD (norm_nonneg v))
  change ‖D v - A v‖ ≤ _ at hError
  have hSplit : D v + (A v - D v) = A v := by abel
  have hTriangle := norm_add_le (D v) (A v - D v)
  rw [hSplit, norm_sub_rev (A v) (D v)] at hTriangle
  rw [sub_mul]
  linarith [hA v]

private theorem chosenUndivided_rank {a₀ a₁ : Param → ℝ} {d₀ d₁ k : ℝ}
    {β : Param} (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (hk : 0 < k)
    (hf : DifferentiableAt ℝ (fun y => (a₀ y / d₀, a₁ y / d₁)) β)
    (hLower : ∀ v, k * ‖v‖ ≤ ‖fderiv ℝ (fun y => (a₀ y / d₀, a₁ y / d₁)) β v‖) :
    DifferentiableAt ℝ (fun y => (a₀ y, a₁ y)) β ∧
      (fderiv ℝ (fun y => (a₀ y, a₁ y)) β).ker = ⊥ := by
  let F := fun y => (a₀ y / d₀, a₁ y / d₁)
  let D : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    (d₀ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (d₁ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hUnscale : (fun y => (a₀ y, a₁ y)) = D ∘ F := by
    funext y
    change (a₀ y, a₁ y) = (d₀ * (a₀ y / d₀), d₁ * (a₁ y / d₁))
    apply Prod.ext
    · exact (mul_div_cancel₀ (a₀ y) hd₀.ne').symm
    · exact (mul_div_cancel₀ (a₁ y) hd₁.ne').symm
  have hD : Function.Injective D := by
    intro y z hyz
    exact Prod.ext (mul_left_cancel₀ hd₀.ne' (congrArg Prod.fst hyz))
      (mul_left_cancel₀ hd₁.ne' (congrArg Prod.snd hyz))
  have hDeriv := D.hasFDerivAt.comp β hf.hasFDerivAt
  rw [hUnscale]
  refine ⟨hDeriv.differentiableAt, ?_⟩
  rw [hDeriv.fderiv, LinearMap.ker_eq_bot']
  intro v hv
  change D (fderiv ℝ F β v) = 0 at hv
  have hv₀ : fderiv ℝ F β v = 0 := hD (by simpa only [map_zero] using hv)
  have hb := hLower v
  change k * ‖v‖ ≤ ‖fderiv ℝ F β v‖ at hb
  rw [hv₀, norm_zero] at hb
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hb hk)

private theorem chosenGrazing_divisors {N : ℕ} {L C : ℝ}
    (T : PilotPlan w P N L C) {l : Fin 3} (hl : 0 < l.val) (r : Record) :
    divisor T r (leftArm l) = 1 ∧ divisor T r (rightArm l) = 1 := by
  constructor <;> unfold divisor <;> apply ite_eq_right <;>
    simp only [leftArm, rightArm] <;> omega

/-- The secant constants and cap threshold are fixed before any choice of
plan. The rank statement uses the original undivided phases. -/
theorem pilotChosenSecants {s m V M : ℝ} (hs : 0 < s) (hm : 0 < m)
    (hV : 0 ≤ V) (hM : 0 ≤ M)
    (hl : let A := fderiv ℝ (fun β => faceSlopes (P.D β).g b) P.center
      ∀ v : Param, s * ‖v‖ ≤ ‖A v‖) :
    ∃ C₀ ≥ (1:ℝ), ∃ B ≥ (0:ℝ), ∀ C ≥ C₀, ∀ {N : ℕ}, 0 < N →
    ∀ {L : ℝ} (T : PilotPlan w P N L C) (S : History → Tangent),
    (∀ i, frequency N i ≤ T.K i) →
    (∀ r ∈ T.records, let F := phasePair S T r (leftArm 0) (rightArm 0)
      0 < divisor T r (leftArm 0) ∧ 0 < divisor T r (rightArm 0) ∧
      (∀ β ∈ P.box, DifferentiableAt ℝ F β ∧
        ‖fderiv ℝ F β - fderiv ℝ (fun β => faceSlopes (P.D β).g b) P.center‖ ≤ s/2) ∧
      (∀ β ∈ P.box, ∀ γ ∈ P.box, ∀ i ∈ ({leftArm 0,rightArm 0} : Finset (Fin 6)),
        ‖QG.Canonical.Stations.phase S P (T.arms i r) β -
          QG.Canonical.Stations.phase S P (T.arms i r) γ‖ ≤ Real.pi)) →
    (∀ r ∈ T.records, ∀ l : Fin 3, 0 < l.val →
      let F := phasePair S T r (leftArm l) (rightArm l)
      let K := T.K (leftArm l)
      let u := (T.predict (leftArm l) r).val
      (∀ v : Param, m*K*‖v‖ ≤ ‖fderiv ℝ F u v‖) ∧ ‖fderiv ℝ F u‖ ≤ V*K ∧
      ∀ β ∈ domain T l r, DifferentiableAt ℝ F β ∧
        DifferentiableAt ℝ (fderiv ℝ F) β ∧ ‖fderiv ℝ (fderiv ℝ F) β‖ ≤ M*K^2) →
    (∃ Q : PilotFitSecants S T, (∀ l, (Q.upper l+1)/Q.lower l ≤ B) ∧
       s/Real.pi ≤ Q.lower 0 ∧ ∀ l : Fin 3, 0 < l.val →
         m/Real.pi * pilotDecay N (-(9/4)) ≤ Q.lower l) ∧
    ∀ r ∈ T.records, ∀ (l : Fin 3) (β : P.box), β.val ∈ domain T l r →
      let a := fun γ => (QG.Canonical.Stations.phase S P (T.arms (leftArm l) r) γ,
        QG.Canonical.Stations.phase S P (T.arms (rightArm l) r) γ)
      DifferentiableAt ℝ a β.val ∧ (fderiv ℝ a β.val).ker = ⊥ := by
  let A := fderiv ℝ (fun β => faceSlopes (P.D β).g b) P.center
  let rimLower := s / Real.pi
  let rimUpper := 2 * (‖A‖ + s/2)
  let grazingLower := m / Real.pi
  let grazingUpper := 2 * (V + m/2)
  have hRimLower : 0 < rimLower := div_pos hs Real.pi_pos
  have hGrazingLower : 0 < grazingLower := div_pos hm Real.pi_pos
  have hRimUpper : 0 ≤ rimUpper := by dsimp only [rimUpper]; positivity
  have hGrazingUpper : 0 ≤ grazingUpper := by dsimp only [grazingUpper]; positivity
  let C₀ := max 1 (max (M / (m/2)) (grazingUpper / Real.pi))
  let B := max ((rimUpper+1)/rimLower) ((grazingUpper+1)/grazingLower)
  have hB : 0 ≤ B := (div_nonneg (by positivity) hRimLower.le).trans (le_max_left _ _)
  refine ⟨C₀, le_max_left _ _, B, hB, ?_⟩
  intro C hCap N hN L T S hCarrier hRim hGrazing
  have hC : 0 < C := zero_lt_one.trans_le ((le_max_left _ _).trans hCap)
  have hRadius : M / C ≤ m/2 := by
    have h := (le_max_left (M / (m/2)) (grazingUpper / Real.pi)).trans
      ((le_max_right 1 _).trans hCap)
    exact (div_le_iff₀ hC).mpr (by
      simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < m/2)).mp h)
  have hArc : 2 * (V + m/2) / C ≤ Real.pi := by
    have h := (le_max_right (M / (m/2)) (grazingUpper / Real.pi)).trans
      ((le_max_right 1 _).trans hCap)
    exact (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using (div_le_iff₀ Real.pi_pos).mp h)
  have hK (i : Fin 6) : 1 ≤ T.K i := by
    refine le_trans ?_ (hCarrier i)
    have hBase : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN
    unfold frequency
    split <;> exact Real.one_le_rpow hBase (by norm_num)
  have hKpos (i : Fin 6) : 0 < T.K i := zero_lt_one.trans_le (hK i)
  have hLater {l : Fin 3} (h : l ≠ 0) : 0 < l.val :=
    Nat.pos_of_ne_zero (fun hv => h (Fin.ext hv))
  let lower l := if l = (0 : Fin 3) then rimLower else grazingLower * T.K (leftArm l)
  let upper l := if l = (0 : Fin 3) then rimUpper else grazingUpper * T.K (leftArm l)
  have lower_pos (l : Fin 3) : 0 < lower l := by
    by_cases h : l = 0
    · simpa only [lower, ite_eq_left h] using hRimLower
    · simpa only [lower, ite_eq_right h] using mul_pos hGrazingLower (hKpos (leftArm l))
  have upper_nonneg (l : Fin 3) : 0 ≤ upper l := by
    by_cases h : l = 0
    · simpa only [upper, ite_eq_left h] using hRimUpper
    · simpa only [upper, ite_eq_right h] using mul_nonneg hGrazingUpper (hKpos (leftArm l)).le
  let Q : PilotFitSecants S T :=
    ⟨lower, upper, lower_pos, upper_nonneg, by
      intro l r hr _ β hβ γ hγ
      by_cases h : l = 0
      · subst l
        obtain ⟨hd₀, hd₁, hd, ha⟩ := hRim r hr
        simpa only [lower, upper, ite_eq_left rfl] using
          rim_chord_secants (S := S) (T := T) r ⟨hd₀, hd₁⟩ hl
            (fun v hv => (hd v hv).1) (fun v hv => (hd v hv).2) ha hβ.1 hγ.1
      · have hPos := hLater h
        obtain ⟨hLo, hUp, hd⟩ := hGrazing r hr l hPos
        simpa only [lower, upper, ite_eq_right h, grazingLower, grazingUpper, mul_assoc] using
          grazing_chord_secants (S := S) (T := T) r hPos hm hM (hKpos _) hC hLo hUp
            (fun v hv => (hd v hv).1) (fun v hv => (hd v hv).2.1)
            (fun v hv => (hd v hv).2.2) hRadius hArc hβ hγ⟩
  refine ⟨⟨Q, ?_, ?_, ?_⟩, ?_⟩
  · intro l
    change (upper l + 1) / lower l ≤ B
    by_cases h : l = 0
    · simp only [upper, lower, ite_eq_left h]
      exact le_max_left _ _
    · simp only [upper, lower, ite_eq_right h]
      let K := T.K (leftArm l)
      have hRatio : (grazingUpper*K+1)/(grazingLower*K) ≤ (grazingUpper+1)/grazingLower := by
        apply (div_le_iff₀ (mul_pos hGrazingLower (hKpos _))).mpr
        calc
          _ ≤ (grazingUpper+1)*K := by linarith [hK (leftArm l)]
          _ = _ := by
            dsimp only [K]
            field_simp [hGrazingLower.ne']
      exact hRatio.trans (le_max_right _ _)
  · exact le_rfl
  · intro l hl
    have hne : l ≠ 0 := by
      rintro rfl
      exact (Nat.lt_irrefl 0) hl
    have hi : ¬ (leftArm l).val < 2 := by
      change ¬ 2*l.val < 2
      omega
    have hScale : pilotDecay N (-(9/4)) ≤ T.K (leftArm l) := by
      simpa [pilotDecay, frequency, hi] using hCarrier (leftArm l)
    change grazingLower * pilotDecay N (-(9/4)) ≤ lower l
    rw [show lower l = grazingLower * T.K (leftArm l) by simp only [lower, ite_eq_right hne]]
    exact mul_le_mul_of_nonneg_left hScale hGrazingLower.le
  · intro r hr l β hβ
    dsimp only
    by_cases h : l = 0
    · subst l
      obtain ⟨hd₀, hd₁, hd, _⟩ := hRim r hr
      obtain ⟨hDiff, hClose⟩ := hd β.val β.property
      apply chosenUndivided_rank hd₀ hd₁ (k := s/2) (by positivity) hDiff
      intro v
      change s/2 * ‖v‖ ≤ ‖fderiv ℝ (phasePair S T r (leftArm 0) (rightArm 0)) β.val v‖
      simpa only [show s-s/2 = s/2 by ring] using chosenDerivative_lower hl hClose v
    · have hl := hLater h
      obtain ⟨hLo, _, hd⟩ := hGrazing r hr l hl
      let K := T.K (leftArm l)
      let u := (T.predict (leftArm l) r).val
      let F := phasePair S T r (leftArm l) (rightArm l)
      have hu : u ∈ domain T l r := ⟨(T.predict (leftArm l) r).property, Or.inr (by
        change ‖u-u‖ ≤ 1/(C*K)
        rw [sub_self, norm_zero]
        exact div_nonneg zero_le_one (mul_pos hC (hKpos _)).le)⟩
      have hClose : ‖fderiv ℝ F β.val - fderiv ℝ F u‖ ≤ m*K/2 := by
        calc
          _ ≤ (M*K^2) * ‖β.val-u‖ :=
            (domain_convex T l r).norm_image_sub_le_of_norm_fderiv_le
              (fun v hv => (hd v hv).2.1) (fun v hv => (hd v hv).2.2) hu hβ
          _ ≤ (M*K^2) * (1/(C*K)) :=
            mul_le_mul_of_nonneg_left (hβ.2.resolve_left (Nat.ne_of_gt hl)) (by positivity)
          _ = (M/C)*K := by field_simp [hC.ne', show K ≠ 0 from (hKpos _).ne']
          _ ≤ (m/2)*K := mul_le_mul_of_nonneg_right hRadius (hKpos _).le
          _ = m*K/2 := by ring
      obtain ⟨hDiv₀, hDiv₁⟩ := chosenGrazing_divisors T hl r
      apply chosenUndivided_rank (d₀ := divisor T r (leftArm l)) (d₁ := divisor T r (rightArm l))
        (by rw [hDiv₀]; exact zero_lt_one) (by rw [hDiv₁]; exact zero_lt_one)
        (k := m*K/2) (by positivity [hKpos (leftArm l)]) (hd β.val hβ).1
      intro v
      have hLoK : ∀ v, m*K*‖v‖ ≤ ‖fderiv ℝ F u v‖ := hLo
      change m*K/2 * ‖v‖ ≤ ‖fderiv ℝ F β.val v‖
      simpa only [show m*K-m*K/2 = m*K/2 by ring] using chosenDerivative_lower hLoK hClose v

end QG.Scalar.Measurements.Stations
