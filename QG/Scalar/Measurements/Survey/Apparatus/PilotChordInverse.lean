import QG.Canonical.Stations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Quantitative inversion of the installed pilot's divided and undivided phase chords. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Laboratory.PilotChordInverse

open ScalarModel ScalarModel.Null Canonical Canonical.Stations
open ScalarModel.Stations (Record prefixRecord faceSlopes)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {H : Harmonics} {χ : Test} {b : ℝ}
  {P : Prior e χ b H} {N : ℕ} {L C : ℝ} {T : PilotPlan w P N L C}

/-- Use the real divisor in `fit` for each rim arm and unity for the later arms. -/
def divisor (T : PilotPlan w P N L C) (r : Record) (i : Fin 6) : ℝ :=
  if i.val < 2 then rimDenominator T i (T.arms i r) else 1

/-- The exact predicted phases in the same units as the fitted chords. -/
def phasePair (S : History → Tangent) (T : PilotPlan w P N L C)
    (r : Record) (i j : Fin 6) (β : Param) : ℝ × ℝ :=
  (Canonical.Stations.phase S P (T.arms i r) β / divisor T r i, Canonical.Stations.phase S P (T.arms j r) β / divisor T r j)

/-- The canonical fitted predictions as a pair with the Euclidean observation norm. -/
def chordPair (S : History → Tangent) (T : PilotPlan w P N L C)
    (r : Record) (i j : Fin 6) (β : Param) : WithLp 2 (ℂ × ℂ) :=
  WithLp.toLp 2 (cis (-Canonical.Stations.phase S P (T.arms i r) β) / (divisor T r i : ℂ),
    cis (-Canonical.Stations.phase S P (T.arms j r) β) / (divisor T r j : ℂ))

/-- The two original outcomes scaled in the same way as the predictions. -/
def readPair (T : PilotPlan w P N L C) (r : Record) (i j : Fin 6) :
    WithLp 2 (ℂ × ℂ) :=
  WithLp.toLp 2
    (phaseRead T r i / (divisor T r i : ℂ), phaseRead T r j / (divisor T r j : ℂ))

private theorem norm_triangle {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
  simpa only [sub_add_sub_cancel] using norm_add_le (a-b) (b-c)

private theorem chord_norm (s t : ℝ) :
    ‖cis s - cis t‖ = ‖(2 : ℝ) * Real.sin ((s-t)/2)‖ := by
  have hs : cis s = cis t * cis (s-t) := by
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hs, ← mul_sub_one, norm_mul, show ‖cis t‖ = 1 from Complex.norm_exp_I_mul_ofReal t, one_mul, cis,
    Complex.norm_exp_I_mul_ofReal_sub_one]

private theorem chord_upper (a b : ℝ) : ‖cis (-a) - cis (-b)‖ ≤ ‖a-b‖ := by
  rw [chord_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have h := Real.abs_sin_le_abs (x := (-a - -b) / 2)
  have hd : |(-a - -b) / 2| = |a-b| / 2 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), show -a - -b = -(a-b) by ring, abs_neg]
  rw [hd] at h
  linarith

private theorem chord_lower {a b : ℝ} (h : ‖a-b‖ ≤ Real.pi) :
    (2 / Real.pi) * ‖a-b‖ ≤ ‖cis (-a) - cis (-b)‖ := by
  rw [chord_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hx : |(-a - -b) / 2| = |a-b| / 2 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), show -a - -b = -(a-b) by ring, abs_neg]
  have hb := Real.mul_abs_le_abs_sin (x := (-a - -b) / 2) (by
    rw [hx]
    linarith [show |a-b| ≤ Real.pi by simpa only [Real.norm_eq_abs] using h])
  rw [hx] at hb
  linarith

/-- The squared Euclidean chord error is the original canonical objective. -/
theorem fit_eq_norm_sq (r : Record) (i j : Fin 6) (β : Param)
    (hi : 0 < divisor T r i) (hj : 0 < divisor T r j) :
    fit S T r i j β = ‖readPair T r i j - chordPair S T r i j β‖ ^ 2 := by
  rw [WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (by positivity)]
  change _ =
    ‖phaseRead T r i / (divisor T r i : ℂ) - cis (-Canonical.Stations.phase S P (T.arms i r) β) / (divisor T r i : ℂ)‖ ^ 2 +
    ‖phaseRead T r j / (divisor T r j : ℂ) - cis (-Canonical.Stations.phase S P (T.arms j r) β) / (divisor T r j : ℂ)‖ ^ 2
  rw [← sub_div, ← sub_div, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hi.le, Real.norm_of_nonneg hj.le]
  unfold fit divisor
  by_cases h₁ : i.val < 2 <;> by_cases h₂ : j.val < 2 <;> simp [h₁, h₂]

/-- A real phase-pair secant transfers to the exact chords. The lower bound
requires each raw phase difference to stay within a semicircle. -/
theorem chordPair_secants (r : Record) (i j : Fin 6) (β γ : Param)
    (hi : 0 < divisor T r i) (hj : 0 < divisor T r j)
    (hArc : ∀ k ∈ ({i,j} : Finset (Fin 6)),
      ‖Canonical.Stations.phase S P (T.arms k r) β - Canonical.Stations.phase S P (T.arms k r) γ‖ ≤ Real.pi) :
    (2 / Real.pi) * ‖phasePair S T r i j β - phasePair S T r i j γ‖ ≤
      ‖chordPair S T r i j β - chordPair S T r i j γ‖ ∧
    ‖chordPair S T r i j β - chordPair S T r i j γ‖ ≤
      2 * ‖phasePair S T r i j β - phasePair S T r i j γ‖ := by
  let a (k : Fin 6) := Canonical.Stations.phase S P (T.arms k r) β
  let b (k : Fin 6) := Canonical.Stations.phase S P (T.arms k r) γ
  let d (k : Fin 6) := ‖a k / divisor T r k - b k / divisor T r k‖
  let z (k : Fin 6) :=
    ‖cis (-a k) / (divisor T r k : ℂ) - cis (-b k) / (divisor T r k : ℂ)‖
  have hx (k : Fin 6) (hk : 0 < divisor T r k) (ha : ‖a k - b k‖ ≤ Real.pi) :
      (2 / Real.pi) * d k ≤ z k ∧ z k ≤ d k := by
    dsimp only [d, z]
    rw [← sub_div, ← sub_div, norm_div, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hk.le, ← mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right (chord_lower ha) hk.le,
      div_le_div_of_nonneg_right (chord_upper _ _) hk.le⟩
  have hxi := hx i hi (hArc i (by simp))
  have hxj := hx j hj (hArc j (by simp))
  rw [Prod.norm_def, WithLp.prod_norm_eq_of_L2]
  change (2 / Real.pi) * max (d i) (d j) ≤ Real.sqrt (z i ^ 2 + z j ^ 2) ∧
    Real.sqrt (z i ^ 2 + z j ^ 2) ≤ 2 * max (d i) (d j)
  constructor
  · rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2 / Real.pi)]
    apply max_le
    · refine hxi.1.trans ?_
      calc
        z i = Real.sqrt (z i ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg (z j)])
    · refine hxj.1.trans ?_
      calc
        z j = Real.sqrt (z j ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg (z i)])
  · apply (Real.sqrt_le_left (by positivity : 0 ≤ 2 * max (d i) (d j))).2
    have h₁ := pow_le_pow_left₀ (norm_nonneg _ : 0 ≤ z i) (hxi.2.trans (le_max_left (d i) (d j))) 2
    have h₂ := pow_le_pow_left₀ (norm_nonneg _ : 0 ≤ z j) (hxj.2.trans (le_max_right (d i) (d j))) 2
    nlinarith [sq_nonneg (max (d i) (d j))]

/-- Frozen linearization with a uniform derivative remainder on the full convex fitting domain. -/
theorem phase_secants_of_derivative {F : Param → ℝ × ℝ} {U : Set Param}
    (hU : Convex ℝ U) (A : Param →L[ℝ] ℝ × ℝ) {s η : ℝ}
    (lower : ∀ v, s * ‖v‖ ≤ ‖A v‖) (upper : ∀ v, ‖A v‖ ≤ η * ‖v‖)
    {ε : ℝ} (smooth : ∀ β ∈ U, DifferentiableAt ℝ F β)
    (close : ∀ β ∈ U, ‖fderiv ℝ F β - A‖ ≤ ε)
    {β γ : Param} (hβ : β ∈ U) (hγ : γ ∈ U) :
    (s - ε) * ‖β - γ‖ ≤ ‖F β - F γ‖ ∧
      ‖F β - F γ‖ ≤ (η + ε) * ‖β - γ‖ := by
  let G : Param → ℝ × ℝ := fun β => F β - A β
  have hd (x : Param) (hx : x ∈ U) : HasFDerivAt G (fderiv ℝ F x - A) x :=
    (smooth x hx).hasFDerivAt.sub A.hasFDerivAt
  have hr := hU.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hd x hx).differentiableAt) (fun x hx => by rw [(hd x hx).fderiv]; exact close x hx)
    hγ hβ
  have hs : G β - G γ = F β - F γ - A (β - γ) := by
    simp only [G, map_sub]
    abel
  rw [hs] at hr
  constructor
  · have h := norm_triangle (A (β-γ)) (F β - F γ) 0
    rw [sub_zero, sub_zero, norm_sub_rev (A (β-γ))] at h
    linarith [lower (β-γ)]
  · have hu := norm_triangle (F β - F γ) (A (β-γ)) 0
    simp only [sub_zero] at hu
    linarith [upper (β-γ)]


/-- The derivative of the actual prior's rim-slope pair at the center
has a positive lower bound. Transfer to the divided finite phases uses a
quantitative derivative comparison on the fitting domain. -/
theorem rim_reference_rank (P : Prior e χ b H) :
    ∃ s > (0:ℝ), ∀ v : Param,
      s * ‖v‖ ≤ ‖fderiv ℝ (fun β => faceSlopes (P.D β).g b) P.center v‖ := by
  let A := fderiv ℝ (fun β => faceSlopes (P.D β).g b) P.center
  have hker : LinearMap.ker A.toLinearMap = ⊥ :=
    (P.fullRank P.center (Metric.mem_closedBall_self P.positive.1.le)).2
  obtain ⟨K, hK, hAnti⟩ := A.toLinearMap.injective_iff_antilipschitz.mp
    (LinearMap.ker_eq_bot.mp hker)
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr hk, fun v => ?_⟩
  have h := ZeroHomClass.bound_of_antilipschitz A.toLinearMap hAnti v
  change ‖v‖ ≤ (K : ℝ) * ‖A v‖ at h
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ hk).2 (by simpa [mul_comm] using h)

/-- The approximate minimization error enters at its square root. This
uses the installed objective, its actual observations, and the Euclidean
two-chord norm. -/
theorem fit_error (r : Record) (i j : Fin 6) {β guess gridPoint : Param}
    (hi : 0 < divisor T r i) (hj : 0 < divisor T r j) {s B h : ℝ}
    (hB : 0 ≤ B) (hh : 0 ≤ h)
    (minimizes : fit S T r i j guess ≤ fit S T r i j gridPoint + h^2)
    (grid : ‖gridPoint - β‖ ≤ h)
    (lower : s * ‖guess - β‖ ≤ ‖chordPair S T r i j guess - chordPair S T r i j β‖)
    (upper : ‖chordPair S T r i j gridPoint - chordPair S T r i j β‖ ≤ B * ‖gridPoint - β‖) :
    s * ‖guess - β‖ ≤ 2 * ‖readPair T r i j - chordPair S T r i j β‖ + (B + 1) * h := by
  let z := readPair T r i j
  let F := chordPair S T r i j
  rw [fit_eq_norm_sq r i j guess hi hj, fit_eq_norm_sq r i j gridPoint hi hj] at minimizes
  change ‖z - F guess‖ ^ 2 ≤ ‖z - F gridPoint‖ ^ 2 + h ^ 2 at minimizes
  have hMin : ‖z - F guess‖ ≤ ‖z - F gridPoint‖ + h := by
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) hh)).mp
    nlinarith [mul_nonneg (norm_nonneg (z-F gridPoint)) hh]
  have hGrid : ‖z - F gridPoint‖ ≤ ‖z - F β‖ + B * h := by
    calc
      _ ≤ ‖z - F β‖ + ‖F β - F gridPoint‖ := norm_triangle z (F β) (F gridPoint)
      _ ≤ _ := add_le_add le_rfl (by
        rw [norm_sub_rev (F β) (F gridPoint)]
        exact upper.trans (mul_le_mul_of_nonneg_left grid hB))
  have hDist : ‖F guess - F β‖ ≤ ‖z - F guess‖ + ‖z - F β‖ := by
    simpa only [norm_sub_rev (F guess) z] using
      norm_triangle (F guess) z (F β)
  change s * ‖guess - β‖ ≤ ‖F guess - F β‖ at lower
  linarith

/-- Exact stage numbers for a fitted pair. -/
def leftArm (l : Fin 3) : Fin 6 := ⟨2*l.val, by omega⟩
def rightArm (l : Fin 3) : Fin 6 := ⟨2*l.val+1, by omega⟩

/-- The full domain of the canonical approximate minimizer. -/
def domain (T : PilotPlan w P N L C) (l : Fin 3) (r : Record) : Set Param :=
  {β ∈ P.box | l.val = 0 ∨ ‖β - (T.predict (leftArm l) r).val‖ ≤ 1/(C*T.K (leftArm l))}

theorem domain_convex (T : PilotPlan w P N L C) (l : Fin 3) (r : Record) :
    Convex ℝ (domain T l r) := by
  by_cases hl : l.val = 0
  · have he : domain T l r = P.box := by
      ext v
      simp [domain, hl]
    rw [he]
    exact convex_closedBall P.center P.radius
  · have he : domain T l r = P.box ∩
        Metric.closedBall (T.predict (leftArm l) r).val (1/(C*T.K (leftArm l))) := by
      ext v
      simp [domain, hl, Metric.mem_closedBall, dist_eq_norm]
    rw [he]
    exact (convex_closedBall P.center P.radius).inter (convex_closedBall _ _)

/-- Pad after the completed pair, keeping the sixth observation in the terminal record. -/
def pairPrefix (l : Fin 3) (r : Record) : Record :=
  if h : 2*l.val+2 < 6 then prefixRecord r ⟨2*l.val+2,h⟩ else r

theorem pairPrefix_mem (T : PilotPlan w P N L C) (l : Fin 3) {r : Record}
    (hr : r ∈ T.records) : pairPrefix l r ∈ T.records := by
  unfold pairPrefix
  split
  · exact T.paddedRecord r hr _
  · exact hr

private theorem square_mesh (N : ℕ) : ((N:ℝ)^(-5:ℤ))^2 = (N:ℝ)^(-10:ℤ) := by
  rw [← zpow_natCast, ← zpow_mul]
  norm_num

/-- The actual calibrated witness at each padded pair inherits the
deterministic chord inverse. The radius slack ensures a nearest grid
candidate is available to the original local minimizer. -/
theorem calibrated_padded_fit {ε : ℝ} (cal : Calibrated S T ε)
    (scales : Fin 3 → ℝ) (bounds : Fin 3 → ℝ) (hB : ∀ l, 0 ≤ bounds l)
    (divisors : ∀ l r, r ∈ T.records → T.authorized (rightArm l) r →
      0 < divisor T r (leftArm l) ∧ 0 < divisor T r (rightArm l))
    (secants : ∀ l r, r ∈ T.records → T.authorized (rightArm l) r →
      ∀ β ∈ domain T l r, ∀ γ ∈ domain T l r,
        let F := chordPair S T r (leftArm l) (rightArm l)
        scales l * ‖β-γ‖ ≤ ‖F β - F γ‖ ∧ ‖F β - F γ‖ ≤ bounds l * ‖β-γ‖) :
    ∃ y : Fin 3 → Record → P.box,
      (∀ r ∈ T.records, T.estimate r = y 2 r ∧ ∀ l : Fin 3, l.val > 0 →
        T.predict (leftArm l) r = y ⟨l.val-1,by omega⟩ (prefixRecord r (leftArm l)) ∧
        T.predict (rightArm l) r = T.predict (leftArm l) r) ∧
      ∀ l r, r ∈ T.records → let p := pairPrefix l r
        T.authorized (rightArm l) p → ∀ β : P.box,
        (l.val = 0 ∨ ‖β.val - (T.predict (leftArm l) p).val‖ + (N:ℝ)^(-5:ℤ) ≤ 1/(C*T.K (leftArm l))) →
        scales l * ‖(y l p).val - β.val‖ ≤
          2 * ‖readPair T p (leftArm l) (rightArm l) - chordPair S T p (leftArm l) (rightArm l) β.val‖ +
          (bounds l + 1) * (N:ℝ)^(-5:ℤ) := by
  obtain ⟨grid, y, hgrid, _, hf⟩ := cal
  refine ⟨y, fun r hr => ⟨(hf r hr).1, fun l => ((hf r hr).2 l).1⟩, ?_⟩
  intro l r hr
  dsimp only
  let p := pairPrefix l r
  intro hp β hInside
  obtain ⟨u, hu, huClose⟩ := hgrid β
  have hpRec := pairPrefix_mem T l hr
  have hmesh : 0 ≤ (N:ℝ)^(-5:ℤ) := zpow_nonneg (Nat.cast_nonneg _) _
  have hdomβ : β.val ∈ domain T l p := by
    refine ⟨β.property, hInside.imp_right ?_⟩
    intro h
    linarith
  have hdomu : u.val ∈ domain T l p := by
    refine ⟨u.property, hInside.imp_right ?_⟩
    intro h
    have hx := norm_triangle u.val β.val (T.predict (leftArm l) p).val
    have hh := add_le_add huClose (le_refl ‖β.val - (T.predict (leftArm l) p).val‖)
    exact hx.trans (hh.trans (by simpa only [add_comm] using h))
  have hfit := ((hf p hpRec).2 l).2.2 hp
  have hdomY : (y l p).val ∈ domain T l p := ⟨(y l p).property, hfit.2.1⟩
  have hmin := hfit.2.2 u hu hdomu.2
  have hdiv := divisors l p hpRec hp
  apply fit_error p (leftArm l) (rightArm l) hdiv.1 hdiv.2 (hB l) hmesh
    _ huClose (secants l p hpRec hp _ hdomY _ hdomβ).1 (secants l p hpRec hp _ hdomu _ hdomβ).2
  rw [square_mesh]
  exact hmin


/-- Calibration supplies the positivity needed for the original rim divisors.
The grazing objective keeps its unit divisor. -/
theorem calibrated_divisors {ε : ℝ} (cal : Calibrated S T ε) (l : Fin 3) (r : Record) :
    0 < divisor T r (leftArm l) ∧ 0 < divisor T r (rightArm l) := by
  obtain ⟨_, _, _, hArm, _⟩ := cal
  have h (i : Fin 6) : 0 < divisor T r i := by
    unfold divisor
    split
    · rename_i hi
      let β : P.box := ⟨P.center, Metric.mem_closedBall_self P.positive.1.le⟩
      exact ((hArm i r).2.2.2.2 hi β).1
    · exact zero_lt_one
  exact ⟨h _, h _⟩

/-- The rim estimate needs a uniform derivative comparison to the actual
face-slope pair at the prior center, in the original divided units. -/
theorem rim_chord_secants (r : Record) {s : ℝ}
    (positive : 0 < divisor T r (leftArm 0) ∧ 0 < divisor T r (rightArm 0))
    (lower : let A := fderiv ℝ (fun β => faceSlopes (P.D β).g b) P.center
     ∀ v : Param, s * ‖v‖ ≤ ‖A v‖)
    (smooth : let F := phasePair S T r (leftArm 0) (rightArm 0)
     ∀ β ∈ P.box, DifferentiableAt ℝ F β)
    (close : let F := phasePair S T r (leftArm 0) (rightArm 0)
     ∀ β ∈ P.box, ‖fderiv ℝ F β - fderiv ℝ (fun β => faceSlopes (P.D β).g b) P.center‖ ≤ s/2)
    (arc : ∀ β ∈ P.box, ∀ γ ∈ P.box, ∀ i ∈ ({leftArm 0,rightArm 0} : Finset (Fin 6)),
      ‖Canonical.Stations.phase S P (T.arms i r) β - Canonical.Stations.phase S P (T.arms i r) γ‖ ≤ Real.pi)
    {β γ : Param} (hβ : β ∈ P.box) (hγ : γ ∈ P.box) :
    let G := chordPair S T r (leftArm 0) (rightArm 0)
    (s / Real.pi) * ‖β-γ‖ ≤ ‖G β - G γ‖ ∧
    ‖G β - G γ‖ ≤ 2 * (‖fderiv ℝ (fun β => faceSlopes (P.D β).g b) P.center‖ + s/2) * ‖β-γ‖ := by
  dsimp only at lower smooth close ⊢
  let A := fderiv ℝ (fun β => faceSlopes (P.D β).g b) P.center
  have h := phase_secants_of_derivative (convex_closedBall P.center P.radius)
    A lower (fun v => A.le_opNorm v) smooth close hβ hγ
  have hc := chordPair_secants (S := S) r (leftArm 0) (rightArm 0) β γ
    positive.1 positive.2 (arc β hβ γ hγ)
  constructor
  · convert (mul_le_mul_of_nonneg_left h.1 (by positivity : 0 ≤ 2 / Real.pi)).trans hc.1 using 1; ring
  · exact hc.2.trans (by linarith only [mul_le_mul_of_nonneg_left h.2 (by norm_num : (0:ℝ) ≤ 2)])

private theorem grazing_divisors {l : Fin 3} (hl : 0 < l.val) (r : Record) :
    divisor T r (leftArm l) = 1 ∧ divisor T r (rightArm l) = 1 := by
  constructor <;> unfold divisor <;> apply ite_eq_right <;>
    simp only [leftArm, rightArm] <;> omega

/-- Keep the complete canonical fitting ball. A second-derivative bound of
order K² yields a derivative oscillation of order K on its 1/(CK) radius. -/
theorem grazing_chord_secants (r : Record) {l : Fin 3} (hl : 0 < l.val) {m V M : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hK : 0 < T.K (leftArm l)) (hC : 0 < C)
    (lower : let F := phasePair S T r (leftArm l) (rightArm l)
     ∀ v : Param, m * T.K (leftArm l) * ‖v‖ ≤
       ‖fderiv ℝ F (T.predict (leftArm l) r).val v‖)
    (upper : let F := phasePair S T r (leftArm l) (rightArm l)
     ‖fderiv ℝ F (T.predict (leftArm l) r).val‖ ≤ V * T.K (leftArm l))
    (smooth : let F := phasePair S T r (leftArm l) (rightArm l)
     ∀ β ∈ domain T l r, DifferentiableAt ℝ F β)
    (smoothD : let F := phasePair S T r (leftArm l) (rightArm l)
     ∀ β ∈ domain T l r, DifferentiableAt ℝ (fderiv ℝ F) β)
    (second : let F := phasePair S T r (leftArm l) (rightArm l)
     ∀ β ∈ domain T l r, ‖fderiv ℝ (fderiv ℝ F) β‖ ≤ M * T.K (leftArm l)^2)
    (hRadius : M / C ≤ m/2) (hArc : 2 * (V + m/2) / C ≤ Real.pi)
    {β γ : Param} (hβ : β ∈ domain T l r) (hγ : γ ∈ domain T l r) :
    let G := chordPair S T r (leftArm l) (rightArm l)
    (m / Real.pi * T.K (leftArm l)) * ‖β-γ‖ ≤ ‖G β - G γ‖ ∧
    ‖G β - G γ‖ ≤ 2 * (V + m/2) * T.K (leftArm l) * ‖β-γ‖ := by
  dsimp only at lower upper smooth smoothD second ⊢
  let K := T.K (leftArm l)
  let u := (T.predict (leftArm l) r).val
  let F := phasePair S T r (leftArm l) (rightArm l)
  let U := domain T l r
  have hu : u ∈ U := ⟨(T.predict (leftArm l) r).property, Or.inr (by
    change ‖u-u‖ ≤ 1/(C*K)
    rw [sub_self, norm_zero]
    positivity)⟩
  have radius {v : Param} (hv : v ∈ U) : ‖v-u‖ ≤ 1/(C*K) :=
    hv.2.resolve_left (Nat.ne_of_gt hl)
  have hconv := domain_convex T l r
  have hClose (v : Param) (hv : v ∈ U) : ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ m*K/2 := by
    calc
      _ ≤ (M*K^2) * ‖v-u‖ :=
        hconv.norm_image_sub_le_of_norm_fderiv_le smoothD second hu hv
      _ ≤ (M*K^2) * (1/(C*K)) := mul_le_mul_of_nonneg_left (radius hv) (by positivity)
      _ = (M/C)*K := by field_simp [hC.ne', show K ≠ 0 from hK.ne']
      _ ≤ (m/2)*K := mul_le_mul_of_nonneg_right hRadius hK.le
      _ = m*K/2 := by ring
  have hUpper (v : Param) : ‖fderiv ℝ F u v‖ ≤ V*K * ‖v‖ :=
    ((fderiv ℝ F u).le_opNorm v).trans (mul_le_mul_of_nonneg_right upper (norm_nonneg _))
  have h := phase_secants_of_derivative hconv (fderiv ℝ F u) lower hUpper smooth hClose hβ hγ
  have hd : ‖β-γ‖ ≤ 2 * (1/(C*K)) := by
    have hd := norm_triangle β u γ
    rw [norm_sub_rev u γ] at hd
    linarith [radius hβ, radius hγ]
  have hV : 0 ≤ V*K := (norm_nonneg _).trans upper
  have hShort : ‖F β - F γ‖ ≤ Real.pi := by
    calc
      _ ≤ (V*K + m*K/2) * ‖β-γ‖ := h.2
      _ ≤ (V*K + m*K/2) * (2 * (1/(C*K))) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = 2 * (V+m/2) / C := by field_simp [hC.ne', show K ≠ 0 from hK.ne']
      _ ≤ _ := hArc
  have hD := grazing_divisors (T := T) hl r
  have hc := chordPair_secants (S := S) r (leftArm l) (rightArm l) β γ
    (by rw [hD.1]; exact zero_lt_one) (by rw [hD.2]; exact zero_lt_one) (by
      intro i hi
      rw [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · have h : ‖(F β - F γ).1‖ ≤ Real.pi := (le_max_left _ _).trans hShort
        simpa only [F, phasePair, hD.1, div_one, Prod.fst_sub] using h
      · have h : ‖(F β - F γ).2‖ ≤ Real.pi := (le_max_right _ _).trans hShort
        simpa only [F, phasePair, hD.2, div_one, Prod.snd_sub] using h)
  constructor
  · convert (mul_le_mul_of_nonneg_left h.1 (by positivity : 0 ≤ 2 / Real.pi)).trans hc.1 using 1; ring
  · exact hc.2.trans (by linarith only [mul_le_mul_of_nonneg_left h.2 (by norm_num : (0:ℝ) ≤ 2)])

/-- Volume III uses the skew form twice the imaginary part, with a half in the ordered
phase integral. On the same returned command this is exactly the phase in the installed
fitter. -/
theorem phase_eq_ordered_skew (a : Arm w L) (β : Param) :
    Canonical.Stations.phase S P a β =
      ∫ p : ℝ × ℝ, if p.2 < p.1 then
        (1/2 : ℝ) * a.h p.1 * a.h p.2 *
          (2 * (pairAmp (returnedAxis S P a β p.1) (returnedAxis S P a β p.2)).im)
        else 0 := by
  unfold Canonical.Stations.phase ScalarModel.Stations.phaseSample
  congr 1
  funext p
  split <;> ring

/-- The original calibrated differentiability applies to the divided
phase pair, since its denominators depend only on the frozen program. -/
theorem calibrated_phase_differentiable {ε : ℝ} (cal : Calibrated S T ε) (l : Fin 3)
    {r : Record} (hr : r ∈ T.records) {β : Param} (hβ : β ∈ domain T l r) :
    DifferentiableAt ℝ (phasePair S T r (leftArm l) (rightArm l)) β := by
  obtain ⟨_, _, _, _, hf⟩ := cal
  have hd := (((hf r hr).2 l).2.1 ⟨β, hβ.1⟩ hβ.2).1
  have h₁ : DifferentiableAt ℝ (fun q : Param =>
      Canonical.Stations.phase S P (T.arms (leftArm l) r) q) β := hd.fst
  have h₂ : DifferentiableAt ℝ (fun q : Param =>
      Canonical.Stations.phase S P (T.arms (rightArm l) r) q) β := hd.snd
  unfold phasePair
  simp only [div_eq_mul_inv]
  exact (h₁.mul_const (divisor T r (leftArm l))⁻¹).prodMk
    (h₂.mul_const (divisor T r (rightArm l))⁻¹)

/-- To use the leading integrated speed rows at a grazing center, an
operator-norm comparison pays the difference in their lower and upper bounds. -/
theorem grazing_center_of_comparison (installed reference : Param →L[ℝ] ℝ × ℝ)
    {m V K : ℝ} (lower : ∀ v, (2*m)*K*‖v‖ ≤ ‖reference v‖)
    (upper : ‖reference‖ ≤ V*K) (compare : ‖installed-reference‖ ≤ m*K) :
    (∀ v, m*K*‖v‖ ≤ ‖installed v‖) ∧ ‖installed‖ ≤ (V+m)*K := by
  constructor
  · intro v
    have he := ((installed-reference).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right compare (norm_nonneg v))
    change ‖installed v - reference v‖ ≤ _ at he
    have ht := norm_triangle (reference v) (installed v) 0
    rw [sub_zero, sub_zero, norm_sub_rev (reference v)] at ht
    linarith [lower v]
  · have ht := norm_triangle installed reference 0
    simp only [sub_zero] at ht
    linarith

end QG.Scalar.Laboratory.PilotChordInverse
