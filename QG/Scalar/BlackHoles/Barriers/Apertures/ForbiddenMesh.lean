import QG.Scalar.BlackHoles.Barriers.Apertures.ForbiddenMeshComparison
import QG.Scalar.BlackHoles.Barriers.Apertures.Evanescent

/-! Transmission bounds from retained forbidden intervals with certified lower transfer entries. -/

noncomputable section
open Filter Set Matrix QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped Topology ComplexConjugate

namespace QG.Scalar.Barriers

/-- Any positive lower bound on the final derivative from `(1,0)` gives a
transmission bound through the two turning points. -/
theorem transmission_le_of_transfer {V : ℝ → ℝ} {χ : Wave} {A B : ℂ}
    {z L R C : ℝ} (hz : 0 < z) (hC : 0 < C)
    (hχ : ContDiff ℝ 2 χ) (hV : Differentiable ℝ V)
    (hEq : ∀ u, -iteratedDeriv 2 χ u + V u * χ u = (z : ℂ)^2 * χ u)
    (hVL : Tendsto V atBot (𝓝 0)) (hVR : Tendsto V atTop (𝓝 0))
    (hin : asymptote χ z atBot 1 0) (hout : asymptote χ z atTop A B)
    (hmono : MonotoneOn V (Iic L)) (hanti : AntitoneOn V (Ici R))
    (hL : V L = z^2) (hR : V R = z^2)
    (htransfer : ∀ y v : ℝ → ℝ, (∀ t, HasDerivAt y (v t) t) →
      (∀ t, HasDerivAt v ((V t-z^2)*y t) t) → y L = 1 → v L = 0 → C ≤ v R) :
    ‖A⁻¹‖^2 ≤ 8*z^2/C^2 := by
  let p := deriv χ L
  let y : ℝ → ℝ := fun u => -(conj p * χ u).im / z
  let v : ℝ → ℝ := fun u => -(conj p * deriv χ u).im / z
  have hχd := hχ.differentiable (by decide)
  have hfl := flux hz hχ hEq hin hout
  have hA : 0 < ‖A‖^2 := by nlinarith [sq_nonneg ‖B‖]
  have hy (u : ℝ) : HasDerivAt y (v u) u :=
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt u ((hχd u).hasDerivAt.const_mul (conj p))).neg
      ).div_const z
  have hv (u : ℝ) : HasDerivAt v ((V u - z^2) * y u) u := by
    have hd := (hasDerivAt_jost_deriv hχ hEq u).const_mul (conj p)
    have hh := ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hd).neg).div_const z
    convert hh using 1
    · ext x
      rfl
    · have he : ((V u : ℂ) - (z : ℂ)^2) = ((V u - z^2 : ℝ) : ℂ) := by push_cast; rfl
      rw [he, ← mul_assoc, mul_comm (conj p), mul_assoc, Complex.imCLM_apply,
        Complex.im_ofReal_mul]
      dsimp only [y]
      ring
  have hyL : y L = 1 := by
    have ha : (conj p * χ L).im = -(conj (χ L) * p).im := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hb : (conj (χ L) * p).im = z := current_eq hχ hEq hin L
    simp only [y, ha, hb, neg_neg, div_self hz.ne']
  have hvL : v L = 0 := by
    change -(conj p * p).im / z = 0
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im, neg_zero, zero_div]
  have hvR : C ≤ v R := htransfer y v hy hv hyL hvL
  have hIm : (conj p * deriv χ R).im = -(z * v R) := by
    dsimp only [v]
    field_simp
  have hWr : z * C ≤ ‖deriv χ L‖ * ‖deriv χ R‖ := calc
    z * C ≤ z * v R := mul_le_mul_of_nonneg_left hvR hz.le
    _ = |(conj p * deriv χ R).im| := by
      rw [hIm, abs_neg, abs_of_nonneg (mul_nonneg hz.le (hC.le.trans hvR))]
    _ ≤ ‖conj p * deriv χ R‖ := Complex.abs_im_le_norm _
    _ = ‖deriv χ L‖ * ‖deriv χ R‖ := by rw [norm_mul, Complex.norm_conj]
  have hle := left_turning_derivative_sq hχ hV hEq hVL hin hmono hL
  have hre := right_turning_derivative_sq hχ hV hEq hVR hout hanti hR
  have hAB : ‖A‖^2 + ‖B‖^2 ≤ 2 * ‖A‖^2 := by linarith
  have hprod : z^2 * C^2 ≤ z^2 * (8 * z^2 * ‖A‖^2) := calc
    z^2 * C^2 = (z * C)^2 := by ring
    _ ≤ (‖deriv χ L‖ * ‖deriv χ R‖)^2 := pow_le_pow_left₀ (by positivity) hWr _
    _ = ‖deriv χ L‖^2 * ‖deriv χ R‖^2 := by rw [mul_pow]
    _ ≤ (2 * z^2) * (2 * z^2 * (‖A‖^2 + ‖B‖^2)) :=
      mul_le_mul hle hre (sq_nonneg _) (by positivity)
    _ ≤ (2 * z^2) * (2 * z^2 * (2 * ‖A‖^2)) := by gcongr
    _ = z^2 * (8 * z^2 * ‖A‖^2) := by ring
  have hsq : C^2 ≤ 8 * z^2 * ‖A‖^2 := le_of_mul_le_mul_left hprod (by positivity)
  change ‖A⁻¹‖^2 ≤ 8 * z^2 / C^2
  rw [norm_inv, inv_pow, le_div_iff₀ (by positivity : 0 < C^2), mul_comm,
    ← div_eq_mul_inv, div_le_iff₀ hA]
  exact hsq

/-- Each retained interval is inside the actual turning points. Endpoint
potential lower bounds and entrywise transfer bounds can be weakened independently. -/
theorem evanescent_forbiddenMesh {V X : ℝ → ℝ} {χ : Wave} {A B : ℂ} {z z₂ M : ℝ}
    (cells : List ForbiddenInterval) (hz : 0 < z) (hzz : z ≤ z₂)
    (hC : 0 < forbiddenTransfer cells 1 0)
    (horder : cells.Pairwise (fun a b => X a.right ≤ X b.left))
    (hcells : ∀ c ∈ cells, c.TransferBounds X ∧
      z₂^2 + c.rate^2 ≤ min (V (X c.left)) (V (X c.right)))
    (hχ : ContDiff ℝ 2 χ) (hV : Differentiable ℝ V)
    (hEq : ∀ u, -iteratedDeriv 2 χ u + V u * χ u = (z : ℂ)^2 * χ u)
    (hVL : Tendsto V atBot (𝓝 0)) (hVR : Tendsto V atTop (𝓝 0))
    (hin : asymptote χ z atBot 1 0) (hout : asymptote χ z atTop A B)
    (hmono : MonotoneOn V (Iic M)) (hanti : AntitoneOn V (Ici M)) :
    ‖A⁻¹‖^2 ≤ 8*z^2/(forbiddenTransfer cells 1 0)^2 := by
  have hzz_sq : z^2 ≤ z₂^2 := pow_le_pow_left₀ hz.le hzz _
  have hstrict (c : ForbiddenInterval) (hc : c ∈ cells) :
      z^2 < min (V (X c.left)) (V (X c.right)) := by
    obtain ⟨hb, hv⟩ := hcells c hc
    linarith [sq_pos_of_pos hb.rate_pos]
  obtain ⟨c, hc⟩ : ∃ c, c ∈ cells := by
    cases cells with
    | nil => simp [forbiddenTransfer] at hC
    | cons c cs => exact ⟨c, List.mem_cons_self⟩
  have hs := (hstrict c hc).trans_le (min_le_left _ _)
  obtain ⟨L, R, hL, hR, hLa, hbR, hmL, haR, hf⟩ :=
    exists_turning_points hV.continuous hVL hVR hmono hanti (sq_pos_of_pos hz) hs hs
  have hLR := hLa.trans hbR
  have hinside {t : ℝ} (ht : z^2 < V t) : t ∈ Icc L R := by
    constructor
    · by_contra! h
      have hle := hmL h.le (mem_Iic.mpr le_rfl) h.le
      linarith
    · by_contra! h
      have hle := haR (mem_Ici.mpr le_rfl) h.le h.le
      linarith
  refine transmission_le_of_transfer hz hC hχ hV hEq hVL hVR hin hout hmL haR hL hR ?_
  intro y v hy hv hyL hvL
  have hp := forbiddenTransfer_mulVec_le hLR cells horder hy hv hyL hvL
    (fun t ht => sub_nonneg.mpr (hf t ht)) ?_
  · have h := hp 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  · intro d hd
    obtain ⟨hb, hVd⟩ := hcells d hd
    have hstrict_d := hstrict d hd
    have ha := hinside (hstrict_d.trans_le (min_le_left _ _))
    have hb' := hinside (hstrict_d.trans_le (min_le_right _ _))
    refine ⟨hb, ha.1, hb'.2, fun t ht => ?_⟩
    have hdt : min (V (X d.left)) (V (X d.right)) ≤ V t := by
      rcases le_total t M with h | h
      · exact (min_le_left _ _).trans (hmono (ht.1.trans h) h ht.1)
      · exact (min_le_right _ _).trans (hanti h (h.trans ht.2) ht.2)
    linarith

private theorem gamma_forbiddenMesh_of_unimodal (F : Barrier) (s : Species) (l : ℕ)
    (hm : validMode s l) {z z₂ : ℝ} (hz : 0 < z) (hzz : z ≤ z₂)
    (cells : List ForbiddenInterval) (hC : 0 < forbiddenTransfer cells 1 0)
    (horder : cells.Pairwise (fun a b => a.right ≤ b.left))
    (hcells : ∀ c ∈ cells, 2 < c.left ∧ 2 < c.right ∧ c.TransferBounds tortoise ∧
      z₂^2 + c.rate^2 ≤ min (radialV s l c.left) (radialV s l c.right))
    (huni : ∃ M, MonotoneOn (fun u => radialV s l (radius u)) (Iic M) ∧
      AntitoneOn (fun u => radialV s l (radius u)) (Ici M)) :
    Γ F s l z ≤ 8*z^2/(forbiddenTransfer cells 1 0)^2 := by
  let V := fun u => radialV s l (radius u)
  have hD := (contDiff_radialV s l hm).differentiable (by simp)
  have hV₁ := tendsto_radialV_atBot s l hm
  have hV₂ := tendsto_radialV_atTop s l hm
  obtain ⟨M, hmono, hanti⟩ := huni
  obtain ⟨f, hA, _⟩ := F.solutions s l hm z hz
  have hEq (u : ℝ) : -iteratedDeriv 2 f.χ u + V u * f.χ u = (z : ℂ)^2 * f.χ u := by
    have he := f.equation.2 (radius u) (radius_gt u)
    simpa only [tortoise_radius] using he
  have ho : cells.Pairwise (fun a b => tortoise a.right ≤ tortoise b.left) := by
    rw [List.pairwise_iff_getElem] at horder ⊢
    intro i j hi hj hij
    exact strictMonoOn_tortoise.monotoneOn
      (hcells _ (List.getElem_mem hi)).2.1 (hcells _ (List.getElem_mem hj)).1
      (horder i j hi hj hij)
  have hc (c : ForbiddenInterval) (hc : c ∈ cells) :
      c.TransferBounds tortoise ∧ z₂^2+c.rate^2 ≤
        min (V (tortoise c.left)) (V (tortoise c.right)) := by
    obtain ⟨hL, hR, hb, hv⟩ := hcells c hc
    exact ⟨hb, by simpa only [V, radius_tortoise hL, radius_tortoise hR] using hv⟩
  unfold Γ
  rw [hA]
  exact evanescent_forbiddenMesh cells hz hzz hC ho hc f.equation.1 hD hEq
    hV₁ hV₂ f.inWave f.outWave hmono hanti

/-- The odd potential certifies the same transmission bound for both spin-two parities. -/
theorem gamma_spins_forbiddenMesh (F : Barrier) {l : ℕ} (hl : 2 ≤ l)
    {z z₂ : ℝ} (hz : 0 < z) (hzz : z ≤ z₂)
    (cells : List ForbiddenInterval) (hC : 0 < forbiddenTransfer cells 1 0)
    (horder : cells.Pairwise (fun a b => a.right ≤ b.left))
    (hcells : ∀ c ∈ cells, 2 < c.left ∧ 2 < c.right ∧ c.TransferBounds tortoise ∧
      z₂^2 + c.rate^2 ≤ min (radialV .odd l c.left) (radialV .odd l c.right)) :
    Γ F .odd l z ≤ 8*z^2/(forbiddenTransfer cells 1 0)^2 ∧
    Γ F .polar l z ≤ 8*z^2/(forbiddenTransfer cells 1 0)^2 := by
  have hg := gamma_forbiddenMesh_of_unimodal F .odd l (fun _ => hl) hz hzz cells hC horder hcells
    (radialV_unimodal (by decide) hl)
  exact ⟨hg, (bothSpins F l hl z hz).trans_le hg⟩

/-- The scalar potential has monotone tails for every angular degree. -/
theorem radialV_scalar_unimodal (l : ℕ) :
    ∃ M, MonotoneOn (fun u => radialV .scalar l (radius u)) (Iic M) ∧
      AntitoneOn (fun u => radialV .scalar l (radius u)) (Ici M) := by
  by_cases hl : 2 ≤ l
  · exact radialV_unimodal (by decide) hl
  have hl' : l = 0 ∨ l = 1 := by omega
  let a := (l : ℝ)*(l+1)
  let d := Real.sqrt 73
  let w := if l = 0 then (8/3 : ℝ) else (3+d)/4
  let p (r : ℝ) := if l = 0 then (6 : ℝ) else 4*r-3+d
  have hd := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 73)
  have hd' : 5 < d := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hw : 2 < w := by
    rcases hl' with h | h
    · norm_num [w, h]
    · simp only [w, h, Nat.one_ne_zero, ite_false]
      linarith
  have hp {r : ℝ} (hr : 2 < r) : 0 ≤ p r := by
    rcases hl' with h | h
    · norm_num [p, h]
    · simp only [p, h, Nat.one_ne_zero, ite_false]
      linarith
  have hfactor (r : ℝ) : -2*a*r^2+(6*a-6)*r+16 = (w-r)*p r := by
    rcases hl' with h | h
    · norm_num [a, w, p, h]
      ring
    · norm_num [a, w, p, h]
      change d^2 = (73 : ℝ) at hd
      nlinarith only [hd]
  have hV (r : ℝ) (hr : 0 < r) : HasDerivAt (radialV .scalar l)
      ((-2*a*r^2+(6*a-6)*r+16)/r^5) r := by
    have hi : HasDerivAt (fun x : ℝ => x⁻¹) (-1/r^2) r := by
      simpa only [neg_div, one_div] using hasDerivAt_inv hr.ne'
    have hb := (hasDerivAt_const r (c := (1 : ℝ))).sub (hi.const_mul 2)
    have hq := ((hi.pow 2).const_mul a).add ((hi.pow 3).const_mul 2)
    convert hb.mul hq using 1
    · ext x
      simp [radialV, a, div_eq_mul_inv, inv_pow]
    · norm_num [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, inv_pow]
      field_simp [hr.ne']
      ring
  have hr (u : ℝ) : 0 < radius u := (by norm_num : (0 : ℝ) < 2).trans (radius_gt u)
  have hder (u : ℝ) : HasDerivAt (fun x => radialV .scalar l (radius x))
      (((w-radius u)*p (radius u)/(radius u)^5)*(1-2/radius u)) u := by
    rw [← hfactor]
    exact (hV (radius u) (hr u)).comp u (hasDerivAt_radius u)
  have hdiff : Differentiable ℝ (fun u => radialV .scalar l (radius u)) :=
    fun u => (hder u).differentiableAt
  have hpos (u : ℝ) : 0 ≤ 1-2/radius u :=
    sub_nonneg.mpr ((div_le_one (hr u)).mpr (radius_gt u).le)
  have hw' : radius (tortoise w) = w := radius_tortoise hw
  refine ⟨tortoise w, ?_, ?_⟩
  · refine monotoneOn_of_deriv_nonneg (convex_Iic _) hdiff.continuous.continuousOn
      hdiff.differentiableOn (fun u hu => ?_)
    have hle : u ∈ Iic (tortoise w) := interior_subset hu
    have hru : radius u ≤ w := hw' ▸ strictMono_radius.monotone hle
    rw [(hder u).deriv]
    exact mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hru) (hp (radius_gt u)))
      (pow_nonneg (hr u).le _)) (hpos u)
  · refine antitoneOn_of_deriv_nonpos (convex_Ici _) hdiff.continuous.continuousOn
      hdiff.differentiableOn (fun u hu => ?_)
    have hle : u ∈ Ici (tortoise w) := interior_subset hu
    have hru : w ≤ radius u := hw' ▸ strictMono_radius.monotone hle
    rw [(hder u).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hru) (hp (radius_gt u))) (pow_nonneg (hr u).le _)) (hpos u)

/-- The scalar mesh bound includes the monopole and dipole. -/
theorem gamma_scalar_forbiddenMesh (F : Barrier) (l : ℕ)
    {z z₂ : ℝ} (hz : 0 < z) (hzz : z ≤ z₂)
    (cells : List ForbiddenInterval) (hC : 0 < forbiddenTransfer cells 1 0)
    (horder : cells.Pairwise (fun a b => a.right ≤ b.left))
    (hcells : ∀ c ∈ cells, 2 < c.left ∧ 2 < c.right ∧ c.TransferBounds tortoise ∧
      z₂^2 + c.rate^2 ≤ min (radialV .scalar l c.left) (radialV .scalar l c.right)) :
    Γ F .scalar l z ≤ 8*z^2/(forbiddenTransfer cells 1 0)^2 :=
  gamma_forbiddenMesh_of_unimodal F .scalar l (fun h => (h rfl).elim) hz hzz
    cells hC horder hcells (radialV_scalar_unimodal l)

end QG.Scalar.Barriers
