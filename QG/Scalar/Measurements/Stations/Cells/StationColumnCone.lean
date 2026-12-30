import QG.Scalar.Measurements.Stations.Cells.StationColumnTaylor
import QG.Scalar.Measurements.Stations.Cells.StationColumnAdvanced
import QG.Scalar.Measurements.Stations.Waves.StationWavePatch
import QG.Scalar.Measurements.Stations.Cells.StationCellZeroTimeJoint

/-! Classical realization of the polar trace on the closed cone. -/

noncomputable section

open Filter Set Matrix
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem columnOperator_sub (A V : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {W Z : ℝ × ℝ → Fin 2 → ℝ} {p : ℝ × ℝ}
    (hW : ContDiffAt ℝ 2 W p) (hZ : ContDiffAt ℝ 2 Z p) :
    stationPolarOperator A V (fun q => W q - Z q) p =
      stationPolarOperator A V W p - stationPolarOperator A V Z p := by
  let D (v : ℝ × ℝ) (F : ℝ × ℝ → Fin 2 → ℝ) (q : ℝ × ℝ) := fderiv ℝ F q v
  let T (q : ℝ × ℝ) := W q - Z q
  have hNear : ∀ᶠ q in 𝓝 p, ∀ v, D v T q = D v W q - D v Z q := by
    filter_upwards [hW.eventually (by decide),hZ.eventually (by decide)] with q hw hz
    intro v
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ) => L v)
      (fderiv_fun_sub (hw.differentiableAt (by decide)) (hz.differentiableAt (by decide)))
  have hDiff {F : ℝ × ℝ → Fin 2 → ℝ} (hF : ContDiffAt ℝ 2 F p) (v : ℝ × ℝ) :
      DifferentiableAt ℝ (D v F) p :=
    ((hF.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt_one
  have hFirst (v : ℝ × ℝ) : D v T p = D v W p - D v Z p := hNear.self_of_nhds v
  have hSecond (v : ℝ × ℝ) : D v (D v T) p = D v (D v W) p - D v (D v Z) p := by
    have he : D v T =ᶠ[𝓝 p] fun q => D v W q - D v Z q := hNear.mono fun q h => h v
    change fderiv ℝ (D v T) p v = _
    rw [he.fderiv_eq (𝕜 := ℝ),fderiv_fun_sub (hDiff hW v) (hDiff hZ v)]
    rfl
  have hOp (F : ℝ × ℝ → Fin 2 → ℝ) :
      stationPolarOperator A V F p = QG.Scalar.Laboratory.facePolarWaveAt (A p) (V p)
        (F p) (D (1,0) F p) (D (0,1) F p) (D (1,0) (D (1,0) F) p) (D (0,1) (D (0,1) F) p) := rfl
  change stationPolarOperator A V T p = _
  simp only [hOp,hFirst,hSecond,T]
  funext i
  simp only [QG.Scalar.Laboratory.facePolarWaveAt,mulVec_sub,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul]
  ring

theorem stationColumnCone (n : ℕ) {b : ℝ} (hb : 0 < b)
    {Ω : Set (ℝ × ℝ)} (ho : IsOpen Ω)
    (hΩ : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 → p ∈ Ω)
    {A Q L V : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) Ω)
    (hQ : ∀ i j, ContDiffOn ℝ ∞ (fun p => Q p i j) Ω)
    (heq : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
      L p = A p ∧ V p = ((n:ℝ)*(n+1)/p.2^2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Q p)
    {G : Fin 2 → ℝ → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (G i))
    (hs : ∃ e > (0:ℝ), ∀ i, ∀ x : ℝ, x < e → G i x = 0) :
    ∃ T : ℝ × ℝ → Fin 2 → ℝ,
      (∀ s ∈ Icc 0 b, ContDiffAt ℝ 1 T (s,0) ∧ T (s,0) = 0) ∧
      (∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
        ContDiffAt ℝ 2 T p ∧ stationPolarOperator L V T p = 0) ∧
      ∀ i, ∀ r ∈ Icc 0 b, T (b-r,r) i = G i r := by
  obtain ⟨e,he,hOff⟩ := hs
  obtain ⟨χ,hχ,hχc,_,hOne,hExtend⟩ := stationWavePatch ho hΩ
  let A' (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun i j => χ p * A p i j
  let Q' (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun i j => χ p * Q p i j
  let a (p : ℝ × ℝ) := (n:ℝ)*(n+1)/p.2^2
  let V' (p : ℝ × ℝ) := a p • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Q' p
  have hA' (i j : Fin 2) : ContDiff ℝ ∞ (fun p => A' p i j) ∧
      HasCompactSupport (fun p => A' p i j) := hExtend _ (hA i j)
  have hQ' (i j : Fin 2) : ContDiff ℝ ∞ (fun p => Q' p i j) ∧
      HasCompactSupport (fun p => Q' p i j) := hExtend _ (hQ i j)
  have hV' (i j : Fin 2) (p : ℝ × ℝ) (hp : 0 < p.2) : ContDiffAt ℝ ∞ (fun q => V' q i j) p := by
    have ha : ContDiffAt ℝ ∞ a p :=
      contDiffAt_const.div (contDiffAt_snd.pow 2) (pow_ne_zero 2 hp.ne')
    change ContDiffAt ℝ ∞ (fun q => a q * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j + Q' q i j) p
    exact (ha.mul contDiffAt_const).add (hQ' i j).1.contDiffAt
  obtain ⟨W,g,hW,hg',hAxis,hAway,hTrace,hJet,hRes⟩ :=
    stationColumnTaylor (b := b) he (fun i j p _ => (hA' i j).1.contDiffAt) hV' hg hOff
  let f (i : Fin 2) (p : ℝ × ℝ) := χ p * stationCellPhysicalSource b (g i) p
  have hf (i : Fin 2) : ContDiff ℝ 2 (f i) ∧ HasCompactSupport (f i) :=
    ⟨(hχ.of_le (by simp)).mul (stationCellZeroTime_joint (hg' i) (hJet i)).2,hχc.mul_right⟩
  have hfNeg (i : Fin 2) (p : ℝ × ℝ) (hp : p.2 < 0) : f i p = 0 := by
    simp [f,stationCellPhysicalSource,stationCellZeroTime,hAway i (p.1+p.2,p.2) (hp.trans he)]
  have hfFuture (i : Fin 2) (p : ℝ × ℝ) (hp : b ≤ p.1+p.2) : f i p = 0 := by
    simp [f,stationCellPhysicalSource,stationCellZeroTime,not_lt.mpr hp]
  obtain ⟨Z,hZ,hAxisZ,hFuture⟩ := stationColumnAdvanced n hb hf
    (fun i j => ⟨(hA' i j).1.of_le (by simp),(hA' i j).2⟩)
    (fun i j => ⟨(hQ' i j).1.of_le (by simp),(hQ' i j).2⟩) hfNeg hfFuture
  refine ⟨fun p => W p-Z p,?_,?_,?_⟩
  · intro s h
    obtain ⟨hReg,hZero⟩ := hAxisZ s h.1
    refine ⟨(hW.contDiffAt.of_le (by simp)).sub hReg,?_⟩
    change W (s,0) - Z (s,0) = 0
    rw [hAxis s,hZero,sub_zero]
  · intro p ht hp hx
    have hp' : p.2 ≤ b-0 := by linarith only [ht,hp]
    have hWp : ContDiffAt ℝ 2 W p := hW.contDiffAt.of_le (by simp)
    obtain ⟨hZp,hEq⟩ := hZ p ht hp' hx
    have hχp : χ p = 1 := (hOne p ht hp hx.le).eq_of_nhds
    have hAeq : A' p = A p := by ext i j; simp only [A',hχp,one_mul]
    have hQeq : Q' p = Q p := by ext i j; simp only [Q',hχp,one_mul]
    obtain ⟨hLeq,hVeq⟩ := heq p ht hp hx
    have hCoeffs : stationPolarOperator L V (fun q => W q-Z q) p =
        stationPolarOperator A' V' (fun q => W q-Z q) p := by
      simp only [stationPolarOperator,hLeq,hAeq,hVeq,V',a,hQeq]
    have hForcing (i : Fin 2) : f i p = g i (p.1+p.2,p.2) := by
      rcases hp.lt_or_eq with hlt | heq
      · simp [f,stationCellPhysicalSource,stationCellZeroTime,hχp,hlt]
      · have hZero : g i (b,p.2) = 0 := by
          simpa only [iteratedDeriv_zero] using hJet i 0 (by decide) p.2
        simp [f,stationCellPhysicalSource,stationCellZeroTime,heq,hZero]
    refine ⟨hWp.sub hZp,?_⟩
    rw [hCoeffs,columnOperator_sub A' V' hWp hZp]
    funext i
    change stationPolarOperator A' V' W p i - stationPolarOperator A' V' Z p i = 0
    rw [hRes,hEq i,hForcing,sub_self]
  · intro i r hr
    have hz : Z (b-r,r) = 0 := hFuture (b-r,r) (sub_nonneg.mpr hr.2) (by simp) hr.1
    change W (b-r,r) i - Z (b-r,r) i = G i r
    rw [hz,Pi.zero_apply,sub_zero,hTrace]

end QG.Scalar.Measurements.Stations
