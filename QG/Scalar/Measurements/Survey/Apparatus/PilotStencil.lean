import QG.Scalar.Laboratory.Controls.MainPilotGrid

/-! The rigid stencil matrix is unchanged by physical cell placement. -/

noncomputable section

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Lab QG.Canonical.CellPatterns

private theorem partialD_dilated {f g : Test} {p : Space3} {d A : ℝ}
    (he : ∀ y, f y = A * g (d⁻¹ • (y - p))) (l : Axis) (y : Space3) :
    partialD f l y = A * d⁻¹ * partialD g l (d⁻¹ • (y - p)) := by
  have hMap := ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const p).const_smul d⁻¹
  have hg := (g.differentiable (d⁻¹ • (y - p))).hasFDerivAt
  have h := ((hg.comp y hMap).const_mul A).fderiv
  change fderiv ℝ (fun y => A * g (d⁻¹ • (y - p))) y = _ at h
  have hf : (f : Space3 → ℝ) = fun y => A * g (d⁻¹ • (y - p)) := funext he
  rw [partialD, hf, h]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, partialD]
  ring

private theorem rigidRate_dilated {f g : Slice} {p : Space3} {d : ℝ}
    (h : Dilated f g p d) (a : Rigid) (i k : Axis) (y : Space3) :
    rigidRate p d f.1 a i k y =
      d ^ (-3 / 2 : ℝ) * rigidRate 0 1 g.1 a i k (d⁻¹ • (y - p)) := by
  let z := d⁻¹ • (y - p)
  let A := d ^ (-3 / 2 : ℝ)
  let v := axis ⟨a.val % 3, by omega⟩
  let B : Mat3 := if a.val < 3 then 0 else crossOp v
  let F : Mat3 := Matrix.of fun l m => f.1.val l m y
  let G : Mat3 := Matrix.of fun l m => g.1.val l m z
  let u := if a.val < 3 then d • v else WithLp.toLp 2 (B.mulVec (y - p))
  let u₀ := if a.val < 3 then (1 : ℝ) • v else WithLp.toLp 2 (B.mulVec (z - 0))
  change (B * F + F * B.transpose) i k - ∑ l, u l * partialD (f.1.val i k) l y =
    A * ((B * G + G * B.transpose) i k - ∑ l, u₀ l * partialD (g.1.val i k) l z)
  have hF : F = A • G := by
    ext l m
    exact (h.2 y).2 l m
  have hU : u = d • u₀ := by
    have hz : y - p = d • z := by dsimp [z]; rw [smul_inv_smul₀ h.1.ne']
    dsimp [u, u₀]
    split_ifs with ht
    · rw [one_smul]
    · rw [sub_zero]
      change WithLp.toLp 2 (B.mulVec (y - p).ofLp) = _
      rw [hz]
      change WithLp.toLp 2 (B.mulVec (d • z.ofLp)) = _
      rw [Matrix.mulVec_smul]
      rfl
  have hTerm (l : Axis) : u l * partialD (f.1.val i k) l y =
      A * (u₀ l * partialD (g.1.val i k) l z) := by
    rw [hU, PiLp.smul_apply, smul_eq_mul,
      partialD_dilated (fun y => (h.2 y).2 i k)]
    change d * u₀ l * (A * d⁻¹ * partialD (g.1.val i k) l z) = _
    field_simp [h.1.ne']
  rw [hF, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.smul_apply, smul_eq_mul]
  simp_rw [hTerm, ← Finset.mul_sum, mul_sub]

/-- A physical pilot has the same rigid rate matrix and control constant as
its unit-cell preset. This holds at every center and positive scale. -/
theorem printed_of_dilated {ι κ : Type} {F : ι → Slice} {G : κ → Slice}
    {L : Pilot ι} {K : Pilot κ} {p : Space3} {d C : ℝ}
    (hL : Function.Injective L) (hK : printed G K 0 1 C)
    (hPlacement : ∀ j, Dilated (F (L j)) (G (K j)) p d) :
    printed F L p d C := by
  obtain ⟨_, hPure, M, hBound, hRate⟩ := hK
  refine ⟨hL, fun j => ⟨?_, ?_⟩, M, hBound, ?_⟩
  · ext y
    rw [(hPlacement j).2 y |>.1, (hPure j).1]
    simp
  · have hs : SliceSupport (G (K j)) (Metric.ball 0 0.4) := by
      simpa only [mul_one] using (hPure j).2
    simpa only [smul_zero, add_zero, mul_comm d] using
      dilated_sliceSupport (hPlacement j) hs
  · intro a i k y
    rw [rigidRate_dilated (hPlacement 0), hRate, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [(hPlacement ⟨j.val + 1, by omega⟩).2 y |>.2 i k]
    ring

variable {ι : Type} [Fintype ι] {c : Constants} {x : Realized c} {w : Field x}
  {T : Installation w ι} {s : Program} {S : ℝ} {n : ℕ}

theorem MainPilotLayout.stencil_of_library (L : MainPilotLayout T s n) {D : Library}
    (preset : MainPilotSite n → Fin D.presets)
    (hPlacement : ∀ v j, Dilated (T.shapes (L.pilot v j)) (D.pattern (D.pilot (preset v) j))
      (v.center c s S) (c.length * cell S n))
    (hFresh : ∀ v j, L.pilot v j ∉ places (wiring T S n) s n) :
    stencil L.grid (wiring T S n) T.shapes s S D.control := by
  have hPrint (v : MainPilotSite n) :
      printed T.shapes (L.pilot v) (v.center c s S) (c.length * cell S n) D.control :=
    printed_of_dilated
      (fun _ _ h => congrArg Prod.snd (L.address.injective h)) (D.rigid (preset v)) (hPlacement v)
  have hSource : T.pilot s = L.pilot .source := L.source_eq
  refine ⟨?_, hPrint .terminal, fun i => hPrint (.relay i), ?_⟩
  · rw [hSource]
    exact hPrint .source
  · change Disjoint (Set.range (T.pilot s) ∪ Set.range (L.pilot .terminal) ∪
      ⋃ i, Set.range (L.pilot (.relay i))) (places (wiring T S n) s n)
    rw [hSource]
    apply Set.disjoint_left.mpr
    rintro _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | hRelay) hk
    · exact hFresh .source j hk
    · exact hFresh .terminal j hk
    · obtain ⟨i, j, rfl⟩ := Set.mem_iUnion.mp hRelay
      exact hFresh (.relay i) j hk

end QG.Scalar.Laboratory
