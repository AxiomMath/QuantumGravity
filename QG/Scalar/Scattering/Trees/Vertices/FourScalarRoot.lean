import QG.Scalar.Scattering.Trees.Vertices.WardQuarticDensity

/-! The four-leg action equals the scalar Euler coefficient with one label removed. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering.WardJet
open ScalarModel WardFrame

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 2000000 in
theorem quartic_density_scalar_root (k : ι → Four) (l : ι) (α half : ℂ)
    (hcard : Fintype.card ι = 4) (htop : ∀ i, derivativeMultiplier k Finset.univ i = 0)
    (hhalf : (constant half : WardJet ι) + constant half = 1)
    {g h : Tensor (WardJet ι)} {φ V : WardJet ι}
    (hsg : gᵀ = g) (hg : h * g = 1) (gh : g * h = 1)
    (hv : V * V = -g.det)
    (hg₁ : matrixAtSlot {l} g = 0)
    (hφ : ∀ A, (omitLabel l φ - φ) A = if A = {l} then -1 else 0)
    (hE : ∀ B : Finset ι, B.card ≤ 2 → ∀ i j,
      (momentumFrame k).metricEuler (constant α) (constant half) V g h φ i j B = 0) :
    (momentumFrame k).density (constant α) (constant half) g h φ V Finset.univ =
      (V * (momentumFrame k).box h ((momentumFrame k).connection (constant half) g h) φ)
        (Finset.univ.erase l) := by
  let P := omitLabel l
  let D := momentumFrame k
  let g' := g.map P
  let h' := h.map P
  let φ' := P φ
  let V' := P V
  let E := D.metricEuler (constant α) (constant half) V g h φ
  let F := V * D.box h (D.connection (constant half) g h) φ
  have hsg' : g'ᵀ = g' := by
    apply Matrix.ext
    intro i j
    change P (g j i) = P (g i j)
    exact congrArg P (congrArg (fun M : Tensor (WardJet ι) => M i j) hsg)
  have hsh := inverse_is_symmetric hsg gh
  have hg' : h' * g' = 1 := by
    change P.mapMatrix h * P.mapMatrix g = 1
    rw [← map_mul, hg, map_one]
  have gh' : g' * h' = 1 := mul_eq_one_comm.mp hg'
  have hv' : V' * V' = -g'.det := by
    change P V * P V = -(P.mapMatrix g).det
    rw [← map_mul, hv, map_neg, P.map_det]
  have hV : IsUnit V := by
    have hd : IsUnit g.det := isUnit_iff_exists_inv.mpr
      ⟨h.det, by rw [← Matrix.det_mul, gh, Matrix.det_one]⟩
    apply isUnit_of_mul_isUnit_left (y := V)
    rw [hv]
    exact hd.neg
  have hpg : g'.map P = g.map P := by
    ext i j : 1
    exact omitLabel_idempotent l (g i j)
  have hph : h'.map P = h.map P := by
    ext i j : 1
    exact omitLabel_idempotent l (h i j)
  have hpφ : P φ' = P φ := omitLabel_idempotent l φ
  have hpV : P V' = P V := omitLabel_idempotent l V
  have hvar := density_variation k l α half hhalf hsg hsg' hsh hg gh hg' gh' hV hv hv' hpg hph hpφ hpV
  have hsTop : D.density (constant α) (constant half) g' h' φ' V' Finset.univ = 0 := by
    change D.density _ _ (g.map (omitLabel l)) (h.map (omitLabel l))
      (omitLabel l φ) (omitLabel l V) Finset.univ = 0
    rw [omitCoordinate_density l k α half hhalf hsg hg gh, omitLabel_apply]
    simp
  have hmetric (i j : Index) : (E i j * (g' - g) i j) Finset.univ = 0 := by
    rw [mul_comm]
    apply quartic_product_zero hcard ((tensorSupportedAt_iff l _ _).mp hpg i j)
    · rw [Matrix.sub_apply, sub_apply]
      change omitLabel l (g i j) {l} - g i j {l} = 0
      rw [omitLabel_apply, ite_eq_left (Finset.mem_singleton_self l)]
      have he := congrArg (fun M : CTensor => M i j) hg₁
      change g i j {l} = 0 at he
      rw [he, sub_zero]
    · exact fun B hB => hE B hB i j
  have hscalar : ((φ' - φ) * F) Finset.univ = -F (Finset.univ.erase l) := by
    rw [mul_apply]
    unfold jetMul
    simp only [φ', P, hφ]
    rw [Finset.sum_eq_single_of_mem {l} (Finset.mem_powerset.mpr (Finset.subset_univ _))]
    · simp only [ite_true, neg_one_mul, Finset.sdiff_singleton_eq_erase]
    · intro B _ hB
      simp [hB]
  have hvarTop := congrArg (fun f : WardJet ι => f Finset.univ) hvar
  change (D.density _ _ g' h' φ' V' - D.density _ _ g h φ V) Finset.univ = _ at hvarTop
  simp only [sub_apply, hsTop, zero_sub, add_apply, sum_apply, momentumFrame_diff, jetD,
    htop, zero_mul, Finset.sum_const_zero, add_zero, contract_entries] at hvarTop
  change -D.density _ _ g h φ V Finset.univ =
    (∑ i, ∑ j, (E i j * (g' - g) i j) Finset.univ) + ((φ' - φ) * F) Finset.univ at hvarTop
  simpa only [hmetric, hscalar, Finset.sum_const_zero, zero_add, neg_inj] using hvarTop

end QG.Scalar.Scattering.WardJet
