import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellFourier
import QG.Scalar.Scattering.Products.FieldBlockTransport
import QG.Scalar.Scattering.LateTime.Waves.FieldMany
import QG.Scalar.Scattering.Transport.FieldPairEnergy

/-! Positive field phases on a row at fixed spatial total. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel

private theorem late_spatial_transport (c : Constants) {a b n g : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) {π : SignedPhasePartition (a+n)}
    (hπ : FieldBlocks g π) (hg : 2 ≤ g) (X : Finset (Fin (a+n)) × Bool)
    (hX : X ∈ π) (hall : ∀ j : Fin a, j.castAdd n ∈ X.1) :
    ∃ ρ : SignedPhasePartition (b+n), FieldMany ρ ∧
      ∀ (k : Shell a) (v : Shell b) (w : Shell n), (∑ i, k i) = ∑ i, v i →
        ∀ t, signedPhaseFactor c π t (Fin.append k w) =
          signedPhaseFactor c ρ t (Fin.append v w) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = 2+a' := ⟨a-2, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = 2+b' := ⟨b-2, by omega⟩
  obtain ⟨ρ, hρ, hsplit, hE⟩ := fieldOneTransport c (b := b') hπ X hX hall
  refine ⟨ρ, ⟨g, hρ, hg, hsplit⟩, fun k v w h t => ?_⟩
  have htotal : (total (c.hbar • k)).2 = (total (c.hbar • v)).2 := by
    simp only [total, Prod.snd_sum, nullVec, Pi.smul_apply, ← Finset.smul_sum, h]
  have he := hE (c.hbar • k) (c.hbar • v) w htotal
  rw [inv_smul_smul₀ c.quantum.ne', inv_smul_smul₀ c.quantum.ne'] at he
  rw [signedPhaseFactor, signedPhaseFactor, he]

/-- At fixed active spatial total the phase either transports to the new
occupation, or varies along one Cartesian leg through two shifted norms. -/
theorem late_spatial_phase (c : Constants) {m l n : ℕ} (hm : 0 < m) (hl : 0 < l)
    {π : SignedPhasePartition (m+1+n)} (hp : FieldMany π) :
    (∃ ρ : SignedPhasePartition (l+1+n), FieldMany ρ ∧
      ∀ (k : Shell (m+1)) (v : Shell (l+1)) (w : Shell n), (∑ i, k i) = ∑ i, v i →
        ∀ t, signedPhaseFactor c π t (Fin.append k w) =
          signedPhaseFactor c ρ t (Fin.append v w)) ∨
    ∃ i : Fin m, ∀ (P : Space3) (w : Shell n) (k : Shell m),
      ∃ (q : Space3 × Space3) (d : ℝ), ∀ y : Space3,
        let v := Fin.append (trialWaveVectorChart m (P, Function.update k i y)) w
        ‖q.1+y‖ ≤ ∑ j, ‖v j‖ ∧
          ∀ t, signedPhaseFactor c π t v = cis (-t*d)*cis (-t*(‖q.1+y‖+‖q.2+y‖)) := by
  classical
  obtain ⟨g, hπ, hg, _⟩ := hp
  let J := (Fin.last m).castAdd n
  obtain ⟨C, ⟨hC, hJ⟩, _⟩ := hπ.1.2.1 J
  by_cases hall : ∀ j : Fin (m+1), j.castAdd n ∈ C.1
  · exact Or.inl (late_spatial_transport c (by omega) (by omega) hπ hg C hC hall)
  have hsep : ∃ i : Fin m, i.castSucc.castAdd n ∉ C.1 := by
    by_contra! hh
    exact hall (Fin.lastCases hJ hh)
  obtain ⟨i, hi⟩ := hsep
  let I := i.castSucc.castAdd n
  obtain ⟨B, ⟨hB, hI⟩, _⟩ := hπ.1.2.1 I
  have hBC : B.1 ≠ C.1 := fun h => hi (h ▸ hI)
  have hBp : (B.1, false) ∈ π := by rwa [← hπ.2.1 B hB]
  have hCp : (C.1, false) ∈ π := by rwa [← hπ.2.1 C hC]
  refine Or.inr ⟨i, fun P w k => ?_⟩
  let V (y : Space3) := Fin.append (trialWaveVectorChart m (P, Function.update k i y)) w
  let R := P - ∑ j ∈ Finset.univ.erase i, k j
  have hCast (y : Space3) (j : Fin m) : V y (j.castSucc.castAdd n) = Function.update k i y j := by
    change Fin.append (Fin.snoc (Function.update k i y)
      (P - ∑ j, Function.update k i y j)) w (j.castSucc.castAdd n) = _
    simp only [Fin.append_left, Fin.snoc_castSucc]
  have hAtI (y : Space3) : V y I = y := (hCast y i).trans (Function.update_self i y k)
  have hAtJ (y : Space3) : V y J = R - y := by
    change Fin.append (Fin.snoc (Function.update k i y)
      (P - ∑ j, Function.update k i y j)) w ((Fin.last m).castAdd n) = _
    rw [Fin.append_left, Fin.snoc_last, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      Function.update_self]
    have hsum : (∑ j ∈ Finset.univ.erase i, Function.update k i y j) =
        ∑ j ∈ Finset.univ.erase i, k j := by
      exact Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    rw [hsum]
    dsimp only [R]
    abel
  have hFixed (y : Space3) (j : Fin (m+1+n)) (hi' : j ≠ I) (hj : j ≠ J) : V y j = V 0 j := by
    revert hi' hj
    refine Fin.addCases (fun s => ?_) (fun s _ _ => ?_) j
    · refine Fin.lastCases ?_ (fun h => ?_) s
      · intro _ h
        exact (h rfl).elim
      · intro hI' _
        have hne : h ≠ i := fun he => hI' (he ▸ rfl)
        rw [hCast, hCast, Function.update_of_ne hne, Function.update_of_ne hne]
    · simp only [V, Fin.append_right]
  obtain ⟨hDisj, D, hE⟩ := fieldPairEnergy c hπ hBp hCp hBC I J hI hJ (c.hbar • V 0)
  let A := ∑ j ∈ B.1.erase I, V 0 j
  let F := ∑ j ∈ C.1.erase J, V 0 j
  have hJB : J ∉ B.1 := fun h => Finset.disjoint_left.mp hDisj h hJ
  refine ⟨(A, -(R+F)), D/c.hbar, fun y => ?_⟩
  change ‖A+y‖ ≤ ∑ j, ‖V y j‖ ∧
    ∀ t, signedPhaseFactor c π t (V y) = cis (-t*(D/c.hbar)) * cis (-t*(‖A+y‖+‖-(R+F)+y‖))
  constructor
  · have hsum : (∑ j ∈ B.1.erase I, V y j) = A :=
      Finset.sum_congr rfl fun j hj => hFixed y j (Finset.ne_of_mem_erase hj)
        (fun he => hJB (he ▸ Finset.mem_of_mem_erase hj))
    have hBsum : (∑ j ∈ B.1, V y j) = A + y := by
      rw [← Finset.sum_erase_add _ _ hI, hsum, hAtI]
    calc
      ‖A+y‖ = ‖∑ j ∈ B.1, V y j‖ := congrArg norm hBsum.symm
      _ ≤ ∑ j ∈ B.1, ‖V y j‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖V y j‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => norm_nonneg _
  · intro t
    have he := hE (c.hbar • V y) (fun j hi' hj => congrArg (c.hbar • ·) (hFixed y j hi' hj))
    rw [inv_smul_smul₀ c.quantum.ne'] at he
    simp only [Pi.smul_apply, ← Finset.smul_sum, ← smul_add, norm_smul, Real.norm_eq_abs,
      abs_of_pos c.quantum] at he
    change signedPhaseEnergy c π (V y) = D + (c.hbar * ‖V y I + A‖ + c.hbar * ‖V y J + F‖) at he
    rw [hAtI, hAtJ, add_comm y A, show R-y+F = -(-(R+F)+y) by abel, norm_neg] at he
    have hArg :
        -(t / c.hbar) * (D + (c.hbar * ‖A+y‖ + c.hbar * ‖-(R+F)+y‖)) =
          -t*(D/c.hbar) + -t*(‖A+y‖+‖-(R+F)+y‖) := by
      field_simp [c.quantum.ne']
      ring
    rw [signedPhaseFactor, he, hArg]
    simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

end QG.Scalar.Scattering
