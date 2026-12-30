import QG.Scalar.Scattering.Products.FieldGroupExcess
import QG.Scalar.Scattering.LateTime.Groups.LateGroupFloor

/-! A uniform late-date estimate on the leading number sector of a grouped action. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

/-- The leading component of the transported group is determined, up to a
uniform linear error, by the transported count-one factors. -/
theorem FieldGroupAction.late_leading {c : Constants} {x : Realized c}
    {S : Sectors x.H} {n : ℕ} {out : Bool} {Z : Unitary x.H x.H}
    (h : FieldGroupAction (x := x) S n out Z) (p : Packets x) (hF : x.F = S.fock c.hbar)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ C ≥ (0 : ℝ), ∀ (r : ℕ) (v : Fin n → x.H.E) (g : Fin n → Amp) (η : ℝ),
      0 < η → (∀ i, v i ∈ orderedLow S r) → (∀ i, orderedCount S 0 (v i) = 0) →
      (∀ i, Amplitude (g i)) → (∀ i, ‖p.single (g i)‖ ≤ K) →
      (∀ i, ‖orderedCount S 1 (Z (v i)) - p.single (g i)‖ ≤ η) → η ≤ 1 →
      ∀ᶠ t in times out,
        ‖orderedCount S n (Z (fieldNormalized (x := x) S r v t)) -
          x.F.free t (p.inject n (invariant c (productLabel g)))‖ ≤ C * η := by
  obtain ⟨B, hB, hBound⟩ := late_group_bound (x := x) S 1 n (K := K + 2) (by positivity)
  refine ⟨1 + 2 * B, by positivity, ?_⟩
  intro r v g η hη hv hv₀ hg hgK hOne hη₁
  obtain ⟨s, w, hw, hw₀, hFactor, hGroup⟩ := h r v hv hv₀ η hη
  have hContract (m : ℕ) (u : x.H.E) : ‖orderedCount S m u‖ ≤ ‖u‖ :=
    (fromSpectral (ShellObservable.number.spectral S)).toEvents.contract
      (measurableSet_singleton _) _
  let u (i : Fin n) := orderedCount S 1 (w i)
  let z (i : Fin n) := p.single (g i)
  have hClose (i : Fin n) : ‖u i - z i‖ ≤ 2 * η := by
    calc
      _ ≤ ‖u i - orderedCount S 1 (Z (v i))‖ + ‖orderedCount S 1 (Z (v i)) - z i‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ η + η := add_le_add (by
        rw [show u i = orderedCount S 1 (w i) from rfl, ← map_sub]
        exact (hContract 1 _).trans (hFactor i)) (hOne i)
      _ = _ := (two_mul η).symm
  have hz (i : Fin n) : ‖z i‖ ≤ K + 2 := (hgK i).trans (by linarith)
  have hu (i : Fin n) : ‖u i‖ ≤ K + 2 := by
    calc
      _ ≤ ‖u i - z i‖ + ‖z i‖ := by
        simpa only [sub_add_cancel] using norm_add_le (u i - z i) (z i)
      _ ≤ 2 * η + K := add_le_add (hClose i) (hgK i)
      _ ≤ _ := by linarith
  let a := Real.sqrt (n.factorial : ℝ)
  have ha₁ : 1 ≤ a := by
    have hn : 1 ≤ n.factorial := Nat.factorial_pos n
    exact Real.le_sqrt_of_sq_le (by simpa only [one_pow] using (show (1 : ℝ) ≤ n.factorial by
      exact_mod_cast hn))
  have ha : 0 < a := zero_lt_one.trans_le ha₁
  filter_upwards [hGroup] with t ht
  have hProj : ‖orderedCount S n (Z (fieldNormalized (x := x) S r v t)) -
      orderedCount S n (fieldNormalized (x := x) S s w t)‖ ≤ η := by
    have ht' : ‖Z (fieldGroup (x := x) S r v t) - fieldGroup (x := x) S s w t‖ ≤ η :=
      (norm_sub_rev _ _).le.trans ht
    rw [← map_sub]
    refine (hContract n _).trans ?_
    calc
      _ = a⁻¹ * ‖Z (fieldGroup (x := x) S r v t) - fieldGroup (x := x) S s w t‖ := by
        rw [show Z (fieldNormalized (x := x) S r v t) =
          a⁻¹ • Z (fieldGroup (x := x) S r v t) by
            simp only [fieldNormalized, a, ← Complex.coe_smul, map_smul]]
        change ‖a⁻¹ • Z (fieldGroup (x := x) S r v t) -
          a⁻¹ • fieldGroup (x := x) S s w t‖ = _
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
      _ ≤ _ := (mul_le_mul_of_nonneg_left ht' (inv_nonneg.mpr ha.le)).trans
        (mul_le_of_le_one_left hη.le (inv_le_one_of_one_le₀ ha₁))
  have hCount : orderedCount S n (fieldNormalized (x := x) S s w t) =
      fieldNormalized (x := x) S 1 u t := by
    unfold fieldNormalized
    rw [ContinuousLinearMap.map_smul_of_tower, fieldGroup_count_singletons S hF hw hw₀]
  have hTarget : fieldNormalized (x := x) S 1 z t =
      x.F.free t (p.inject n (invariant c (productLabel g))) := by
    change a⁻¹ • fieldGroup (x := x) S 1 (fun i => p.single (g i)) t = _
    rw [fieldGroup_singletons p S hF hg]
    exact inv_smul_smul₀ ha.ne' _
  have hLip := (hBound u hu t).2 z hz (2 * η) (by positivity) hClose
  rw [← hCount, hTarget] at hLip
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hProj hLip).trans_eq (by ring))

end QG.Scalar.Scattering
