import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkPath
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkLimit
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkTrial
import QG.Scalar.Scattering.Trees.Vertices.FastFiveLimit

/-! The diagonal path misses the hard supports. For both connected
paths the exact terminal clock cancels before testing the output. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields

variable {c : Constants} {P Q : Set (Shell 2)} {F : Set (Sector 2)}
    {a : ℕ → ℝ} {t : ℕ → Dates} {u v : ℕ → Sector 2}

private theorem diagonal_zero (hard : Hard P Q) {u v : Sector 2}
    (hu : supported P u) (hv : supported Q v) (τ : Equiv.Perm (Fin 2))
    (l : Spins 2) {f : Shell 2 → ℂ}
    (h : ∀ q, (∀ π : Equiv.Perm (Fin 2), cartesian c u (q ∘ π) = 0) → f q = 0) :
    (∫ q : Shell 2, conj (cartesian c v (q ∘ τ) l) * f q) = 0 := by
  obtain ⟨ho,ho'⟩ := hard_cartesian c hard hu hv
  have hperm (π : Equiv.Perm (Fin 2)) :=
    (shell_perm_preserving π).quasiMeasurePreserving.ae (softMark_supported hu ho).2
  apply integral_eq_zero_of_ae
  filter_upwards [ae_all_iff.mpr hperm,
    (shell_perm_preserving τ).quasiMeasurePreserving.ae (softMark_supported hv ho').2] with q hq hv'
  by_cases hQ : c.hbar • (q ∘ τ) ∈ Q
  · suffices f q = 0 by rw [this,mul_zero,Pi.zero_apply]
    refine h q fun π => hq π ?_
    intro hP
    exact hard_no_shared_leg le_rfl le_rfl (hard_permutedShellSet hard)
      (p := c.hbar • q) (q := c.hbar • q) ⟨π,hP⟩ ⟨τ,hQ⟩ rfl 0 0 rfl
  · simp [hv' hQ]

private theorem unpermute (π : Equiv.Perm (Fin 2)) (f g : Shell 2 → ℂ) :
    (∫ q : Shell 2, conj (f q) * g (q ∘ π)) =
      ∫ q : Shell 2, conj (f (q ∘ π.symm)) * g q := by
  have hπ : MeasurePreserving (shellPermHomeomorph π) volume volume := by
    rw [show ⇑(shellPermHomeomorph π) = fun k : Shell 2 => k ∘ π from
      funext (shellPermHomeomorph_apply π)]
    exact shell_perm_preserving π
  have h := hπ.integral_comp (shellPermHomeomorph π).measurableEmbedding
    (fun q => conj (f (q ∘ π.symm)) * g q)
  simpa only [shellPermHomeomorph_apply,Function.comp_assoc,Equiv.self_comp_symm,
    Function.comp_id] using h

theorem softMark_branch (D : RareGapCut) (hard : Hard P Q)
    (hf : SmoothPackets c F P) (ht : fastDates a t) (ha : ∀ j, 0 < a j)
    (hu : ∀ j, u j ∈ F) (hv : ∀ j, supported Q (v j))
    (hn : ∀ j, normSector (cartesian c (v j)) ≤ 1) :
    let U := fun j => cartesian c (rescalePacket (a j) (u j))
    let V := fun j => cartesian c (rescalePacket (a j) (v j))
    let r := fun j => (t j).incoming
    let s := fun j => (t j).outgoing
    ∀ i w, FastTreeBranchFrom (fun _ => True) c D r s U 2 true (m := 2) i w →
      Tendsto (fun j => (∫ k, conj (labTimedSector (s j) (V j) k i) * w j k) /
        (a j : ℂ)^2) atTop (𝓝 0) := by
  intro U V r s i w h
  obtain ⟨π,z,he,hz⟩ := softMark_path h
  have hid (j) : (∫ k, conj (labTimedSector (s j) (V j) k i) * w j k) =
      ∫ k, conj (V j (k ∘ π.symm) i) * z j k := by
    simp_rw [softMarkStrip_test s V w,he]
    exact unpermute π (fun k => V j k i) (z j)
  simp_rw [hid]
  rcases hz with hret | ⟨cross,X,Y,r',s',l,σ,hr',rfl⟩
  · have hz' (j) := diagonal_zero (c := c) (hard_dilate hard (ha j))
      (supported_rescale (hf.1 _ (hu j)).1 (ha j)) (supported_rescale (hv j) (ha j))
      π.symm i (hret j)
    simpa only [V,hz',zero_div] using
      (tendsto_const_nhds (x := (0 : ℂ)) (f := atTop (α := ℕ)))
  · have hr : Tendsto (fun j => |a j * r' j|) atTop atTop := by
      obtain ⟨hin,hout⟩ := fastDates_both ht
      rcases hr' with rfl | rfl
      · exact tendsto_atTop_mono (fun j => neg_le_abs (a j * (t j).incoming))
          (tendsto_neg_atBot_atTop.comp hin)
      · exact tendsto_atTop_mono (fun j => le_abs_self (a j * (t j).outgoing)) hout
    exact softMark_entry_limit cross X Y D σ π.symm l i hard hf ht.1 ha hu hv hn r' s' hr

end QG.Scalar.Scattering
