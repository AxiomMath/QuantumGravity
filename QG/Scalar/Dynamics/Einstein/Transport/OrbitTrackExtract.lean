import QG.Scalar.Dynamics.Einstein.Transport.OrbitSuccessor

/-! `sp:II:dy:fit-theorem`. Select the finite family of signed waits one at a time,
retaining every earlier entrance and exit on the same indices. A shortened mark may require
empty steps. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open QG.Scalar.Geometry (TangentBound xNorm_nonneg xNorm_zero xNorm_add_le xNorm_eq_of_ae x_zero)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_sub_le_add xNorm_zero_eq_normAmp amplitude_norm_of_X)
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {U : Set History}
    {L : ℕ → ℝ} {d h : ℕ → History} {y z : ℕ → Amp}

open QG.Scalar.Geometry (tangentId)

variable {T : History → Tangent} {f : Factors x} {A : Shear c} {S : Sectors x.H}

/-- Initial displaced comparison at the vacuum, including the empty word. -/
def OrbitOpening (f : Factors x) (A : Shear c) (S : Sectors x.H) : Prop :=
  ∀ {L : ℕ → ℝ}, Tendsto L atTop atTop → ∀ hl : ∀ n, 0 < L n,
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (p : ℕ → Amp) (V : ℕ → Tangent),
      FittedCentre c (L ∘ φ) p ∧ Tendsto (fun n => normAmp (p n)) atTop (𝓝 0) ∧
      RegularCut f A S (fun n => hl (φ n)) (fun _ => 0) p V

/-- Only the last prefix has to satisfy the additional propagation
predicate. After restriction the earlier comparisons already suffice. -/
theorem orbit_track_extract (start : OrbitOpening f A S)
    {N : ℕ} (hLen : ∀ n, (h n).length ≤ N) (hL : Tendsto L atTop atTop)
    (hl : ∀ n, 0 < L n) (P : (ℕ → ℕ) → ℕ → (ℕ → Amp) → Prop)
    (hZero : ∀ φ, StrictMono φ → P φ 0 (fun _ => 0))
    (hNext : ∀ φ, StrictMono φ → ∀ i < N, ∀ y, P φ i y →
      OrbitFit c (L ∘ φ) y (fun n => Canonical.follow e ((h (φ n)).take i)) →
      ∀ p V, RegularCut f A S (fun n => hl (φ n)) y p V →
      TerminalOrbit e f S (L ∘ φ) (fun n => (h (φ n)).take i) p →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ z : ℕ → Amp, P (φ ∘ ψ) (i+1) z ∧
        OrbitSuccessor e T f A S (L := L ∘ φ ∘ ψ) (fun n => hl (φ (ψ n))) (h ∘ φ ∘ ψ) i
          ((fun n => y n + energyData c ((h (φ n))[i]?.getD (0,0)).1) ∘ ψ) z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      RegularTrack e T f A S N (L := L ∘ φ) (fun n => hl (φ n)) (h ∘ φ)
        (TerminalOrbit e f S (L ∘ φ) (h ∘ φ)) := by
  have track (j : ℕ) (hj : j ≤ N) :
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (y p : ℕ → ℕ → Amp) (V : ℕ → ℕ → Tangent),
        (∀ n, y 0 n = 0) ∧ P φ j (y j) ∧
        (∀ i ≤ j, OrbitFit c (L ∘ φ) (y i) (fun n => Canonical.follow e ((h (φ n)).take i)) ∧
          RegularCut f A S (fun n => hl (φ n)) (y i) (p i) (V i)) ∧
        (∀ i < j, OrbitSegment T f A S (fun n => hl (φ n)) (h ∘ φ) i
          (fun n => y i n + energyData c ((h (φ n))[i]?.getD (0,0)).1)
          (y (i+1)) (p (i+1)) (V (i+1))) ∧
        TerminalOrbit e f S (L ∘ φ) (fun n => (h (φ n)).take j) (p j) := by
    induction j with
    | zero =>
      obtain ⟨φ,hφ,p,V,hp,hp₀,hCut⟩ := start hL hl
      refine ⟨φ,hφ,fun _ _ => 0,fun _ => p,fun _ => V,fun _ => rfl,hZero φ hφ,
        ?_,fun i hi => (Nat.not_lt_zero i hi).elim,Or.inr ⟨hp,hp₀,?_⟩⟩
      · intro i hi
        have hi₀ : i = 0 := Nat.eq_zero_of_le_zero hi
        subst i
        exact ⟨OrbitFit.zero c (hL.comp hφ.tendsto_atTop),hCut⟩
      · simp only [List.take_zero,Canonical.follow,List.foldl_nil,normAmp_zero]
        exact tendsto_const_nhds
    | succ j ih =>
      obtain ⟨φ,hφ,y,p,V,hy₀,hP,hCuts,hSteps,hTerminal⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨ψ,hψ,z,hQ,hz,q,R,hCut,hStep,hRead⟩ :=
        hNext φ hφ j hj (y j) hP (hCuts j le_rfl).1 (p j) (V j) (hCuts j le_rfl).2 hTerminal
      let y' (i : ℕ) := if i = j+1 then z else y i ∘ ψ
      let p' (i : ℕ) := if i = j+1 then q else p i ∘ ψ
      let V' (i : ℕ) := if i = j+1 then R else V i ∘ ψ
      have hy {i : ℕ} (hi : i ≤ j) : y' i = y i ∘ ψ := ite_eq_right (by omega)
      have hp {i : ℕ} (hi : i ≤ j) : p' i = p i ∘ ψ := ite_eq_right (by omega)
      have hV {i : ℕ} (hi : i ≤ j) : V' i = V i ∘ ψ := ite_eq_right (by omega)
      have hy' : y' (j+1) = z := ite_eq_left rfl
      have hp' : p' (j+1) = q := ite_eq_left rfl
      have hV' : V' (j+1) = R := ite_eq_left rfl
      refine ⟨φ ∘ ψ,hφ.comp hψ,y',p',V',?_,?_,?_,?_,?_⟩
      · rw [hy (Nat.zero_le _)]
        exact fun n => hy₀ (ψ n)
      · rw [hy']
        exact hQ
      · intro i hi
        rcases Nat.eq_or_lt_of_le hi with rfl | hi
        · rw [hy',hp',hV']
          exact ⟨hz,hCut⟩
        · have hOld := Nat.le_of_lt_succ hi
          rw [hy hOld,hp hOld,hV hOld]
          exact ⟨(hCuts i hOld).1.subseq hψ,(hCuts i hOld).2.subseq hψ⟩
      · intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi
        · rw [hy le_rfl,hy',hp',hV']
          exact hStep
        · rw [hy hi.le,hy hi,hp hi,hV hi]
          exact (hSteps i hi).subseq hψ
      · rw [hp']
        exact hRead
  obtain ⟨φ,hφ,y,p,V,hy₀,_,hCuts,hSteps,hRead⟩ := track N le_rfl
  let _ : Nonempty Tangent := ⟨tangentId⟩
  unfold OrbitSegment at hSteps
  choose! q R W hSegment using hSteps
  refine ⟨φ,hφ,y,p,q,R,V,W,hy₀,fun i hi =>
    ⟨(hCuts i hi).1.fitted,(hCuts i hi).1.close 6,(hCuts i hi).2⟩,hSegment,?_⟩
  have hTake : (fun n => (h (φ n)).take N) = h ∘ φ :=
    funext fun n => List.take_of_length_le (hLen (φ n))
  rwa [hTake] at hRead

end QG.Scalar.Dynamics.Einstein
