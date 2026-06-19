import Foundation.mycode.basic

namespace LO.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* Peano]

#check Exp.exp
variable (m : ℕ) [Fact (1 ≤ m)]
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* Peano]
lemma sigma_succ_induction (m:ℕ) [Fact (1 ≤ m)]{P : V → Prop} (hP : 𝚺-[m]-Predicate P)
    (zero : P 0 ) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x := by
  intro a
  have : ∃ p < Exp.exp (a + 1), ∀ x ≤ a, x ∈ p ↔ P x := by
    simpa [lt_succ_iff_le] using finset_comprehension hP (a + 1)
  rcases this with ⟨p, _, hp⟩
  have : ∀ x ≤ a, x ∈ p := by
    intro x hx
    induction x using ISigma1.sigma1_succ_induction
    · clear hp zero succ
      definability
    case zero => simpa [hp] using zero
    case succ x ih =>
      have hx' : x ≤ a := le_trans le_self_add hx
      have : P x  := by simpa [hp x hx'] using ih hx'
      simpa [hp (x + 1) hx] using succ x this
  have := this a (by rfl)
  simpa [hp] using this

lemma pi_succ_induction (m:ℕ) [Fact (1 ≤ m)]{Q : V → Prop}(hQ : 𝚷-[m]-Predicate Q)
    (zero : Q 0) (succ : ∀ x, Q x → Q (x + 1)) : ∀ x, Q x := by
  haveI : V ⊧ₘ* 𝗜𝚺₁ := mod_ISigma_of_le (show 1 ≤ m from Fact.out)
  intro a
  have : ∃ q < Exp.exp (a + 1), ∀ x ≤ a, x ∈ q ↔ Q x := by
    simpa [lt_succ_iff_le] using finset_comprehension hQ (a + 1)
  rcases this with ⟨q, _, hq⟩
  have : ∀ x ≤ a, x ∈ q := by
    intro x hx
    induction x using ISigma1.sigma1_succ_induction
    · clear hq zero succ
      definability
    case zero => simpa [hq] using zero
    case succ x ih =>
      have hx' : x ≤ a := le_trans le_self_add hx
      have : Q x := by simpa [hq x hx'] using ih hx'
      simpa [hq (x + 1) hx] using succ x this
  have := this a (by rfl)
  simpa [hq] using this


#check HierarchySymbol.Semiformula
instance one_leq_two : Fact (1≤2):= by
 refine fact_iff.mpr ?_
 exact NeZero.one_le

instance one_le_three : Fact (1≤ 3) := by
 refine { out := ?_ }
 exact Nat.one_le_of_bodd rfl

instance one_le_six : Fact (1≤ 6) := by
 refine { out := ?_ }
 exact NeZero.one_le

instance one_le_four : Fact (1≤ 4) := by
 refine { out := ?_ }
 exact NeZero.one_le

lemma pi_to_sigma (φ:Semiformula ℒₒᵣ A 2)(hphi : Hierarchy 𝚷 (n:ℕ) φ) : Hierarchy 𝚺 (n+1) (Semiformula.ex φ) := by
 exact Hierarchy.sigma hphi

lemma sigma_to_pi (φ:Semiformula ℒₒᵣ A (k+1))(hphi : Hierarchy 𝚺 (n:ℕ) φ) : Hierarchy 𝚷 (n+1) (Semiformula.all φ) := by
 exact Hierarchy.pi hphi

lemma sigma_succ (φ:Semiformula ℒₒᵣ A (k))(hphi : Hierarchy 𝚺 (n:ℕ) φ) : Hierarchy 𝚺 (n+1) (φ) := by
  exact LO.FirstOrder.Arithmetic.Hierarchy.strict_mono hphi 𝚺 (lt_add_one n)

lemma pi_succ (φ:Semiformula ℒₒᵣ A (k))(hphi : Hierarchy 𝚷 (n:ℕ) φ) : Hierarchy 𝚷 (n+1) (φ) := by
  exact LO.FirstOrder.Arithmetic.Hierarchy.strict_mono hphi 𝚷 (lt_add_one n)

lemma pi_and_pi_sigma (n k : ℕ) (φ : Semisentence ℒₒᵣ k) (ψ :Semisentence ℒₒᵣ k)(hφ : Hierarchy 𝚷 n φ)(hψ : Hierarchy 𝚺 n ψ) :
 Hierarchy 𝚷 (n+1) (φ⋏ψ) := by
 have hp := LO.FirstOrder.Arithmetic.Hierarchy.strict_mono hφ 𝚷 (lt_add_one n)
 have hp2 := LO.FirstOrder.Arithmetic.Hierarchy.strict_mono hψ 𝚷 (lt_add_one n)
 exact Hierarchy.and hp hp2

lemma sigma_and_pi_sigma (n k : ℕ) (φ : Semisentence ℒₒᵣ k) (ψ :Semisentence ℒₒᵣ k)(hφ : Hierarchy 𝚷 n φ)(hψ : Hierarchy 𝚺 n ψ) :
 Hierarchy 𝚺 (n+1) (φ⋏ψ) := by
 have hp := LO.FirstOrder.Arithmetic.Hierarchy.strict_mono hφ 𝚺 (lt_add_one n)
 have hp2 := LO.FirstOrder.Arithmetic.Hierarchy.strict_mono hψ 𝚺 (lt_add_one n)
 exact Hierarchy.and hp hp2

lemma pi_and_sigma_pi (n k : ℕ) (φ : Semisentence ℒₒᵣ k) (ψ :Semisentence ℒₒᵣ k)(hφ : Hierarchy 𝚷 n φ)(hψ : Hierarchy 𝚺 n ψ) :
 Hierarchy 𝚷 (n+1) (ψ⋏φ) := by
 have hp := LO.FirstOrder.Arithmetic.Hierarchy.strict_mono hφ 𝚷 (lt_add_one n)
 have hp2 := LO.FirstOrder.Arithmetic.Hierarchy.strict_mono hψ 𝚷 (lt_add_one n)
 exact Hierarchy.and hp2 hp


lemma dummy_sigma_to_pi (φ:Semiformula ℒₒᵣ A (k))(hphi : Hierarchy 𝚺 (n:ℕ) φ) : Hierarchy 𝚷 (n+1) φ := by
  exact LO.FirstOrder.Arithmetic.Hierarchy.strict_mono hphi 𝚷 (lt_add_one n)

lemma dummy_pi_to_sigma (φ:Semiformula ℒₒᵣ A (k))(hphi : Hierarchy 𝚷 (n:ℕ) φ) : Hierarchy 𝚺 (n+1) φ := by
  exact LO.FirstOrder.Arithmetic.Hierarchy.strict_mono hphi 𝚺 (lt_add_one n)

omit [V ⊧ₘ* 𝗣𝗔] in
lemma dummy_sigma_to_pi_def {k m : ℕ}{P : (Fin k → V) → Prop} (h : 𝚺-[m].Definable fun w ↦ P w) : 𝚷-[m + 1].Definable fun v ↦ P v := by
 have h := h.definable
 cases h; expose_names
 have hier1 := w.hierarchy_sigma
 apply dummy_sigma_to_pi at hier1
 let φ := LO.FirstOrder.Arithmetic.HierarchySymbol.Semiformula.mkPi w.val hier1
 exists φ

omit [V ⊧ₘ* 𝗣𝗔] in
lemma dummy_pi_to_sigma_def {k m : ℕ}{P : (Fin k → V) → Prop} (h : 𝚷-[m].Definable fun w ↦ P w) : 𝚺-[m + 1].Definable fun v ↦ P v := by
 have h := h.definable
 cases h; expose_names
 have hier1 := w.hierarchy_pi
 apply dummy_pi_to_sigma at hier1
 let φ := LO.FirstOrder.Arithmetic.HierarchySymbol.Semiformula.mkSigma w.val hier1
 exists φ

omit [V ⊧ₘ* 𝗣𝗔] in
lemma sigma_succ_def {k m : ℕ}{P : (Fin k → V) → Prop} (h : 𝚺-[m].Definable fun w ↦ P w) : 𝚺-[m + 1].Definable fun v ↦ P v := by
 have h := h.definable
 cases h; expose_names
 have hier1 := w.hierarchy_sigma
 apply sigma_succ at hier1
 let φ := LO.FirstOrder.Arithmetic.HierarchySymbol.Semiformula.mkSigma w.val hier1
 exists φ

omit [V ⊧ₘ* 𝗣𝗔] in
lemma pi_succ_def {k m : ℕ}{P : (Fin k → V) → Prop} (h : 𝚷-[m].Definable fun w ↦ P w) : 𝚷-[m + 1].Definable fun v ↦ P v := by
 have h := h.definable
 cases h; expose_names
 have hier1 := w.hierarchy_pi
 apply pi_succ at hier1
 let φ := LO.FirstOrder.Arithmetic.HierarchySymbol.Semiformula.mkPi w.val hier1
 exists φ

theorem insert_induction' {P : V → Prop} (n:ℕ)(hP : Γ-[n]-Predicate P)
    (hempty : P ∅) (hinsert : ∀ a s, a ∉ s → P s → P (insert a s)) : ∀ s, P s :=
  InductionOnHierarchy.order_induction_sigma Γ n hP <| by
    intro s IH
    rcases eq_empty_or_nonempty s with (rfl | ⟨x, hx⟩)
    · exact hempty
    · simpa [insert_remove hx] using
        hinsert x (bitRemove x s) (by simp) (IH _ (bitRemove_lt_of_mem hx))
