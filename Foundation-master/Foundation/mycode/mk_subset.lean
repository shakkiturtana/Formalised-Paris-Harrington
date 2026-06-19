import Foundation.mycode.setminus
import Foundation.mycode.set
namespace LO.FirstOrder.Arithmetic
set_option linter.style.multiGoal false
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* Peano]
--if variable n that gets incremented is in some predefined set and π₂(n) is equal to some predefined constant, add n to a set.
noncomputable def insert_if_eq (p : V) : V := if (π₂ p) ∈ π₁(π₂ (π₁ p)) ∧ π₂ (π₂ p) = π₂ (π₂(π₁ p))  then pair (pair (insert (π₂ p) (π₁(π₁ p))) (π₂(π₁ p))) ((π₂ p)+1) else pair (π₁ p) ((π₂ p)+1)
-- insert incremented variable into set if predicate P holds.
noncomputable def insert_if (P:V→ V→ V→ Prop)(p : V) : V := if (π₂ p) ∈ π₁(π₂ (π₁ p)) ∧ P (π₂ (π₂ p)) (π₂ (π₂(π₁ p))) (π₁(π₂ (π₁ p)))  then pair (pair (insert (π₂ p) (π₁(π₁ p))) (π₂(π₁ p))) ((π₂ p)+1) else pair (π₁ p) ((π₂ p)+1)

variable {P : V → V → V → Prop}

lemma insert_if_iff (p p':V) : p' = insert_if P p ↔ (((π₂ p) ∈ π₁(π₂ (π₁ p)) ∧ P (π₂ (π₂ p)) (π₂ (π₂(π₁ p))) (π₁(π₂ (π₁ p)))) →  p' = pair (pair (insert (π₂ p) (π₁(π₁ p))) (π₂(π₁ p))) ((π₂ p)+1)) ∧ (¬((π₂ p) ∈ π₁(π₂ (π₁ p)) ∧ P (π₂ (π₂ p)) (π₂ (π₂(π₁ p))) (π₁(π₂ (π₁ p))))→ p'= pair (π₁ p) ((π₂ p)+1)) := by
 simp only [insert_if, and_imp, not_and]
 by_cases h : ((π₂ p) ∈ π₁(π₂ (π₁ p)) ∧ P (π₂ (π₂ p)) (π₂ (π₂(π₁ p))) (π₁(π₂ (π₁ p))))
 · rw[if_pos]
   · tauto
   · exact h
 · rw[if_neg]
   · tauto
   · exact h

def _root_.LO.FirstOrder.Arithmetic.insert_if_eqDef : 𝚺₀.Semisentence 2 := .mkSigma
 “p' p. ∃ a <⁺ p, ∃ i <⁺ p, !pairDef p a i ∧ ∃ A <⁺ a, ∃ d <⁺ a, !pairDef a A d ∧ ∃ S<⁺d, ∃ c<⁺d, !pairDef d S c ∧  ∃ a' <⁺ p', ∃ i' <⁺ p', !pairDef p' a' i' ∧ ∃ A' <⁺ a', ∃ d' <⁺ a', !pairDef a' A' d'∧ ∃ S'<⁺d', ∃ c'<⁺d', !pairDef d' S' c' ∧i'=i+1∧
  ((i∈ S∧ !pi₂Def c i) → (!insertDef A' i A ∧ d'=d))∧ (¬(i∈ S∧ !pi₂Def c i)→ a'=a)”

lemma insert_if_eq_graph (p p' : V) : p' = insert_if_eq p ↔ ∃ a ≤ p, ∃ i ≤ p, p = pair a i ∧  ∃ A ≤ a, ∃ d ≤ a, a = pair A d ∧ ∃ S ≤ d, ∃ c ≤ d, d = pair S c ∧ ∃ a'≤ p', ∃ i'≤ p', p'=pair a' i'∧ ∃ A' ≤ a', ∃ d'≤ a', a'= pair A' d' ∧ ∃ S'≤d', ∃ c'≤ d', d'= pair S' c' ∧  i'=i+1∧
 ((i∈ S ∧ c = π₂ i)→ (A'= insert i A ∧ d'=d))∧ ((i∉ S ∨  c ≠ π₂ i)→ a'=a) := by
 by_cases hin : (π₂ p) ∈ π₁(π₂ (π₁ p)) ∧ π₂ (π₂ p) = π₂ (π₂(π₁ p))
 rw [insert_if_eq, if_pos hin]
 simp only [↓existsAndEq, le_pair_left, le_pair_right, pair_ext_iff, and_imp, ne_eq, true_and]
 constructor
 intro h
 rw [h]
 simp only [pair_ext_iff, add_left_inj, ↓existsAndEq, true_and, pi₂_le_self, le_pair_right,
   and_true, exists_and_left]
 exists π₁(π₁ p)
 exists π₁(π₂(π₁ p))
 exists π₂(π₂(π₁ p))
 simp[hin]

 intro h
 cases h; expose_names; cases h; expose_names; cases h; expose_names; cases h; expose_names
 have h' := h.right.right.right
 cases h'; expose_names; cases h_1; expose_names; cases h_1; expose_names
 have hp := h.right.right.left
 simp only [hp, pi₂_pair, pi₁_pair, equality]
 simp[hp] at hin
 have heq := hin.right
 symm at heq
 have hw34 := h_1.right.right.right.left hin.left heq
 rw [← hw34.left, ← hw34.right.left, ← hw34.right.right]
 exact h_1.right.right.left

 rw [insert_if_eq, if_neg hin]
 simp only [↓existsAndEq, le_pair_left, le_pair_right, pair_ext_iff, and_imp, ne_eq, true_and]
 constructor
 intro h
 rw[h]
 simp only [pair_ext_iff, add_left_inj, ↓existsAndEq, pi₂_le_self, le_pair_right, and_true,
   true_and, exists_and_left]
 exists π₁(π₁ p)
 exists π₁(π₂(π₁ p))
 exists π₂(π₂(π₁ p))
 simp only [pair_unpair, pi₁_le_self, true_and]
 exists π₁ π₁ p
 exists π₁ π₂ π₁ p
 exists π₂ π₂ π₁ p
 simp only [pair_unpair, le_pair_left, and_self, and_true, implies_true, true_and]
 tauto

 intro h
 cases h; expose_names; cases h; expose_names; cases h; expose_names; cases h; expose_names
 have h' := h.right.right.right
 cases h'; expose_names; cases h_1; expose_names; cases h_1; expose_names
 have hp := h.right.right.left
 simp only [hp, pi₁_pair, pi₂_pair, equality]
 simp[hp] at hin
 have hw34 := h_1.right.right.right.right
 have : w_4 = w_1 ∧ w_5 = w_2 ∧ w_6 = w_3 := by tauto
 rw [← this.left, ← this.right.left, ← this.right.right]
 exact h_1.right.right.left

instance insert_if_eq_defined : 𝚺₀-Function₁[V] insert_if_eq via insert_if_eqDef := .mk fun v ↦ by simp [insert_if_eqDef, insert_if_eq_graph]
instance insert_if_eq_definable : 𝚺₀-Function₁[V] insert_if_eq := insert_if_eq_defined.to_definable
instance insert_if_eq_definable' (Γ) : Γ-Function₁[V] insert_if_eq := insert_if_eq_definable.of_zero
--Makes a subset of A, where for each member x, π₂(x)=a.
noncomputable def mk_subset_range (A a : V) : V := π₁ (π₁(compose_n insert_if_eq insert_if_eq_definable (pair (pair ∅ (pair A a)) 0) A))
def _root_.LO.FirstOrder.Arithmetic.mk_subset_rangeDef : 𝚺₁.Semisentence 3 := .mkSigma
  “n A ca.∃ a'', !pairDef a'' A ca ∧ ∃ a', !pairDef a' 0 a'' ∧ ∃ a, !pairDef a a' 0 ∧ ∃ S,(!seqDef S ∧ !lhDef (A+1) S ∧ (S=0 ∨ ( S≠ 0 ∧ !znthDef a S 0))
   ∧∀ i< A, ∃ X1, ∃ X2, !znthDef X1 S i ∧ !znthDef X2  S (i+1) ∧ !insert_if_eqDef X2 X1)
   ∧ ∃ p, !znthDef p S A∧ ∃ p', ∃ c,∃ d, !pairDef p p' c ∧ !pairDef p' n d”

lemma mk_subset_range_graph (A B ca:V) : B = mk_subset_range A ca ↔ ∃ a'', a'' = pair A ca ∧ ∃ a', a' = pair 0 a'' ∧ ∃ a, a = pair a' 0 ∧ ∃ S,(Seq S ∧ lh S = (A+1) ∧ (S=0 ∨ ( S≠ 0 ∧ znth S 0 = a))
   ∧∀ i< A, ∃ X1, ∃ X2, X1 = znth S i ∧ X2 = znth S (i+1) ∧ insert_if_eq X1 = X2)
   ∧ ∃ p, p=znth S A∧ ∃ p', ∃ c, ∃ d, p = pair p' d ∧ p' = pair B c := by
   simp only [mk_subset_range, compose_n, ↓existsAndEq, ne_eq, true_and, and_true]
   let S' := rec_seq insert_if_eq insert_if_eq_definable (pair (pair ∅ (pair A ca)) 0) (A+1)
   have hS' : S' = rec_seq insert_if_eq insert_if_eq_definable (pair (pair ∅ (pair A ca)) 0) (A+1):= by
    rfl
   rw [← hS']
   constructor
   intro h
   exists S'
   constructor
   have hrec := rec_seq_prop insert_if_eq insert_if_eq_definable (pair (pair ∅ (pair A ca)) 0) (A+1)
   rw[add_minus, ← hS', emptyset_def] at hrec
   apply hrec
   exists π₂ (π₁(znth S' A))
   exists π₂(znth S' A)
   rw[h, pair_pi, pair_pi]
   intro h
   cases h; expose_names
   have hl := h.left
   have hrec := rec_seq_uniq insert_if_eq insert_if_eq_definable (pair (pair ∅ (pair A ca)) 0) (A+1)
   rw[add_minus] at hrec
   apply hrec at hl
   rw [← hS'] at hl
   rw [hl] at h
   cases h.right; expose_names; cases h_1; expose_names
   rw[h_1]
   simp

instance mk_subset_range_defined : 𝚺₁-Function₂[V] mk_subset_range via mk_subset_rangeDef := .mk fun v ↦ by
 simp [mk_subset_rangeDef, mk_subset_range_graph, eq_symm_iff]
instance mk_subset_range_definable : 𝚺₁-Function₂[V] mk_subset_range := mk_subset_range_defined.to_definable

--helper definition to prove results
noncomputable def subfromlen (S a start fin:V) : V := π₁ (π₁(compose_n insert_if_eq insert_if_eq_definable (pair (pair 0 (pair S a)) start) fin))
noncomputable def subfromlenp (S a start fin:V) : V := (compose_n insert_if_eq insert_if_eq_definable (pair (pair 0 (pair S a)) start) fin)
def subfromlenpDef : 𝚺₁.Semisentence 5 := .mkSigma
  “n A ca start fin. ∃ a'', !pairDef a'' A ca ∧ ∃ a', !pairDef a' 0 a'' ∧ ∃ a, !pairDef a a' start ∧ ∃ S,(!seqDef S ∧ !lhDef (fin+1) S ∧ (S=0 ∨ ( S≠ 0 ∧ !znthDef a S 0))
   ∧∀ i< fin, ∃ X1, ∃ X2, !znthDef X1 S i ∧ !znthDef X2  S (i+1) ∧ !insert_if_eqDef X2 X1)
   ∧ !znthDef n S fin”
def subfromlenDef : 𝚺₁.Semisentence 5 := .mkSigma
 “n A ca start fin. ∃ p,∃ p', !subfromlenpDef p A ca start fin ∧ !pi₁Def p' p ∧ !pi₁Def n p'”
lemma subfromlenp_graph (A ca n start fin:V) : n = subfromlenp A ca start fin ↔ ∃ a'', a''=pair A ca ∧ ∃ a', a' = pair 0 a'' ∧ ∃ a, a = pair a' start ∧ ∃ S,(Seq S ∧ lh S = fin +1 ∧ (S=0 ∨ ( S≠ 0 ∧ znth S 0 = a))
   ∧∀ i< fin, ∃ X1, ∃ X2, X1 = znth S i ∧ X2 = znth S (i+1) ∧ insert_if_eq X1 = X2)
   ∧ n=znth S fin := by
   simp only [subfromlenp, compose_n, ↓existsAndEq, ne_eq, true_and]
   let S' := rec_seq insert_if_eq insert_if_eq_definable (pair (pair 0 (pair A ca)) start) (fin+1)
   have hS' : S' = rec_seq insert_if_eq insert_if_eq_definable (pair (pair 0 (pair A ca)) start) (fin+1) := by
    rfl
   rw [← hS']
   constructor
   intro h
   exists S'
   constructor
   have hrec := rec_seq_prop insert_if_eq insert_if_eq_definable (pair (pair 0 (pair A ca)) start) (fin+1)
   rw[add_minus] at hrec
   apply hrec
   exact h
   intro h
   cases h; expose_names
   have hs := rec_seq_uniq insert_if_eq insert_if_eq_definable (pair (pair 0 (pair A ca)) start) (fin+1) w
   rw[add_minus] at hs
   rw[emptyset_def,← hS'] at hs
   have : w = S' := by tauto
   rw[← this]
   tauto
instance subfromlenp_defined : 𝚺₁-Function₄[V] subfromlenp via subfromlenpDef := .mk fun v ↦ by
 simp [subfromlenpDef, subfromlenp_graph, eq_symm_iff]
instance subfromlenp_definable : 𝚺₁-Function₄[V] subfromlenp := subfromlenp_defined.to_definable
lemma subfromlen_to_sub (S a:V): subfromlen S a 0 S = mk_subset_range S a := by
 simp[mk_subset_range, subfromlen, emptyset_def]
lemma subfromlenp_subfromlen (S c a n : V): subfromlen S c a n = π₁(π₁(subfromlenp S c a n)) := by
 simp[subfromlen, subfromlenp]
instance subfromlen_defined : 𝚺₁-Function₄[V] subfromlen via subfromlenDef := .mk fun v ↦ by
 simp [subfromlenDef, subfromlenp_subfromlen]
instance subfromlen_definable : 𝚺₁-Function₄[V] subfromlen := subfromlen_defined.to_definable

lemma insert_if_eq_constant (x y S : V) : ∃ a b, pair (pair a S) b = insert_if_eq (pair (pair x S) y) := by
 by_cases h : y ∈ π₁ S ∧ π₂ y = π₂ S
 rw[insert_if_eq]
 simp only [pi₁_pair, pi₂_pair]
 exists insert y x
 exists (y+1)
 rw[if_pos]
 exact h
 rw[insert_if_eq]
 simp only [pi₁_pair, pi₂_pair]
 exists x
 exists (y+1)
 rw[if_neg]
 exact h
lemma insert_if_eq_last_succ (x y : V) : π₂ insert_if_eq (pair x y) = y+1 := by
 by_cases h : y ∈ π₁ (π₂ x) ∧ π₂ y = π₂ (π₂ x)
 rw[insert_if_eq, if_pos]
 repeat simp only [pi₂_pair, pi₁_pair]
 exact h
 rw[insert_if_eq, if_neg]
 repeat simp
 tauto
lemma subfromlenp_set_constant' (n : V) : ∀ (S c a :V), ∃ x, ∃ y, pair (pair x (pair S c)) y = subfromlenp S c a n := by
  induction n using (pi_succ_induction 2)
  expose_names
  exact inst
  expose_names
  exact inst_1
  let φ : Semisentence ℒₒᵣ 1 := “n. ∀ S, ∀ a, ∀ c, ∃ p'', ∃ p',∃ p, ∃ y, ∃ x, !pairDef p'' S c∧ !pairDef p' x p'' ∧ !pairDef p p' y ∧ !subfromlenpDef p S c a n ”
  have hier : Hierarchy 𝚷 2 φ := by
   apply Hierarchy.all_iff.mpr
   apply Hierarchy.all_iff.mpr
   apply sigma_to_pi
   definability
  let phi : 𝚷-[2].Semisentence 1 := .mkPi φ hier
  have hphi : phi = .mkPi φ hier := by rfl
  have ha : 𝚷-[2]-Predicate[V] fun n ↦∀ (S c a :V), ∃ x, ∃ y, pair (pair x (pair S c)) y = subfromlenp S c a n via phi := .mk fun v ↦ by
   simp only [hphi, HierarchySymbol.Semiformula.val_mkPi, Fin.Fin1.eq_one, Fin.isValue]
   definability
  exact ha.to_definable
  simp[subfromlenp, compose_n_zero]

  expose_names
  intros S c a
  rw [subfromlenp, compose_n_succ]
  have h' := h S c a
  cases h'; expose_names; cases h_1; expose_names
  rw[subfromlenp] at h_1
  rw[← h_1]
  apply insert_if_eq_constant

lemma subfromlenp_set_constant (S c a n : V): π₂(π₁( subfromlenp S c a n ))=pair S c:= by
 have h := subfromlenp_set_constant' n S c a
 cases h; expose_names; cases h; expose_names
 rw[← h]
 simp

lemma subfromlenp_n' (n : V) : ∀ (S c a : V), a+n = π₂ subfromlenp S c a (n) := by
  induction n using (pi_succ_induction 2)
  expose_names
  exact inst
  expose_names
  exact inst_1
  let φ : Semisentence ℒₒᵣ 1 := “n. ∀ S, ∀ c, ∀ a, ∃ p, !pi₂Def (a+n) p ∧ !subfromlenpDef p S c a (n) ”
  have hier : Hierarchy 𝚷 2 φ := by
   apply Hierarchy.all_iff.mpr
   apply Hierarchy.all_iff.mpr
   apply sigma_to_pi
   definability
  let phi : 𝚷-[2].Semisentence 1 := .mkPi φ hier
  have hphi : phi = .mkPi φ hier := by rfl
  have ha : 𝚷-[2]-Predicate[V] fun n ↦∀ (S c a : V), a+n = π₂ subfromlenp S c a (n) via phi := .mk fun v ↦ by
   simp only [hphi, HierarchySymbol.Semiformula.val_mkPi, Fin.Fin1.eq_one, Fin.isValue]
   definability
  exact ha.to_definable
  intros S c a
  rw[add_zero, subfromlenp, compose_n_zero]
  simp
  expose_names
  intros S c a
  rw[subfromlenp, compose_n_succ, ← subfromlenp]
  have h' := h S c a
  symm at h'
  rw[←pair_ex_iff_right] at h'
  cases h'; expose_names
  rw[← h_1, insert_if_eq_last_succ]
  rw[add_assoc]
lemma subfromlenp_n (S c a n : V) : π₂ subfromlenp S c a (n) = a+n := by
 symm
 apply subfromlenp_n'

 lemma subfromlen_zero (S c a : V) : subfromlen S c a 0 =0 := by
 rw[subfromlen, compose_n_zero]
 simp

lemma subfromlen_succ_pos (S c a n : V)(hin : (a+n) ∈ S∧ π₂ (a+n)=c) : subfromlen S c a (n+1) = insert (a+n) (subfromlen S c a (n)) := by
 rw[subfromlen, compose_n_succ, insert_if_eq, ← subfromlenp, subfromlenp_set_constant, subfromlenp_n, if_pos]
 · simp[subfromlen, subfromlenp]
 · simp only [pi₁_pair, pi₂_pair]
   exact hin

lemma subfromlen_succ_neg (S c a n : V)(hin : ¬ ((a+n) ∈ S∧ π₂ (a+n)=c)) : subfromlen S c a (n+1) = subfromlen S c a (n) := by
 rw[subfromlen, compose_n_succ, insert_if_eq, ← subfromlenp, subfromlenp_set_constant, subfromlenp_n, if_neg]
 · simp[subfromlen, subfromlenp]
 · simp only [pi₁_pair, pi₂_pair]
   exact hin

lemma subfromlen_mem_succ (b S c a n: V) : b ∈ subfromlen S c a n → b ∈ subfromlen S c a (n+1) := by
 intro hb
 by_cases h:(a+n) ∈ S∧ π₂ (a+n)=c
 · rw[subfromlen_succ_pos]
   · simp only [mem_bitInsert_iff]
     right
     exact hb
   · exact h
 · rw[subfromlen_succ_neg]
   · exact hb
   · exact h

lemma subfromlen_succ_mem (b S c a n :V) : b ∈ subfromlen S c a (n+1) → (b ∈ subfromlen S c a n ∨ (b=a+n∧ ((a+n) ∈ S∧ π₂ (a+n)=c))) := by
 intro h
 by_cases heq : b = a+n
 · by_cases hif : ((a+n) ∈ S∧ π₂ (a+n)=c)
   · right
     constructor
     · exact heq
     · exact hif
   · rw[subfromlen_succ_neg] at h
     · left
       exact h
     · exact hif
 · by_cases hif : ((a+n) ∈ S∧ π₂ (a+n)=c)
   · rw[subfromlen_succ_pos] at h
     · simp at h
       tauto
     · exact hif
   · rw[subfromlen_succ_neg] at h
     · tauto
     · exact hif

lemma subfromlen_if_mem (n:V) : ∀ (S c a b), b ∈ subfromlen S c a n → (b ∈ S ∧ c = π₂ b) := by
 induction n using (pi_succ_induction 1)
 · assumption
 · assumption
 · let φ : Semisentence ℒₒᵣ 1 := “n. ∀ S, ∀ c, ∀ a,∀ b, (∃ x, !subfromlenDef x S c a n ∧ b∈ x)→ (b∈ S ∧ !pi₂Def c b) ”
   have hier : Hierarchy 𝚷 1 φ := by
    definability
   let phi : 𝚷-[1].Semisentence 1 := .mkPi φ hier
   have hphi : phi = .mkPi φ hier := by rfl
   have ha : 𝚷-[1]-Predicate[V] fun n ↦ ∀ (S c a b : V), b ∈ subfromlen S c a n → b ∈ S ∧ c = π₂ b via phi := .mk fun v ↦ by
    simp only [hphi, HierarchySymbol.Semiformula.val_mkPi, Fin.Fin1.eq_one, Fin.isValue]
    definability
   exact ha.to_definable
 · intros S c a b
   rw[subfromlen_zero]
   simp
 · expose_names
   intros S c a b hb
   apply subfromlen_succ_mem at hb
   cases hb
   · expose_names
     exact h S c a b h_1
   · expose_names
     rw[h_1.left]
     constructor
     · exact h_1.right.left
     · symm; exact h_1.right.right

lemma subfromlen_mem_mem (k : V) : ∀ (S c a n b), b ∈ subfromlen S c a n → b ∈ subfromlen S c a (n+k) := by
  induction k using (pi_succ_induction 2)
  · assumption
  · assumption
  · let φ : Semisentence ℒₒᵣ 1 := “k. ∀ S, ∀ c, ∀ a,∀ n,∀ b, (∃ x, !subfromlenDef x S c a n ∧ b∈ x)→ (∃ y, !subfromlenDef y S c a (n+k) ∧ b∈ y) ”
    have hier : Hierarchy 𝚷 2 φ := by
     repeat apply Hierarchy.all_iff.mpr
     apply Hierarchy.imp_iff.mpr
     constructor
     · apply sigma_succ
       definability
     · apply dummy_sigma_to_pi
       definability
    let phi : 𝚷-[2].Semisentence 1 := .mkPi φ hier
    have hphi : phi = .mkPi φ hier := by rfl
    have ha : 𝚷-[2]-Predicate[V] fun k ↦ ∀ (S c a n b : V), b ∈ subfromlen S c a n → b ∈ subfromlen S c a (n + k) via phi := .mk fun v ↦ by
     simp only [hphi, HierarchySymbol.Semiformula.val_mkPi, Fin.Fin1.eq_one, Fin.isValue]
     definability
    exact ha.to_definable
  · simp
  · expose_names
    intros S c a n b hb
    have := h S c a n b hb
    apply subfromlen_mem_succ at this
    rw[← add_assoc]
    exact this

lemma subfromlen_mem_ex (a n S c : V) : (a+n ∈ S ∧ c = π₂ (a+n)) → (a+n)∈ subfromlen S c a (n+1) := by
 intro hin
 rw[subfromlen_succ_pos]
 · simp
 · constructor
   · exact hin.left
   · symm; exact hin.right



lemma subfromlen_succ_sum_zero (S c a n : V) : subfromlen S c a (n+1) = subfromlen S c a (n) ∪ subfromlen S c (a+n) (0+1) := by
 by_cases a+n ∈ S ∧  π₂ (a+n) = c
 rw[subfromlen_succ_pos, subfromlen_succ_pos, subfromlen_zero]
 rw[add_zero, ← emptyset_def]
 simp only [insert_empty_eq]
 rw[insert_eq_union_singleton, union_comm]
 rw[add_zero]
 assumption
 assumption
 rw[subfromlen_succ_neg, subfromlen_succ_neg, subfromlen_zero, ← emptyset_def, union_empty_eq_right]
 rw[add_zero]
 repeat assumption

lemma mksub_empty (c : V): mk_subset_range (∅:V) c = ∅  := by
 rw[mk_subset_range, emptyset_def, compose_n_zero, ← pair_of_zeroes]
 simp

lemma subfromlen_neg_empty (n:V): ∀ (S c a : V), (∀ x≤(a+n), (a≤x →  x ∉ S)) → 0 = subfromlen S c a (n+1):= by
  induction n using (pi_succ_induction 2)
  expose_names
  exact inst
  expose_names
  exact inst_1
  let φ : Semisentence ℒₒᵣ 1 := “n. ∀ S,∀ c, ∀ a, (∀ x<⁺(a+n), (a≤x→ x∉S)) → !subfromlenDef 0 S c a (n+1) ”
  have hier : Hierarchy 𝚷 2 φ := by
   apply Hierarchy.all_iff.mpr
   apply Hierarchy.all_iff.mpr
   apply sigma_to_pi
   definability
  let phi : 𝚷-[2].Semisentence 1 := .mkPi φ hier
  have hphi : phi = .mkPi φ hier := by rfl
  have ha : 𝚷-[2]-Predicate[V] fun n ↦ ∀ (S c a : V), (∀ x≤(a+n), (a≤x →  x ∉ S)) → 0 = subfromlen S c a (n+1) via phi := .mk fun v ↦ by
   simp only [hphi, HierarchySymbol.Semiformula.val_mkPi, Fin.Fin1.eq_one, Fin.isValue]
   definability
  exact ha.to_definable
  intros S c a h
  have hnin : a ∉ S := by
   have : a≤ a := by exact Std.IsPreorder.le_refl a
   have ha := h a
   rw[add_zero] at ha
   exact (ha this this)
  rw[subfromlen_succ_neg, subfromlen_zero]
  rw[add_zero]
  tauto

  expose_names
  intros S c a h2
  rw[subfromlen_succ_neg]
  rw[← add_assoc] at h2
  apply ball_if_le_succ at h2
  exact h S c a h2
  have := (h2 (a+(x+1)) (Std.IsPreorder.le_refl (a+(x+1)) ))
  simp at this
  tauto

lemma subfromlen_neg_empty' (n:V): ∀ (S c a : V), (∀ x≤(a+(n-1)), (a≤x →  x ∉ S)) → ∅ = subfromlen S c a (n) := by
 have h := zero_or_succ n
 cases h; expose_names
 intros
 rw[h, subfromlen_zero, emptyset_def]
 expose_names; cases h; expose_names
 rw[h, add_minus]
 apply subfromlen_neg_empty

lemma union_assoc (a b c : V) : a ∪ (b ∪ c) = a ∪ b ∪ c := by
 apply mem_ext
 simp
 tauto

lemma subfromlen_union (k:V): ∀ (S c a n : V), subfromlen S c a (n+k) = subfromlen S c a (n) ∪ subfromlen S c (a+n) (k):= by
  induction k using (pi_succ_induction 2)
  expose_names
  exact inst
  expose_names
  exact inst_1
  let φ : Semisentence ℒₒᵣ 1 := “k. ∀ S, ∀ c, ∀ a,∀ n, ∃ x, ∃ y, ∃ z, !subfromlenDef x S c a (n+k)∧ !subfromlenDef y S c a (n)∧ !subfromlenDef z S c (a+n) (k)∧ !unionDef x y z ”
  have hier : Hierarchy 𝚷 2 φ := by
   repeat apply Hierarchy.all_iff.mpr
   apply dummy_sigma_to_pi
   definability
  let phi : 𝚷-[2].Semisentence 1 := .mkPi φ hier
  have hphi : phi = .mkPi φ hier := by rfl
  have ha : 𝚷-[2]-Predicate[V] fun k ↦ ∀ (S c a n : V), subfromlen S c a (n+k) = subfromlen S c a (n) ∪ subfromlen S c (a+n) (k) via phi := .mk fun v ↦ by
   simp only [hphi, HierarchySymbol.Semiformula.val_mkPi, Fin.Fin1.eq_one, Fin.isValue]
   definability
  exact ha.to_definable
  intros S c a n
  rw[add_zero, subfromlen_zero, ← emptyset_def, union_empty_eq_right]
  expose_names
  intros S c a n
  by_cases a + n + x ∈ S ∧ π₂(a + n + x) = c
  have h := h S c a n
  rw[subfromlen_succ_pos, ← add_assoc, subfromlen_succ_pos]
  nth_rewrite 1 [h]
  simp only [insert_eq_union_singleton, equality]
  rw[union_comm, add_assoc, union_comm {a + (n + x)}, union_assoc]
  rw[← add_assoc]
  repeat assumption
  rw[subfromlen_succ_neg, ← add_assoc, subfromlen_succ_neg]
  nth_rewrite 1 [h]
  rfl
  rw[← add_assoc]
  repeat assumption

lemma subfromlen_union' (i S c a n :V)(hle : i≤ n) : subfromlen S c a n = subfromlen S c a i ∪ subfromlen S c (a+i) (n-i) := by
 have : n = i+(n-i) := by
  rw[add_comm, minus_add]
  exact hle
 nth_rewrite 1 [this]
 apply subfromlen_union

lemma subfromlen_one_pos (A c a : V) (hin: a∈ A ∧ π₂ a = c): subfromlen A c a 1 = {a} := by
 rw[← zero_add 1, subfromlen_succ_pos, subfromlen_zero, add_zero, ← emptyset_def]
 exact insert_empty_eq a
 rw[add_zero]
 exact hin

lemma subfromlen_one_neg (A c a : V) (hin: ¬(a∈ A ∧ π₂ a = c)): subfromlen A c a 1 =0 := by
 rw[← zero_add 1, subfromlen_succ_neg, subfromlen_zero]
 rw[add_zero]
 exact hin

lemma sub_length_is_zero (S c n : V) : subfromlen S c ‖S‖ n =0 := by
 symm
 apply subfromlen_neg_empty'
 intros x h h2
 apply bitlength_le_nin
 exact h2

lemma sub_over_length_is_zero (k S c n: V)(hle2 : ‖S‖≤ k) : subfromlen S c k n =0 := by
 symm
 apply subfromlen_neg_empty'
 intros x h h2
 apply bitlength_le_nin
 trans
 exact hle2
 exact h2

lemma subfromlen_n_to_len (n S c a : V)(hle : ‖S‖ ≤ n): subfromlen S c a n = subfromlen S c a ‖S‖ := by
 rw[subfromlen_union' ‖S‖]
 nth_rewrite 2 [sub_over_length_is_zero]
 rw[← emptyset_def, union_empty_eq_right]
 simp
 exact hle

lemma subfromlen_n_to_len' (n S c a : V)(hle : ‖S‖ ≤ n+a): subfromlen S c a n = subfromlen S c a ‖S‖ := by
 by_cases hle2 : a≤‖S‖
 rw[subfromlen_union' (‖S‖-a)]
 nth_rewrite 2 [sub_over_length_is_zero, subfromlen_union' (‖S‖-a)]
 nth_rewrite 3 [sub_over_length_is_zero]
 rfl
 rw[add_comm, minus_add]
 exact hle2
 rw [← add_le_add_iff_right a, minus_add]
 simp
 exact hle2
 rw[add_comm, minus_add]
 exact hle2
 rw[← add_le_add_iff_right a, minus_add]
 exact hle
 exact hle2
 apply not_le.mp at hle2
 rw[sub_over_length_is_zero, sub_over_length_is_zero]
 repeat exact Std.le_of_lt hle2

lemma subfromlen_set_to_len (S c a : V): subfromlen S c a S = subfromlen S c a ‖S‖ := by
 rw[subfromlen_n_to_len]
 simp

lemma subfromlen_over_len_sub (n S c : V)(hle : ‖S‖ ≤ n) : subfromlen S c 0 n = mk_subset_range S c := by
 rw[subfromlen_n_to_len, ← subfromlen_set_to_len]
 exact subfromlen_to_sub S c
 exact hle

lemma mksub_mem_if (S c b : V) :  (b ∈ S ∧ c = π₂ (b)) →  b ∈ mk_subset_range S c := by
 intro h
 have := subfromlen_mem_ex 0 b S c
 rw[zero_add] at this
 have hs := this h
 have hex : ‖S‖ ≤ b+1+‖S‖ := by simp
 apply subfromlen_mem_mem ‖S‖ at hs
 rw[subfromlen_over_len_sub] at hs
 · exact hs
 · exact hex

lemma mksub_mem_iff (S c b : V) :  (b ∈ S ∧ c = π₂ (b)) ↔ b ∈ mk_subset_range S c := by
 constructor
 · exact mksub_mem_if S c b
 · rw[← subfromlen_to_sub]
   apply subfromlen_if_mem

lemma mksub_sub (S c : V) : mk_subset_range S c ⊆ S := by
 simp only [Subset]
 intros i h
 rw [← mksub_mem_iff] at h
 exact h.left

lemma mksub_range (S c : V)(hnem : mk_subset_range S c ≠ ∅ ) : range (mk_subset_range S c) = {c} := by
 apply mem_ext
 simp only [mem_singleton_iff]
 intro i
 constructor
 · intro hi
   rw[mem_range_iff] at hi
   cases hi; expose_names
   rw[← mksub_mem_iff] at h
   simp at h
   symm; exact h.right
 · intro hi
   rw[hi, mem_range_iff]
   apply nonempty_iff.mp at hnem
   cases hnem; expose_names
   exists π₁ w
   have : c = π₂ w := by
    rw[← mksub_mem_iff] at h
    exact h.right
   rw[this]
   simp only [pair_unpair]
   rw[← this]
   exact h

lemma mapping_split {f:V}(hmap : IsMapping f){a:V}(hnem : mk_subset_range f a ≠ (∅:V)) : ∃ (g h :V), IsMapping g ∧ IsMapping h ∧ g ∪ h = f ∧ range g = bitRemove a (range f) ∧ range h = {a} := by
 let h := mk_subset_range f a
 have h2 : h = mk_subset_range f a := by rfl
 have := setminus_exists f h
 cases this; expose_names
 exists w
 exists h
 have hsub : h ⊆ f := by
  rw[h2]; exact mksub_sub f a
 have hwsub : w ⊆ f := by
  simp only [Subset]
  intro i h2
  have := h_1.left i h2
  exact this.right
 constructor
 · exact IsMapping.of_subset hmap hwsub
 · constructor
   · apply IsMapping.of_subset
     · exact hmap
     · exact hsub
   · constructor
     · apply mem_ext
       intro i
       simp only [mem_cup_iff]
       constructor
       · intro hor
         cases hor
         · expose_names
           simp[Subset] at hwsub
           tauto
         · expose_names
           simp[Subset] at hsub
           tauto
       · intro hif
         by_cases hin :i ∈ h
         · right; exact hin
         · have := h_1.right i hif hin
           left
           exact this
     · have hran : range h = {a} := by
        rw [h2]
        apply mksub_range
        exact hnem
       constructor
       apply mem_ext
       simp only [mem_bitRemove_iff, ne_eq]
       intro i
       constructor
       · intro h3
         constructor
         · intro hia
           rw[hia, mem_range_iff] at h3
           cases h3; expose_names
           have : ⟪w_1, a⟫ ∈ f := by exact mem_iff_bit.mpr (hwsub h_2)
           have hinh : ⟪w_1, a⟫ ∈ h := by
            rw[h2, ← mksub_mem_iff]
            simp only [pi₂_pair, and_true]
            exact this
           have hcon := (h_1.left ⟪w_1, a⟫ h_2).left
           contradiction
         · rw[mem_range_iff] at h3
           cases h3; expose_names
           rw[mem_range_iff]
           exists w_1
           exact mem_iff_bit.mpr (hwsub h_2)
       · intro h3
         rw[mem_range_iff] at h3
         cases h3.right; expose_names
         have hnin : ⟪w_1, i⟫ ∉ h := by
          intro hc
          rw[h2, ← mksub_mem_iff] at hc
          simp at hc
          have := hc.right
          symm at this
          tauto
         have hin := h_1.right ⟪w_1, i⟫ h_2 hnin
         rw[mem_range_iff]
         exists w_1
       exact hran

lemma empty_mksub (S c : V) : mk_subset_range S c = (∅:V) → c ∉ range S := by
 intros h hc
 rw[mem_range_iff] at hc
 cases hc; expose_names
 have : ⟪w, c⟫ ∈ mk_subset_range S c := by
  rw[← mksub_mem_iff]
  constructor
  · exact h_1
  · simp
 rw[h] at this
 apply not_mem_empty at this
 contradiction
