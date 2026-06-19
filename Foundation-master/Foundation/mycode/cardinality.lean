import Foundation.mycode.recseq
import Foundation.mycode.inductionhelp
import Foundation.mycode.set
namespace LO.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* Peano]
set_option linter.style.multiGoal false
noncomputable def succ_if_in (p:V) : V := if (π₂ p) ∈ π₂ (π₁ p) then pair (pair (π₁(π₁ p)+1) (π₂(π₁ p))) ((π₂ p)+1) else pair (π₁ p) ((π₂ p)+1)
#check Exists.elim
def _root_.LO.FirstOrder.Arithmetic.succ_if_inDef : 𝚺₀.Semisentence 2 := .mkSigma
 “p' p. ∃ a <⁺ p, ∃ b <⁺ p, !pairDef p a b ∧ ∃ c <⁺ a, ∃ d <⁺ a, !pairDef a c d ∧  ∃ a' <⁺ p', ∃ b' <⁺ p', !pairDef p' a' b' ∧ ∃ c' <⁺ a', ∃ d' <⁺ a', !pairDef a' c' d'∧b'=b+1∧ (b∈ d → (c'=c+1∧ d'=d))∧ (¬(b∈ d)→ a'=a)”
#eval Lean.versionString
lemma succ_if_in_graph (p p' : V) : p' = succ_if_in p ↔ ∃ a ≤ p, ∃ b ≤ p, p = pair a b ∧ ∃ a' ≤ p', ∃ b' ≤ p', p' = pair a' b'∧ ∃ c ≤ a, ∃ d ≤ a, a = pair c d ∧ ∃ c' ≤ a', ∃ d'≤ a', a'= pair c' d' ∧ b'=b+1∧ (b∈ d → (c'=c+1∧d'=d))∧ (¬(b∈ d)→ a'=a) := by
 by_cases hin : π₂ p ∈ π₂ π₁ p
 rw [succ_if_in, if_pos hin]
 simp only [↓existsAndEq, le_pair_left, le_pair_right, pair_ext_iff, true_and, exists_and_left]
 constructor
 intro h
 rw [h]
 simp only [pair_ext_iff, add_left_inj, ↓existsAndEq, and_true, le_pair_left, true_and, pi₂_le_self,
   le_pair_right]
 exists π₁(π₁ p)
 exists π₂(π₁ p)
 simp only [pair_unpair, pi₁_le_self, hin, and_self, imp_self, not_true_eq_false, add_eq_left,
   _root_.one_ne_zero, and_true]

 intro h
 cases h; expose_names; cases h; expose_names; cases h; expose_names
 have h' := h.right.right.right
 cases h'; expose_names; cases h_1; expose_names
 have hp := h.right.right.left
 simp only [hp, pi₁_pair, pi₂_pair, equality]
 simp only [hp, pi₁_pair, pi₂_pair] at hin
 have hw34 := h_1.right.right.right.left hin
 rw [← hw34.left, ← hw34.right]
 exact h_1.right.right.left

 rw [succ_if_in, if_neg hin]
 simp only [↓existsAndEq, le_pair_left, le_pair_right, pair_ext_iff, true_and, exists_and_left]
 constructor
 intro h
 rw[h]
 simp only [pair_ext_iff, add_left_inj, ↓existsAndEq, pi₂_le_self, le_pair_right, and_true,
   true_and, exists_and_left]
 exists π₁(π₁ p)
 exists π₂(π₁ p)
 simp only [pair_unpair, pi₁_le_self, hin, IsEmpty.forall_iff, not_false_eq_true, forall_const,
   true_and, ↓existsAndEq, and_true, exists_eq_right_right, le_pair_left, and_self]

 intro h
 cases h; expose_names; cases h; expose_names; cases h; expose_names
 have h' := h.right.right.right
 cases h'; expose_names; cases h_1; expose_names
 have hp := h.right.right.left
 simp only [hp, pi₁_pair, pi₂_pair, equality]
 simp only [hp, pi₁_pair, pi₂_pair] at hin
 have hw34 := h_1.right.right.right.right hin
 rw [← hw34.left, ← hw34.right]
 exact h_1.right.right.left

instance succ_if_in_defined : 𝚺₀-Function₁[V] succ_if_in via succ_if_inDef := .mk fun v ↦ by simp [succ_if_inDef, succ_if_in_graph]
instance succ_if_in_definable : 𝚺₀-Function₁[V] succ_if_in := succ_if_in_defined.to_definable
instance succ_if_in_definable' (Γ) : Γ-Function₁[V] succ_if_in := succ_if_in_definable.of_zero

noncomputable def cardinality (S:V) : V := π₁ (π₁(compose_n succ_if_in succ_if_in_definable (pair (pair 0 S) 0) S))

def _root_.LO.FirstOrder.Arithmetic.cardinalityDef : 𝚺₁.Semisentence 2 := .mkSigma
  “n A.∃ a', !pairDef a' 0 A ∧ ∃ a, !pairDef a a' 0 ∧ ∃ S,(!seqDef S ∧ !lhDef (A+1) S ∧ (S=0 ∨ ( S≠ 0 ∧ !znthDef a S 0))
   ∧∀ i< A, ∃ X1, ∃ X2, !znthDef X1 S i ∧ !znthDef X2  S (i+1) ∧ !succ_if_inDef X2 X1)
   ∧ ∃ p, !znthDef p S A∧ ∃ p', ∃ c,∃ d, !pairDef p p' c ∧ !pairDef p' n d”

lemma cardinality_graph (A n:V) : n = cardinality A ↔ ∃ a', a' = pair 0 A ∧ ∃ a, a = pair a' 0 ∧ ∃ S,(Seq S ∧ lh S = (A+1) ∧ (S=0 ∨ ( S≠ 0 ∧ znth S 0 = a))
   ∧∀ i< A, ∃ X1, ∃ X2, X1 = znth S i ∧ X2 = znth S (i+1) ∧ succ_if_in X1 = X2)
   ∧ ∃ p, p=znth S A∧ ∃ p', ∃ c, ∃ d, p = pair p' d ∧ p' = pair n c := by
   simp only [cardinality, compose_n, ↓existsAndEq, ne_eq, true_and, and_true]
   let S' := rec_seq succ_if_in succ_if_in_definable (pair (pair 0 A) 0) (A+1)
   have hS' : S' = rec_seq succ_if_in succ_if_in_definable (pair (pair 0 A) 0) (A+1) := by
    rfl
   rw [← hS']
   constructor
   intro h
   exists S'
   constructor
   have hrec := rec_seq_prop succ_if_in succ_if_in_definable (pair (pair 0 A) 0) (A+1)
   rw[add_minus] at hrec
   apply hrec
   exists π₂ (π₁(znth S' A))
   exists π₂(znth S' A)
   rw[h, pair_pi, pair_pi]
   intro h
   cases h; expose_names
   have hl := h.left
   have hrec := rec_seq_uniq succ_if_in succ_if_in_definable (pair (pair 0 A) 0) (A+1)
   rw[add_minus] at hrec
   apply hrec at hl
   rw [← hS'] at hl
   rw [hl] at h
   cases h.right; expose_names; cases h_1; expose_names
   rw[h_1]
   simp

instance cardinality_defined : 𝚺₁-Function₁[V] cardinality via cardinalityDef := .mk fun v ↦ by
 simp [cardinalityDef, cardinality_graph, eq_symm_iff]
instance cardinality_definable : 𝚺₁-Function₁[V] cardinality := cardinality_defined.to_definable

--helper definition to prove results
noncomputable def cardfromto (S start fin:V) : V := π₁ (π₁(compose_n succ_if_in succ_if_in_definable (pair (pair 0 S) start) fin))
noncomputable def cardfromto_pairs (S start fin:V) : V := (compose_n succ_if_in succ_if_in_definable (pair (pair 0 S) start) fin)
def cardfromtop : 𝚺₁.Semisentence 4 := .mkSigma
  “n A start fin. ∃ a', !pairDef a' 0 A ∧ ∃ a, !pairDef a a' start ∧ ∃ S,(!seqDef S ∧ !lhDef (fin+1) S ∧ (S=0 ∨ ( S≠ 0 ∧ !znthDef a S 0))
   ∧∀ i< fin, ∃ X1, ∃ X2, !znthDef X1 S i ∧ !znthDef X2  S (i+1) ∧ !succ_if_inDef X2 X1)
   ∧ !znthDef n S fin”
def cardfromtoDef : 𝚺₁.Semisentence 4 := .mkSigma
 “n A start fin. ∃ p,∃ p', !cardfromtop p A start fin ∧ !pi₁Def p' p ∧ !pi₁Def n p'”
lemma cardinalityft_graph (A n start fin:V) : n = cardfromto_pairs A start fin ↔ ∃ a', a' = pair 0 A ∧ ∃ a, a = pair a' start ∧ ∃ S,(Seq S ∧ lh S = fin +1 ∧ (S=0 ∨ ( S≠ 0 ∧ znth S 0 = a))
   ∧∀ i< fin, ∃ X1, ∃ X2, X1 = znth S i ∧ X2 = znth S (i+1) ∧ succ_if_in X1 = X2)
   ∧ n=znth S fin := by
   simp only [cardfromto_pairs, compose_n, ↓existsAndEq, ne_eq, true_and]
   let S' := rec_seq succ_if_in succ_if_in_definable (pair (pair 0 A) start) (fin+1)
   have hS' : S' = rec_seq succ_if_in succ_if_in_definable (pair (pair 0 A) start) (fin+1) := by
    rfl
   rw [← hS']
   constructor
   intro h
   exists S'
   constructor
   have hrec := rec_seq_prop succ_if_in succ_if_in_definable (pair (pair 0 A) start) (fin+1)
   rw[add_minus] at hrec
   apply hrec
   exact h
   intro h
   cases h; expose_names
   have hs := rec_seq_uniq succ_if_in succ_if_in_definable (pair (pair 0 A) start) (fin+1) w
   rw[add_minus] at hs
   rw[emptyset_def,← hS'] at hs
   have : w = S' := by tauto
   rw[← this]
   tauto
instance cardfromtop_defined : 𝚺₁-Function₃[V] cardfromto_pairs via cardfromtop := .mk fun v ↦ by
 simp [cardfromtop, cardinalityft_graph, eq_symm_iff]
instance cardfromtop_definable : 𝚺₁-Function₃[V] cardfromto_pairs := cardfromtop_defined.to_definable
lemma cardfromto_to_card (S:V): cardfromto S 0 S = cardinality S := by
 simp[cardinality, cardfromto]
lemma cardfromtop_cardfromto (S a n : V): cardfromto S a n = π₁(π₁(cardfromto_pairs S a n)) := by
 simp[cardfromto, cardfromto_pairs]
instance cardfromto_defined : 𝚺₁-Function₃[V] cardfromto via cardfromtoDef := .mk fun v ↦ by
 simp [cardfromtoDef, cardfromtop_cardfromto]
instance cardfromto_definable : 𝚺₁-Function₃[V] cardfromto := cardfromto_defined.to_definable

lemma succ_if_in_set_constant (x y S : V) : ∃ a b, pair (pair a S) b = succ_if_in (pair (pair x S) y) := by
 by_cases h : y ∈ S
 rw[succ_if_in]
 simp only [pi₁_pair, pi₂_pair]
 exists (x+1)
 exists (y+1)
 rw[if_pos]
 exact h
 rw[succ_if_in]
 simp only [pi₁_pair, pi₂_pair]
 exists x
 exists (y+1)
 rw[if_neg]
 exact h
lemma succ_if_in_last_succ (x y : V) : π₂ succ_if_in (pair x y) = y+1 := by
 by_cases h : y ∈ π₂ x
 rw[succ_if_in, if_pos]
 repeat simp only [pi₁_pair, pi₂_pair]
 exact h
 rw[succ_if_in, if_neg]
 repeat simp only [pi₁_pair, pi₂_pair]
 exact h
lemma cardfromto_set_constant' (n : V) : ∀ (S a :V), ∃ x, ∃ y, pair (pair x S) y = cardfromto_pairs S a n := by
  induction n using (pi_succ_induction 2)
  expose_names
  exact inst
  expose_names
  exact inst_1
  let φ : Semisentence ℒₒᵣ 1 := “n. ∀ S, ∀ a, ∃ p',∃ p, ∃ y, ∃ x, !pairDef p' x S ∧ !pairDef p p' y ∧ !cardfromtop p S a n ”
  have hier : Hierarchy 𝚷 2 φ := by
   apply Hierarchy.all_iff.mpr
   apply sigma_to_pi
   definability
  let phi : 𝚷-[2].Semisentence 1 := .mkPi φ hier
  have hphi : phi = .mkPi φ hier := by rfl
  have ha : 𝚷-[2]-Predicate[V] fun n ↦∀ (S a :V), ∃ x, ∃ y, pair (pair x S) y = cardfromto_pairs S a n via phi := .mk fun v ↦ by
   simp only [hphi, HierarchySymbol.Semiformula.val_mkPi, Fin.Fin1.eq_one, Fin.isValue]
   definability
  exact ha.to_definable
  simp only [cardfromto_pairs, compose_n_zero, pair_ext_iff, and_true, exists_eq_right, exists_eq,
    implies_true]

  expose_names
  intros S a
  rw [cardfromto_pairs, compose_n_succ]
  have h' := h S a
  cases h'; expose_names; cases h_1; expose_names
  rw[cardfromto_pairs] at h_1
  rw[← h_1]
  apply succ_if_in_set_constant

lemma cardfromto_set_constant (S a n : V): π₂(π₁( cardfromto_pairs S a n ))=S:= by
 have h := cardfromto_set_constant' n S a
 cases h; expose_names; cases h; expose_names
 rw[← h]
 simp

lemma cardfromto_n' (n : V) : ∀ (S a : V), a+n = π₂ cardfromto_pairs S a (n) := by
  induction n using (pi_succ_induction 2)
  expose_names
  exact inst
  expose_names
  exact inst_1
  let φ : Semisentence ℒₒᵣ 1 := “n. ∀ S, ∀ a, ∃ p, !pi₂Def (a+n) p ∧ !cardfromtop p S a (n) ”
  have hier : Hierarchy 𝚷 2 φ := by
   apply Hierarchy.all_iff.mpr
   apply sigma_to_pi
   definability
  let phi : 𝚷-[2].Semisentence 1 := .mkPi φ hier
  have hphi : phi = .mkPi φ hier := by rfl
  have ha : 𝚷-[2]-Predicate[V] fun n ↦∀ (S a : V), a+n = π₂ cardfromto_pairs S a (n) via phi := .mk fun v ↦ by
   simp only [hphi, HierarchySymbol.Semiformula.val_mkPi, Fin.Fin1.eq_one, Fin.isValue]
   definability
  exact ha.to_definable
  intros S a
  rw[add_zero, cardfromto_pairs, compose_n_zero]
  simp
  expose_names
  intros S a
  rw[cardfromto_pairs, compose_n_succ, ← cardfromto_pairs]
  have h' := h S a
  symm at h'
  rw[←pair_ex_iff_right] at h'
  cases h'; expose_names
  rw[← h_1, succ_if_in_last_succ]
  rw[add_assoc]
lemma cardfromto_n (S a n : V) : π₂ cardfromto_pairs S a (n) = a+n := by
 symm
 apply cardfromto_n'

 lemma cardfromto_zero (S a : V) : cardfromto S a 0 =0 := by
 rw[cardfromto, compose_n_zero]
 simp

lemma cardfromto_succ_in (S a n : V)(hin : (a+n) ∈ S) : cardfromto S a (n+1) = cardfromto S a (n)+1 := by
 rw[cardfromto, compose_n_succ, succ_if_in, ← cardfromto_pairs, cardfromto_set_constant, cardfromto_n, if_pos]
 simp[cardfromto, cardfromto_pairs]
 exact hin

lemma cardfromto_succ_nin (S a n : V)(hin : (a+n) ∉ S) : cardfromto S a (n+1) = cardfromto S a (n) := by
 rw[cardfromto, compose_n_succ, succ_if_in, ← cardfromto_pairs, cardfromto_set_constant, cardfromto_n, if_neg]
 simp[cardfromto, cardfromto_pairs]
 exact hin

lemma cardfromto_succ_sum_zero (S a n : V) : cardfromto S a (n+1) = cardfromto S a (n) + cardfromto S (a+n) (0+1) := by
 by_cases a+n ∈ S
 rw[cardfromto_succ_in, cardfromto_succ_in, cardfromto_zero, zero_add]
 rw[add_zero]
 assumption
 assumption
 rw[cardfromto_succ_nin, cardfromto_succ_nin, cardfromto_zero, add_zero]
 rw[add_zero]
 repeat assumption

lemma card_empty : cardinality (∅:V) = 0 := by
 rw[cardinality, emptyset_def, compose_n_zero, ← pair_of_zeroes]
 simp

 lemma cardfromto_nin_set_zero (n:V): ∀ (S a : V), (∀ x≤(a+n), (a≤x →  x ∉ S)) → 0 = cardfromto S a (n+1):= by
  induction n using (pi_succ_induction 2)
  expose_names
  exact inst
  expose_names
  exact inst_1
  let φ : Semisentence ℒₒᵣ 1 := “n. ∀ S, ∀ a, (∀ x<⁺(a+n), (a≤x→ x∉S)) → !cardfromtoDef 0 S a (n+1) ”
  have hier : Hierarchy 𝚷 2 φ := by
   apply Hierarchy.all_iff.mpr
   apply sigma_to_pi
   definability
  let phi : 𝚷-[2].Semisentence 1 := .mkPi φ hier
  have hphi : phi = .mkPi φ hier := by rfl
  have ha : 𝚷-[2]-Predicate[V] fun n ↦ ∀ (S a : V), (∀ x≤(a+n), (a≤x →  x ∉ S)) → 0 = cardfromto S a (n+1) via phi := .mk fun v ↦ by
   simp only [hphi, HierarchySymbol.Semiformula.val_mkPi, Fin.Fin1.eq_one, Fin.isValue]
   definability
  exact ha.to_definable
  intros S a h
  have hnin : a ∉ S := by
   have : a≤ a := by exact Std.IsPreorder.le_refl a
   have ha := h a
   rw[add_zero] at ha
   exact (ha this this)
  rw[cardfromto_succ_nin, cardfromto_zero]
  rw[add_zero]
  exact hnin

  expose_names
  intros S a h2
  rw[cardfromto_succ_nin]
  rw[← add_assoc] at h2
  apply ball_if_le_succ at h2
  exact h S a h2
  apply (h2 (a+(x+1)) (Std.IsPreorder.le_refl (a+(x+1)) ))
  simp

lemma cardfromto_nin_set_zero' (n:V): ∀ (S a : V), (∀ x≤(a+(n-1)), (a≤x →  x ∉ S)) → 0 = cardfromto S a (n) := by
 have h := zero_or_succ n
 cases h; expose_names
 intros
 rw[h, cardfromto_zero]
 expose_names; cases h; expose_names
 rw[h, add_minus]
 apply cardfromto_nin_set_zero

lemma cardfromto_sum (k:V): ∀ (S a n : V), cardfromto S a (n+k) = cardfromto S a (n) + cardfromto S (a+n) (k):= by
  induction k using (pi_succ_induction 2)
  expose_names
  exact inst
  expose_names
  exact inst_1
  let φ : Semisentence ℒₒᵣ 1 := “k. ∀ S, ∀ a,∀ n, ∃ x, ∃ y, ∃ z, !cardfromtoDef x S a (n+k)∧ !cardfromtoDef y S a (n)∧ !cardfromtoDef z S (a+n) (k)∧ x=y+z ”
  have hier : Hierarchy 𝚷 2 φ := by
   apply Hierarchy.all_iff.mpr
   apply Hierarchy.all_iff.mpr
   apply sigma_to_pi
   definability
  let phi : 𝚷-[2].Semisentence 1 := .mkPi φ hier
  have hphi : phi = .mkPi φ hier := by rfl
  have ha : 𝚷-[2]-Predicate[V] fun k ↦ ∀ (S a n : V), cardfromto S a (n+k) = cardfromto S a (n) + cardfromto S (a+n) (k) via phi := .mk fun v ↦ by
   simp only [hphi, HierarchySymbol.Semiformula.val_mkPi, Fin.Fin1.eq_one, Fin.isValue]
   definability
  exact ha.to_definable
  intros S a n
  rw[add_zero, cardfromto_zero, add_zero]
  expose_names
  intros S a n
  by_cases (a+n+x) ∈ S
  have h := h S a n
  rw[cardfromto_succ_in, ← add_assoc, cardfromto_succ_in]
  nth_rewrite 1 [h]
  rw[← add_assoc]
  rw[← add_assoc]
  repeat assumption
  rw[cardfromto_succ_nin, ← add_assoc, cardfromto_succ_nin]
  nth_rewrite 1 [h]
  rfl
  rw[← add_assoc]
  repeat assumption

lemma cardfromto_sum' (i S a n :V)(hle : i≤ n) : cardfromto S a n = cardfromto S a i + cardfromto S (a+i) (n-i) := by
 have : n = i+(n-i) := by
  rw[add_comm, minus_add]
  exact hle
 nth_rewrite 1 [this]
 apply cardfromto_sum

lemma cardfromto_one_in (A a : V) (hin: a∈ A): cardfromto A a 1 =1 := by
 rw[← zero_add 1, cardfromto_succ_in, cardfromto_zero, zero_add]
 rw[add_zero]
 exact hin

lemma cardfromto_one_nin (A a : V) (hin: a∉ A): cardfromto A a 1 =0 := by
 rw[← zero_add 1, cardfromto_succ_nin, cardfromto_zero]
 rw[add_zero]
 exact hin

lemma strict_subset_exists_ex_elem (A B : V)(hsub : A⊆ B) : cardinality A < cardinality B → ∃ x, x∈ B ∧ x∉A := by
 contrapose
 intro h
 have hall : ¬(∃ x, x∈ B ∧ x∉A)→ ∀ x, ¬(x∈  B ∧ x∉ A) := by
  contrapose
  intros h1
  exact Decidable.not_forall_not.mp h1
 apply hall at h
 have : ∀ (x : V), x ∈  B →  x ∈ A := by
  intro x
  have h' := h x
  tauto
 rw[← subset_iff] at this
 have heq := subset_eq hsub this
 rw[heq]
 exact _root_.lt_irrefl (cardinality B)

lemma cardfromto_iff_eq (n : V) :  ∀ (A B a : V), (∀ x≤(a+n), (a≤x → (x∈A↔x∈B))) → cardfromto A a (n+1) = cardfromto B a (n+1) := by
  induction n using (pi_succ_induction 2)
  expose_names
  exact inst
  expose_names
  exact inst_1
  let φ : Semisentence ℒₒᵣ 1 := “n. ∀ A, ∀ B, ∀ a, (∀ x<⁺(a+n), (a≤ x → (x∈ A↔x∈ B)))→ ∃ c, !cardfromtoDef c A a (n+1) ∧ !cardfromtoDef c B a (n+1)”
  have hier : Hierarchy 𝚷 2 φ := by
   apply Hierarchy.all_iff.mpr
   apply Hierarchy.all_iff.mpr
   apply sigma_to_pi
   apply Hierarchy.imp_iff.mpr
   constructor
   simp only [Polarity.alt_sigma, Nat.reduceAdd, Fin.isValue, Hierarchy.ballLTSucc_iff,
     Hierarchy.imp_iff, Polarity.alt_pi, Hierarchy.le, true_and]
   apply dummy_sigma_to_pi
   definability
   definability
  let phi : 𝚷-[2].Semisentence 1 := .mkPi φ hier
  have hphi : phi = .mkPi φ hier := by rfl
  have ha : 𝚷-[2]-Predicate[V] fun n ↦ ∀ (A B a : V), (∀ x≤(a+n), (a≤x → (x∈A↔x∈B))) → cardfromto A a (n+1) = cardfromto B a (n+1) via phi := .mk fun v ↦ by
   simp only [hphi, HierarchySymbol.Semiformula.val_mkPi, Fin.Fin1.eq_one, Fin.isValue]
   definability
  exact ha.to_definable
  intros A B a h
  have := h a
  rw[add_zero] at this
  have := this (Std.IsPreorder.le_refl a) (Std.IsPreorder.le_refl a)
  by_cases h : a∈ A
  rw[cardfromto_succ_in, cardfromto_succ_in, cardfromto_zero, cardfromto_zero]
  rw[add_zero]
  rw[this] at h
  exact h
  rw[add_zero]
  exact h
  rw[zero_add, cardfromto_one_nin, cardfromto_one_nin]
  rw[this] at h
  exact h
  exact h
  intros A B a h
  have hle : ∀ x,a + x ≤ a + (x + 1) := by simp
  expose_names
  have hiff := h (a+(x+1)) (Std.IsPreorder.le_refl (a+(x+1))) le_self_add
  by_cases h2 : (a+x+1)∈ A
  rw[cardfromto_succ_in, cardfromto_succ_in B]
  have hind := h_1 A B a
  apply ball_to_ball_le at h
  apply hind at h
  rw[h]
  exact (hle x)
  rw [← hiff, ← add_assoc]
  exact h2
  rw[← add_assoc]
  exact h2
  rw[cardfromto_succ_nin, cardfromto_succ_nin B]
  have hind := h_1 A B a
  apply ball_to_ball_le at h
  apply hind at h
  rw[h]
  exact (hle x)
  rw [← hiff, ← add_assoc]
  exact h2
  rw[← add_assoc]
  exact h2

lemma cardfromto_iff_eq' (B A : V)(n : V):  ∀ (a : V), (∀ x≤(a+(n-1)), (a≤x → (x∈A↔x∈B))) → cardfromto A a (n) = cardfromto B a (n) := by
 have := zero_or_succ n
 cases this; expose_names
 intros a h2
 rw[h, cardfromto_zero, cardfromto_zero]
 expose_names; cases h; expose_names
 rw[h, add_minus]
 apply cardfromto_iff_eq

lemma card_length_is_zero (S n : V) : cardfromto S ‖S‖ n =0 := by
 symm
 apply cardfromto_nin_set_zero'
 intros x h h2
 apply bitlength_le_nin
 exact h2

lemma card_over_length_is_zero (k S n: V)(hle2 : ‖S‖≤ k) : cardfromto S k n =0 := by
 symm
 apply cardfromto_nin_set_zero'
 intros x h h2
 apply bitlength_le_nin
 trans
 exact hle2
 exact h2

lemma cardfromto_n_to_len (n S a : V)(hle : ‖S‖ ≤ n): cardfromto S a n = cardfromto S a ‖S‖ := by
 rw[cardfromto_sum' ‖S‖]
 nth_rewrite 2 [card_over_length_is_zero]
 simp
 simp
 exact hle

lemma cardfromto_n_to_len' (n S a : V)(hle : ‖S‖ ≤ n+a): cardfromto S a n = cardfromto S a ‖S‖ := by
 by_cases hle2 : a≤‖S‖
 rw[cardfromto_sum' (‖S‖-a)]
 nth_rewrite 2 [card_over_length_is_zero, cardfromto_sum' (‖S‖-a)]
 nth_rewrite 3 [card_over_length_is_zero]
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
 rw[card_over_length_is_zero, card_over_length_is_zero]
 repeat exact Std.le_of_lt hle2

lemma cardfromto_set_to_len (S a : V): cardfromto S a S = cardfromto S a ‖S‖ := by
 rw[cardfromto_n_to_len]
 simp

lemma cardfromto_over_len_card (n S : V)(hle : ‖S‖ ≤ n) : cardfromto S 0 n = cardinality S := by
 rw[cardfromto_n_to_len, ← cardfromto_set_to_len]
 exact cardfromto_to_card S
 exact hle

lemma cardfromto_split_by (i S a n : V)(hle : a ≤ i)(hle2 : i - a + 1 ≤ n): cardfromto S a n = (cardfromto S a (i-a)) + (cardfromto S i 1) + cardfromto S (a + (i - a + 1)) (n - (i - a + 1)) := by
 rw[cardfromto_sum' (i-a+1), cardfromto_succ_sum_zero]
 have : a+(i-a) = i:= by
  rw[add_comm, minus_add]
  exact hle
 rw[this, zero_add]
 exact hle2

lemma card_split_by (i S:V) : cardinality S = cardfromto S 0 i + cardfromto S i 1 + cardfromto S (i+1) (S-(i+1)) := by
 by_cases h : S ≤  i
 have hle : ‖S‖ ≤ i := by
  trans S
  exact length_le S
  exact h
 rw[card_over_length_is_zero i, card_over_length_is_zero (i+1)]
 rw[cardfromto_over_len_card]
 simp
 exact hle
 trans i
 exact hle
 exact le_self_add
 exact hle
 rw[← cardfromto_to_card, cardfromto_split_by i]
 simp
 exact zero_le i
 simp only [not_le] at h
 simp only [tsub_zero]
 exact lt_iff_succ_le.mp h

lemma insert_empty_card (i :V) : cardinality (insert i (∅:V)) = 1 := by
 have := zero_or_succ i
 cases this; expose_names
 rw[← cardfromto_to_card, cardfromto_sum' 1, cardfromto_one_in, ← cardfromto_nin_set_zero']
 simp only [add_zero]
 rw[h]
 simp only [zero_add, insert_empty_eq, mem_singleton_iff]
 intros x hx hx2
 rw[← zero_add 1] at hx2
 have : 0<x := by exact lt_iff_succ_le.mpr hx2
 exact Ne.symm (ne_of_lt this)
 rw[h]
 simp
 rw[h]
 simp[insert, bitInsert]

 expose_names; cases h; expose_names
 rw[card_split_by i, cardfromto_one_in, ← cardfromto_nin_set_zero', ← cardfromto_nin_set_zero']
 simp
 intros x hx hx2
 simp only [insert_empty_eq, mem_singleton_iff]
 have : i<x := by exact lt_iff_succ_le.mpr hx2
 exact Ne.symm (ne_of_lt this)
 intros x hx hx2
 simp only [insert_empty_eq, mem_singleton_iff]
 rw[zero_add, h, add_minus] at hx
 rw[h]
 intro hc
 rw[hc] at hx
 have : ¬ w + 1 ≤ w := by
  refine Std.not_le.mpr ?_
  simp
 exact this hx
 simp

lemma insert_card (i A : V)(hi : i∉A) : cardinality (insert i A) = cardinality A + 1 := by
  have := zero_or_succ i
  cases this; expose_names
  have := zero_or_succ A
  cases this; expose_names
  rw[h_1, ← emptyset_def, card_empty, zero_add, insert_empty_card]
  expose_names; cases h_1; expose_names
  rw[← cardfromto_to_card, cardfromto_sum' 1, cardfromto_one_in, cardfromto_iff_eq' A]
  rw[← cardfromto_to_card]
  nth_rewrite 2 [cardfromto_sum' 1]
  rw[cardfromto_one_nin, cardfromto_n_to_len]
  nth_rewrite 2 [cardfromto_n_to_len']
  rw[add_comm]
  simp
  rw[h_1, add_minus, zero_add]
  exact length_le (w+1)
  rw[← zero_add 1, h]
  apply length_le_inserted
  repeat rw[← h];exact hi
  rw[h_1]; simp
  intros x hx hx2
  simp only [mem_bitInsert_iff, or_iff_right_iff_imp]
  intro hc
  rw[h] at hc
  rw[hc, zero_add] at hx2
  apply Std.not_lt.mpr at hx2
  have : (0:V)<(1:V) := by exact zero_lt_one' V
  apply hx2 at this
  contradiction
  rw[h]
  simp
  simp only [insert, bitInsert]
  rw[if_neg, h_1]
  simp
  exact hi

  expose_names; cases h; expose_names
  rw[card_split_by i, cardfromto_iff_eq' A, cardfromto_one_in]
  nth_rewrite 2 [cardfromto_iff_eq' A, cardfromto_n_to_len]
  rw[card_split_by i, cardfromto_one_nin]
  nth_rewrite 4 [cardfromto_n_to_len']
  simp only [add_zero, equality]
  rw[add_assoc, add_comm 1, ← add_assoc]
  by_cases h :i+1 < A
  rw[minus_add]
  exact length_le A
  exact Std.le_of_lt h
  refine le_add_of_nonneg_of_le ?_ ?_
  exact zero_le (A - (i + 1))
  apply not_lt.mp at h
  trans A
  exact length_le A
  exact h
  exact hi
  apply length_le_inserted
  exact hi
  intro x hx hx2
  simp only [mem_bitInsert_iff, or_iff_right_iff_imp]
  have : i<x := by exact lt_iff_succ_le.mpr hx2
  have : x≠ i := by exact Ne.symm (ne_of_lt this)
  intro hc
  apply this at hc
  contradiction
  exact mem_insert i A
  intros x hx hx2
  simp only [mem_bitInsert_iff, or_iff_right_iff_imp]
  simp only [zero_add] at hx
  rw[h, add_minus] at hx
  intro hc
  rw[hc, h] at hx
  have : ¬ (w + 1 ≤ w) := by
   apply Std.not_le.mpr
   exact lt_add_one w
  apply this at hx
  contradiction

lemma remove_card (i A : V)(hi : i∈ A) : cardinality (bitRemove i A) + 1 = cardinality A := by
 nth_rewrite 2 [← insert_remove hi]
 rw[insert_card]
 simp

lemma removeBig_card (A:V)(hA : 0<A) : cardinality (removeBig A) + 1 = cardinality A := by
 rw[removeBig, remove_card]
 rw[length_of_pos, add_minus]
 · refine log_mem_of_pos hA
 exact hA

lemma card_succ_set_nempty {A n : V} : n+1 = cardinality A → A ≠ ∅ := by
 intros h hc
 rw[hc, card_empty] at h
 exact succ_ne_zero' n h


lemma card_zero_set_empty (A : V): 0 = cardinality A → A = ∅ := by
 contrapose
 intro h
 rw[neqeq_iff_neq, nonempty_iff] at h
 cases h; expose_names
 rw[card_split_by w, cardfromto_one_in, add_comm, ← add_assoc]
 intro h2
 symm at h2
 apply succ_ne_zero' at h2
 exact h2
 exact h

lemma removeBig_le_succ_set (A:V)(hnem : A≠ ∅ ) : removeBig A + 1 ≤ A := by
 simp only [removeBig, bitRemove]
 rw[if_pos]
 refine succ_le_iff_lt.mpr ?_
 have : 1 ≤ Exp.exp (‖A‖ - 1) := by
  exact one_le_exp (‖A‖ - 1)
 simp only [tsub_lt_self_iff, exp_pos, and_true, gt_iff_lt]
 apply pos_iff_ne_zero.mpr
 exact hnem
 exact len_pred_in_self A hnem

lemma cardinality_bounded (n:V) : ∀ A, n=cardinality A →  n ≤ A := by
 induction n using (pi_succ_induction 1)
 · assumption
 · assumption
 · let φ : Semisentence ℒₒᵣ 1 := “n. ∀ A, (!cardinalityDef n A)→ n≤ A ”
   have hier : Hierarchy 𝚷 1 φ := by
    definability
   let phi : 𝚷-[1].Semisentence 1 := .mkPi φ hier
   have hphi : phi = .mkPi φ hier := by rfl
   have ha : 𝚷-[1]-Predicate[V] fun n ↦ ∀ A, n=cardinality A →  n ≤ A via phi := .mk fun v ↦ by
    simp only [Fin.Fin1.eq_one, Fin.isValue]
    definability
   exact ha.to_definable
 · intro A h
   apply card_zero_set_empty at h
   rw [h, emptyset_def]
 · expose_names
   intro A h2
   have hcard := h2
   have := h (removeBig A)
   rw[← removeBig_card] at h2
   · apply remove_trash at h2
     have hle := this h2
     have := add_le_add_left hle 1
     trans
     · exact this
     · apply removeBig_le_succ_set
       apply card_succ_set_nempty
       exact hcard
   · apply pos_iff_ne_zero.mpr
     exact card_succ_set_nempty hcard

lemma cardinality_bounded' (A: V) : cardinality A ≤ A := by
 apply cardinality_bounded (cardinality A) A rfl
