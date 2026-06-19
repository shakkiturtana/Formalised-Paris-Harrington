import Foundation.mycode.basic
namespace LO.FirstOrder.Arithmetic
set_option linter.style.multiGoal false
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* Peano]

lemma nmem_remove : ∀ n S : V, ¬n∈S → bitRemove n S = S := by
  intros n S h
  simp only [bitRemove, ite_eq_right_iff]
  intro h2
  contradiction

def _root_.LO.FirstOrder.Arithmetic.removeN : 𝚺₀.Semisentence 3 := .mkSigma
  “S' n S. (¬ n ∈ S ∧  S'=S) ∨  (n ∈ S ∧  ∃ e <⁺ S, !expDef e n ∧ !subDef S' S e )”

noncomputable def removeBig (S: V) : V := bitRemove ((Length.length S) - 1) S

def _root_.LO.FirstOrder.Arithmetic.removeBigDef : 𝚺₀.Semisentence 2 := .mkSigma
  “A B. ∃ l<⁺B, ∃ big <⁺ l, !lengthDef l B ∧ !subDef big l 1 ∧ !removeN A big B”

lemma removeBig_graph (A B : V) : A = removeBig B ↔ ∃ l ≤ B, ∃ big ≤  l, l=Length.length B ∧ big=l-1 ∧ A = bitRemove big B := by
  constructor; intro h
  exists Length.length B
  constructor
  exact length_le B
  exists (Length.length B) - 1
  constructor
  simp
  constructor; rfl
  constructor; rfl
  rw[h]
  simp only [removeBig]
  intro h; cases h; expose_names; cases h; expose_names; cases right; expose_names; cases h; expose_names; cases right; expose_names; cases right; expose_names
  rw [right, left_3, left_2]
  simp[removeBig]

lemma remove_graph (A n B : V) :
    A = bitRemove n B ↔ (n ∉ B ∧ A = B) ∨ (n ∈ B ∧ ∃ e ≤ B, e = Exp.exp n ∧ A = B - e) := by
  constructor
  intro h
  by_cases h2 : n ∈ B
  right
  constructor
  assumption
  exists Exp.exp n
  constructor
  exact exp_le_of_mem h2
  constructor
  rfl
  rw[h]
  simp only [bitRemove, ite_eq_left_iff]
  intro h2; contradiction
  constructor
  constructor
  assumption
  rw[h]
  simp only [bitRemove, ite_eq_right_iff]
  intro h2; contradiction
  intro h
  cases h; expose_names; cases h; expose_names
  rw[right]
  simp only [bitRemove, right_eq_ite_iff]
  intro h2; contradiction
  expose_names; cases h; expose_names; cases right; expose_names; cases h; expose_names; cases right; expose_names
  rw [left_2] at right
  rw [right]
  simp only [bitRemove, left_eq_ite_iff]
  intro h2; contradiction
#check nmem_remove
instance removeN_defined : 𝚺₀-Function₂[V] bitRemove via removeN := .mk fun v ↦ by simp [removeN, remove_graph]
instance removeN_definable : 𝚺₀-Function₂[V] bitRemove := removeN_defined.to_definable
instance removeN_definable' (Γ) : Γ-Function₂[V] bitRemove := removeN_definable.of_zero
instance removeBig_defined : 𝚺₀-Function₁[V] removeBig via removeBigDef := .mk fun v ↦ by
  simp[removeBigDef, removeBig_graph]
instance removeBig_definable : 𝚺₀-Function₁[V] removeBig := removeBig_defined.to_definable
instance removeBig_definable' (Γ) : Γ-Function₁[V] removeBig := removeBig_definable.of_zero

lemma remove_insert (n S : V) (h: ¬n ∈ S) : bitRemove n (insert n S) = S := by
  simp only [bitRemove, mem_bitInsert_iff, true_or, ↓reduceIte]
  rw[insert_eq]
  simp only [bitInsert]
  refine Eq.symm (eq_tsub_of_add_eq ?_)
  symm
  simp only [ite_eq_right_iff, left_eq_add]
  intro h2
  contradiction

lemma remove_union (a s : V)(ha:a∈s) : (bitRemove a s) ∪ {a} = s := by
 apply mem_ext
 simp only [mem_cup_iff, mem_bitRemove_iff, ne_eq, mem_singleton_iff]
 intro i
 constructor
 intro h
 cases h
 expose_names; cases h; assumption
 expose_names
 rw [h]
 exact ha
 intro h
 have hem := Classical.em (i=a)
 cases hem
 right; assumption
 left
 expose_names
 exact And.intro h_1 h

lemma union_remove (A B x : V): bitRemove x (A ∪ B) = (bitRemove x A) ∪ (bitRemove x B) := by
 apply mem_ext
 simp only [mem_bitRemove_iff, ne_eq, mem_cup_iff]
 intro i
 tauto

lemma singleton_remove_empty (a:V): bitRemove a {a} = ∅ := by
 apply mem_ext
 simp

lemma singleton_domain_remove (a b:V): bitRemove a (domain {(pair a b)})=∅ := by
 apply mem_ext
 simp

lemma removeBig_subset (A : V) : removeBig A ⊆ A := by
 rw[removeBig]
 apply bitRemove_susbset
