import Foundation.mycode.basic
import Foundation.mycode.remove

namespace LO.FirstOrder.Arithmetic
set_option linter.style.multiGoal false
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* Peano]

lemma domain_nmem (a b A : V)(hmap: IsMapping A)(hmem : ⟪a, b⟫∈ A) : a ∉ domain (bitRemove ⟪a, b⟫ A) := by
 intro h
 have hb :=  mem_domain_iff.mp h
 rw [IsMapping] at hmap
 have ha := hmap a
 have hc := mem_domain_of_pair_mem hmem
 have hd := ha hc
 cases hd
 expose_names
 cases h_1
 expose_names
 have h_b := right b
 have help : ∀ (x y z : V), ⟪x, y⟫ ∈ z → (fun d ↦ ⟪x, d⟫ ∈ z) y := by
  simp
 have hmem' := help a b A hmem
 apply h_b at hmem'
 cases hb; expose_names
 rw [hmem'] at h_1
 have h1 : ⟪a, w_1⟫ ∈ bitRemove ⟪a, w⟫ A → ⟪a, w_1⟫ ∈ A ∧ ⟪a, w_1⟫ ≠ ⟪a, w⟫ := by
  simp
  tauto
 apply h1 at h_1
 cases h_1; expose_names
 have hw1 := help a w_1 A left_1
 have hw1' := right w_1 hw1
 apply pair_eq_right a at hw1'
 exact right_1 hw1'

lemma remove_domain_remove (a b A : V)(hmap: IsMapping A)(hmem : ⟪a, b⟫∈ A): bitRemove a (domain (bitRemove (pair a b) A)) = (domain (bitRemove (pair a b) A)) := by
 refine nmem_remove a (domain (bitRemove ⟪a, b⟫ A)) ?_
 apply domain_nmem
 exact hmap
 exact hmem

lemma domain_remove (x y s : V)(hmap: IsMapping s)(hmem : ⟪x, y⟫∈ s) : domain (bitRemove ⟪x, y⟫ s) = bitRemove x (domain s) := by
 symm
 nth_rewrite 1 [← remove_union ⟪x, y⟫ s]
 rw[domain_union, union_remove, singleton_domain_remove, union_empty_eq_right]
 rw[remove_domain_remove]
 exact hmap
 repeat exact hmem

lemma union_mapping_mapping (A B : V): IsMapping (A∪B) → IsMapping A ∧ IsMapping B := by
 simp only [IsMapping, domain_union, mem_cup_iff]
 intro h
 constructor
 intros a h
 expose_names
 have hex := h_1 a (Or.inl h)
 apply mem_domain_iff.mp at h
 cases h; cases hex; expose_names; cases h_2; expose_names
 exists w
 simp only
 simp only at right
 constructor
 exact h
 have weqw1 := right w (Or.inl h)
 intros y h2
 have yeqw1 := right y (Or.inl h2)
 rw[yeqw1,weqw1]
 intros a h
 expose_names
 have hex := h_1 a (Or.inr h)
 apply mem_domain_iff.mp at h
 cases h; cases hex; expose_names; cases h_2; expose_names
 exists w
 simp only
 simp only at right
 constructor
 exact h
 have weqw1 := right w (Or.inr h)
 intros y h2
 have yeqw1 := right y (Or.inr h2)
 rw[yeqw1,weqw1]

lemma ran_under_subset_iff (S r : V) : (range S ⊆ under r) ↔  (∀ x ∈ range S, x < r) := by
 constructor
 intro hsub
 apply subset_iff.mp at hsub
 intros x hx
 apply mem_under_iff.mp
 exact hsub x hx
 intro hran
 apply subset_iff.mpr
 simp only [mem_under_iff]
 exact hran

 @[simp] lemma range_bound (s : V) : range s ≤ 2 * s := le_iff_lt_succ.mpr
  <| lt_of_lt_log (by simp) (by
    simp only [mem_range_iff, forall_exists_index]
    intro i x hix
    have hix' := hix
    apply le_log_of_mem at hix
    apply le_iff_lt_succ.mp at hix
    rw [← log_two_mul_add_one_of_pos] at hix
    apply lt_of_le_of_lt
    · exact le_pair_right x i
    · exact hix
    exact pos_of_nonempty hix')

lemma iff_in_F_latter_in_range (a F : V) : (∃ b ∈ range F, pair a b ∈ F) ↔ (∃ b, pair a b ∈ F) := by
 constructor
 intro h
 cases h; expose_names
 exists w
 exact h.right
 intro h
 cases h; expose_names
 exists w
 constructor
 apply mem_range_iff.mpr
 exists a
 repeat exact h
