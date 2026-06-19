import Foundation.mycode.basic
namespace LO.FirstOrder.Arithmetic
set_option linter.style.multiGoal false
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* Peano]

lemma under_le (a A : V) : a∈ A → under a ≤ A := by
 intro h
 rw[under]
 apply exp_le_of_mem at h
 trans (Exp.exp a)
 simp
 exact h

lemma bitlength_max_set (A : V) : ∀ a∈ A, a ≤ (Length.length A)-1 := by
 intro a ha
 have h := zero_or_succ A
 cases h; expose_names
 rw [h] at ha
 rw [← emptyset_def] at ha
 apply not_mem_empty at ha
 contradiction
 expose_names; cases h; expose_names
 rw [length_of_pos, add_minus]
 exact le_log_of_mem ha
 rw[h]
 exact succ_gt_zero w

lemma length_pred_in (A:V)(hpos : 0<A): (Length.length A)-1 ∈ A := by
 rw[length_of_pos, add_minus]
 exact log_mem_of_pos hpos
 exact hpos

lemma if_ex_lt_set_le (A B : V)(hpos : 0<B) : (∀ a∈ A, ∃ b ∈ B, a<b) → A≤ B := by
 intro h
 trans
 have : A ≤ (under ((Length.length B)-1)) := by
  apply le_of_subset
  apply subset_iff.mpr
  intros x hx
  apply mem_under_iff.mpr
  have h' := h x hx
  cases h'; expose_names; cases h_1; expose_names
  have hl := bitlength_max_set B w left
  apply lt_of_lt_of_le
  exact right
  exact hl
 exact this
 apply under_le
 apply length_pred_in
 exact hpos

lemma bitlength_zero_set_empty (S : V) : ‖S‖=0 → S=∅ := by
 contrapose
 intro h
 have hlen := length_eq_binaryLength S
 rw[emptyset_def, neqeq_iff_neq, ← pos_iff_ne_zero] at h
 rw[if_pos] at hlen
 rw[hlen]
 simp
 exact h


lemma bitlength_le_nin (S a : V) : ‖S‖ ≤ a → a∉S := by
 by_cases h :‖S‖=0
 apply bitlength_zero_set_empty at h
 intro h2
 rw[h]
 simp
 contrapose
 have h2 := bitlength_max_set S a
 intros ha
 simp only [not_le]
 apply lt_of_le_of_lt
 exact h2 ha
 refine pred_lt_self_of_pos ?_
 rw[neqeq_iff_neq, ← pos_iff_ne_zero] at h
 exact h

lemma set_bounded (a A : V) : a ∈ A → a ≤ A := by
 contrapose
 intro h
 apply bitlength_le_nin
 have hle : A ≤ a := by exact Std.le_of_not_ge h
 trans A
 exact length_le A
 exact hle

lemma length_le_inserted (A i : V)(hi : i∉A): ‖A‖ ≤ (insert i A) - (i + 1) := by
 trans A
 exact length_le A
 simp only [insert, bitInsert]
 rw[if_neg, add_minus_assoc]
 exact le_self_add
 exact succ_le_iff_lt.mpr (lt_exp i)
 exact hi

lemma len_pred_in_self (w:V)(hw :w≠ ∅ ) : ‖w‖ - 1 ∈ w := by
 rw[length_of_pos, add_minus]
 · refine log_mem_of_pos ?_
   exact pos_of_ne_zero hw
 exact pos_of_ne_zero hw
