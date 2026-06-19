import Foundation.mycode.basic
import Foundation.mycode.remove
import Foundation.mycode.mapping

namespace LO.FirstOrder.Arithmetic
set_option linter.style.multiGoal false
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* Peano]

lemma under_empty (n: V)(ue:under n = ∅ ): n=0 := by
 have h1 := zero_or_succ n
 have h : ((Exp.exp n) -1 =0 → n=0) := by
  intro ha
  apply add_trash 1 at ha
  rw[zero_add, tsub_add_cancel_of_le] at ha
  cases h1
  assumption
  expose_names
  cases h
  expose_names
  have h2: Exp.exp n >  1 := by
   rw [h, exp_succ]
   refine one_lt_mul_of_lt_of_le' ?_ ?_
   simp
   exact one_le_exp w
  have h3 := Or.intro_left (Exp.exp n < 1) h2
  have h4 := lt_or_gt_iff_ne'.mp h3
  contradiction
  exact one_le_exp n
 rw[under] at ue
 exact h ue

lemma lh_zero_seq_empty {S:V}(lz: lh S =0)(seq: Seq S) : S = ∅ := by
 exact Seq.isempty_of_lh_eq_zero seq lz

lemma seqCons_insert (S x:V): seqCons S x = insert (pair (lh S) x) S := by
 simp[seqCons]

lemma remove_under (y:V) : bitRemove (y-1) (under y) = under (y-1) := by
 apply mem_ext
 simp only [mem_bitRemove_iff, ne_eq, mem_under_iff]
 intro i
 constructor
 intro h
 cases h
 expose_names
 have hle : i≤ y-1 := by exact le_sub_one_of_lt right
 exact Std.lt_of_le_of_ne hle left
 intro h
 constructor
 exact ne_of_lt h
 trans y-1
 exact h
 have ha := zero_or_succ y
 cases ha; expose_names
 rw[h_1] at h
 exfalso
 rw [zero_tsub 1] at h
 exact not_lt_zero h
 expose_names
 cases h_1; expose_names
 refine pred_lt_self_of_pos ?_
 rw [h_1]
 refine add_pos_iff.mpr ?_
 right
 exact zero_lt_one' V

lemma last_in_seq {y w : V} (h : lh y = w + 1)(s : Seq y) : ⟪(lh y) - 1, znth y ((lh y) - 1)⟫ ∈ y := by
  refine Seq.znth s ?_
  rw [h]
  simp

lemma seqCons_znth_last (s x : V)(hs : Seq s) : znth (seqCons s x) (lh s) = x := by
 refine Seq.znth_eq_of_mem ?_ ?_
 refine Seq.seqCons hs x
 exact (lh_mem_seqCons_iff hs).mpr rfl

lemma remove_seq{y:V}(h : lh y = w + 1)(s : Seq y) : Seq (bitRemove ⟪(lh y) - 1, znth y ((lh y) - 1)⟫ y) := by
  rw [Seq]
  have hs := s
  rw[Seq] at s
  cases s; expose_names
  constructor
  rw[← remove_union  (⟪(lh y) - 1, znth y ((lh y) - 1)⟫) y] at left
  apply union_mapping_mapping at left
  exact left.left
  apply last_in_seq h
  exact hs
  have hlh := (lh_prop y).left hs
  exists ((lh y)-1)
  rw[domain_remove, hlh, remove_under]
  exact left
  exact last_in_seq h hs

lemma seq_empty_or_cons {y : V}(s : Seq y) : y=∅ ∨ y = seqCons (bitRemove (pair ((lh y)-1) (znth y ((lh y)-1))) y) (znth y ((lh y)-1)) := by
 have h := zero_or_succ (lh y)
 cases h
 expose_names
 left
 exact Seq.isempty_of_lh_eq_zero s h
 expose_names
 cases h
 expose_names
 right
 rw [seqCons_insert]
 have hin : ⟪(lh y) - 1, znth y ((lh y) - 1)⟫ ∈ y := by
  refine Seq.znth s ?_
  rw [h]
  simp
 have hmap : IsMapping y := by
  rw [Seq] at s
  exact s.left
 have hseq : Seq (bitRemove ⟪(lh y) - 1, znth y ((lh y) - 1)⟫ y) := by
  rw [Seq]
  constructor
  rw[Seq] at s
  cases s; expose_names
  rw[← remove_union  (⟪(lh y) - 1, znth y ((lh y) - 1)⟫) y] at left
  apply union_mapping_mapping at left
  exact left.left
  exact hin
  have hlh := (lh_prop y).left s
  exists ((lh y)-1)
  rw[domain_remove, hlh, remove_under]
  exact hmap
  exact hin
 have ha : lh (bitRemove ⟪(lh y) - 1, znth y ((lh y) - 1)⟫ y)= (lh y)-1 := by
  have hlh := (lh_prop (bitRemove ⟪(lh y) - 1, znth y ((lh y) - 1)⟫ y)).left hseq
  rw[domain_remove] at hlh
  have hlhy := (lh_prop y).left s
  rw[hlhy, remove_under] at hlh
  apply under_inj.mp at hlh
  symm
  exact hlh
  exact hmap
  exact hin
 rw [ha,insert_remove]
 exact hin

 lemma nonempty_seq_cons (y x :V)(hlh :lh y = x+1) (hs : Seq y):y= seqCons (bitRemove (pair ((lh y)-1) (znth y ((lh y)-1))) y) (znth y ((lh y)-1)) := by
 have h := seq_empty_or_cons hs
 cases h
 expose_names
 rw[h,lh_empty] at hlh
 symm at hlh
 apply succ_ne_zero' at hlh
 contradiction
 assumption

lemma lh_one_singleton {y:V}(s : Seq y)(lh1 : lh y=(1:V)): y= !⟦znth y 0⟧ := by
 have hdom := lh_prop y
 cases hdom
 expose_names
 have ha := left s
 rw[lh1] at ha
 have hin : (0:V) ∈ under (1:V) := by simp
 rw [← ha] at hin
 apply mem_domain_iff.mp at hin
 have hb : ∀(b:V), (b∈ under (1:V) → b=(0:V)) := by simp
 have hc : ∀ (c:V), (∃ (d:V), pair c d ∈ y) → c=0 := by
  intros a h
  apply mem_domain_iff.mpr at h
  rw [ha] at h
  exact hb a h
 have hy := seq_empty_or_cons s
 cases hy
 expose_names
 rw [h,lh_empty] at lh1
 exfalso
 exact zero_ne_one lh1
 expose_names
 have hlh1 := lh1
 rw[← zero_add 1] at lh1
 have hi := remove_seq lh1 s
 rw[zero_add, h, Seq.lh_seqCons] at lh1
 apply add_eq_imp_zero at lh1
 apply lh_zero_seq_empty at lh1
 apply lh1 at hi
 rw[hi] at h
 rw [hlh1, tsub_self 1] at h
 exact h
 exact hi

lemma seqCons_nonempty (s x : V) : seqCons s x ≠ ∅  := by
 rw[seqCons]
 refine nonempty_iff.mpr ?_
 exists ⟪lh s, x⟫
 simp

lemma seqCons_znth (s i x : V)(hs : Seq s)(hi : i < lh s) : znth s i = znth (seqCons s x) i := by
 refine Eq.symm (Seq.znth_eq_of_mem ?_ ?_)
 exact Seq.seqCons hs x
 have h : ⟪i, znth s i⟫ ∈ s := by exact Seq.znth hs hi
 exact (Seq.mem_seqCons_iff_of_lt hi).mpr h

lemma lh_succ_nempty {s a:V}(hlh : lh s=a+1)(hseq : Seq s): s≠ ∅ := by
 have h := nonempty_seq_cons s a hlh hseq
 rw[h]
 apply seqCons_nonempty

lemma znth_le_self (S i: V): znth S i ≤ S := by
 cases' (Classical.em (Seq S)) with hs hns
 cases' (Classical.em (i< lh S)) with hlh hnlh
 have h := Seq.znth hs hlh
 apply lt_of_mem at h
 trans
 · apply le_of_pair_right i
 · exact Std.le_of_lt h
 rw[znth_prop_not]
 exact zero_le S
 right
 exact Std.not_lt.mp hnlh
 rw[znth_prop_not]
 · exact zero_le S
 · tauto

lemma under_le (a A : V) : a∈ A → under a ≤ A := by
 intro h
 rw[under]
 apply exp_le_of_mem at h
 trans (Exp.exp a)
 simp
 exact h

lemma ex_Seq_containing (a:V) : ∃ (s:V), Seq s ∧ a∈ range s := by
 exists seqCons (∅:V) a
 simp only [singleton_seq, true_and]
 refine mem_range_iff.mpr ?_
 exists 0
 simp

lemma in_seqCons (S a b: V) : a ∈ seqCons S b → a ∈ S ∨ a= pair (lh S) b := by
 simp[seqCons]
 tauto
lemma in_singleton {a x:V}(h :x∈ !⟦a⟧) : x= pair 0 a := by
 apply in_seqCons at h
 cases h; expose_names
 apply not_mem_empty at h
 contradiction
 expose_names
 rw [lh_empty] at h
 exact h

 lemma znth_of_empty (n: V) : znth ∅ n = 0 := by
 apply znth_prop_not
 right
 rw[lh_empty]
 simp
