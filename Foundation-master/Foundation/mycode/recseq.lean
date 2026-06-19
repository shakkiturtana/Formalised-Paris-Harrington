import Foundation.mycode.seq
import Foundation.mycode.inductionhelp

namespace LO.FirstOrder.Arithmetic
set_option linter.style.multiGoal false
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* Peano]
instance one_le_plus_two : Fact (1≤ k+2) := by
 refine { out := ?_ }
 exact Nat.le_add_left 1 (k + 1)

set_option maxHeartbeats 1000000000
lemma exists_unique_Seq (f:V → V)(hf : 𝚺-[k]-Function₁ f)(n a:V):
∃ (S : V),(Seq S∧ lh S = n ∧ (S=∅ ∨ (S≠ ∅ ∧ znth S 0 = a))∧ ∀ i< (n-1),f (znth S i)= znth S (i+1)) ∧
   ∀ (y : V), (Seq y∧ lh y = n ∧ (y=∅ ∨ (y≠ ∅ ∧ znth y 0 = a)) ∧ ∀ i< (n-1),f (znth y i)= znth y (i+1))  → y = S := by
   expose_names
   induction n using (sigma_succ_induction (k+2))
   · exact inst
   · exact inst_1
   have h := zero_or_succ k
   cases h; expose_names
   rw[h, zero_add]
   apply HierarchySymbol.Definable.ex
   apply HierarchySymbol.Definable.and
   definability
   apply dummy_pi_to_sigma_def
   definability
   expose_names; cases h; expose_names
   have hier : 𝚺-[k+1].Definable fun w ↦ ∃ x,∃ y, x = znth (w (1:Fin 3)) (w 0)∧ y= znth (w 1) ((w 0)+1) ∧ f x = y := by
    apply HierarchySymbol.Definable.ex
    apply HierarchySymbol.Definable.ex
    apply HierarchySymbol.Definable.and
    simp only [Nat.reduceAdd, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.succ_two_eq_three]
    definability
    apply HierarchySymbol.Definable.and
    definability
    simp only [Nat.reduceAdd, Fin.isValue, Fin.succ_zero_eq_one]
    apply sigma_succ_def
    definability
   have : ∀ (w: (Fin 3)→ V), (f (znth (w 1) (w 0)) = znth (w 1) (w 0 + 1)) ↔ (∃ x,∃ y, x = znth (w (1:Fin 3)) (w 0)∧ y= znth (w 1) ((w 0)+1) ∧ f x = y) := by
    intro w
    constructor
    tauto
    intro h
    cases h; expose_names; cases h_1; expose_names
    rw[← h_1.left, ← h_1.right.left]
    exact h_1.right.right

   have hier2 := HierarchySymbol.Definable.of_iff hier this
   have hier' : 𝚺-[k+1].Definable fun w ↦ ∃ x,∃ y, x = znth (w (1:Fin 4)) (w 0)∧ y= znth (w 1) ((w 0)+1) ∧ f x = y := by
    apply HierarchySymbol.Definable.ex
    apply HierarchySymbol.Definable.ex
    apply HierarchySymbol.Definable.and
    simp only [Nat.reduceAdd, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.succ_two_eq_three]
    definability
    apply HierarchySymbol.Definable.and
    definability
    simp only [Nat.reduceAdd, Fin.isValue, Fin.succ_zero_eq_one]
    apply sigma_succ_def
    definability
   have t : ∀ (w: (Fin 4)→ V), (f (znth (w 1) (w 0)) = znth (w 1) (w 0 + 1)) ↔ (∃ x,∃ y, x = znth (w (1:Fin 4)) (w 0)∧ y= znth (w 1) ((w 0)+1) ∧ f x = y) := by
    intro w
    constructor
    tauto
    intro h
    cases h; expose_names; cases h_1; expose_names
    rw[← h_1.left, ← h_1.right.left]
    exact h_1.right.right

   have hier2 := HierarchySymbol.Definable.of_iff hier this
   have hier2' := HierarchySymbol.Definable.of_iff hier' t
   apply HierarchySymbol.Definable.ex
   apply HierarchySymbol.Definable.and
   simp only [Nat.reduceAdd, Fin.isValue, Fin.Fin1.eq_one, Fin.succ_zero_eq_one, ne_eq]
   apply HierarchySymbol.Definable.and
   refine HierarchySymbol.Definable.comp₁ ?_
   exact HierarchySymbol.Definable.equal' 0 (Fin.succ 0)
   apply HierarchySymbol.Definable.and
   definability
   apply HierarchySymbol.Definable.and
   definability
   apply HierarchySymbol.Definable.ball_lt'
   definability
   simp only [Nat.reduceAdd, Fin.isValue, Fin.succ_zero_eq_one]

   apply sigma_succ_def at hier2
   exact hier2
   apply dummy_pi_to_sigma_def
   apply HierarchySymbol.Definable.all
   apply HierarchySymbol.Definable.imp
   simp only [SigmaPiDelta.alt_pi, Nat.reduceAdd, Fin.isValue, Fin.Fin1.eq_one,
     Fin.succ_zero_eq_one, Fin.succ_one_eq_two, ne_eq]
   apply HierarchySymbol.Definable.and
   refine HierarchySymbol.Definable.comp₁ ?_
   exact HierarchySymbol.Definable.equal' 0 (Fin.succ 0)
   apply HierarchySymbol.Definable.and
   definability
   apply HierarchySymbol.Definable.and
   definability
   apply HierarchySymbol.Definable.ball_lt'
   definability
   simp only [Nat.reduceAdd, Fin.isValue, Fin.succ_zero_eq_one]
   exact hier2'
   definability

   exists ∅
   constructor
   simp only [seq_empty, lh_empty, ne_eq, not_true_eq_false, false_and, or_false, zero_tsub,
     not_lt_zero, IsEmpty.forall_iff, implies_true, and_self]
   intros y h
   cases h; expose_names; cases right; expose_names
   apply Seq.isempty_of_lh_eq_zero
   exact left
   exact left_1

   expose_names
   cases h
   expose_names
   cases h
   expose_names
   cases left
   expose_names
   cases right_1
   expose_names
   cases right_1
   expose_names
   cases left_2
   expose_names
   exists seqCons ∅ a
   rw [h,lh_empty] at left_1
   rw[← left_1]
   simp only [singleton_seq, seq_empty, Seq.lh_seqCons, lh_empty, zero_add, ne_eq, tsub_self,
     not_lt_zero, IsEmpty.forall_iff, implies_true, and_true, true_and, and_imp]
   constructor
   right
   simp only [znth, singleton_seq, seq_empty, Seq.lh_seqCons, lh_empty, zero_add,
     iff_le_one_eq_zero, and_self, mem_singleton_seq_iff, forall_const, not_true_eq_false,
     IsEmpty.forall_iff, and_true, Classical.choose!_eq_iff_left]
   refine nonempty_iff.mpr ?_
   exists (pair 0 a)
   simp
   intros y h1 h2 h3
   cases h3
   expose_names
   rw [h_1, lh_empty] at h2
   apply zero_ne_one at h2
   contradiction
   expose_names; cases h_1; expose_names
   apply lh_one_singleton at h2
   rw [right_2] at h2
   exact h2
   exact h1

   nth_rewrite 2 4 [← left_1]
   exists seqCons w (f (znth w ((lh w)-1)))
   constructor
   constructor
   apply Seq.seqCons
   assumption
   expose_names
   have hlt0 : 0 < lh w := by
    have h' := zero_or_succ (lh w)
    cases h'
    expose_names
    have h' := lh_zero_seq_empty h_1 left
    exfalso
    exact h.left h'
    expose_names; cases h_1; expose_names
    rw [h_1]
    exact succ_gt_zero w_1
   constructor
   rw [Seq.lh_seqCons]
   apply add_trash 1
   exact left_1
   exact left
   constructor
   expose_names
   rw [← seqCons_znth]
   right
   constructor
   apply seqCons_nonempty
   exact h.right
   exact left
   exact hlt0

   intro i
   rw [add_minus]
   intro hi
   apply lt_if_eq_or_lt at hi
   cases hi; expose_names
   rw [h_1, minus_add,seqCons_znth_last,← seqCons_znth]
   exact left
   refine pred_lt_self_of_pos ?_
   exact hlt0
   exact left
   exact pos_iff_one_le.mp hlt0
   expose_names
   rw[← left_1] at right_1
   have ind := right_1 i h_1
   rw[← seqCons_znth, ← seqCons_znth]
   exact ind
   exact left
   exact lt_tsub_iff_right.mp h_1
   exact left
   trans
   exact h_1
   exact pred_lt_self_of_pos hlt0

   intros y hbig
   have hseq := hbig.left
   have hlh := hbig.right.left
   have hlh2 := hlh
   have hor := hbig.right.right.left
   have hall := hbig.right.right.right
   have hy := nonempty_seq_cons y x hlh hseq
   let y' : V := bitRemove ⟪(lh y) - 1, znth y ((lh y) - 1)⟫ y
   have ind := right y'
   have hr := remove_seq hlh hseq
   rw [hy, Seq.lh_seqCons] at hlh2
   apply remove_trash 1 at hlh2
   cases hor
   expose_names
   rw [h_1, lh_empty] at hlh
   symm at hlh
   apply succ_ne_zero' at hlh
   contradiction
   expose_names

   have h' := zero_or_succ x
   cases h'; expose_names
   rw[h_2] at left_1
   apply lh_zero_seq_empty at left_1
   apply left_1 at left
   apply h.left at left
   contradiction
   expose_names
   cases h_2; expose_names
   have hall' : ∀ i < (x - 1), (f (znth (bitRemove ⟪(lh y) - 1, znth y ((lh y) - 1)⟫ y) i) = znth (bitRemove ⟪(lh y) - 1, znth y ((lh y) - 1)⟫ y) (i + 1)) := by
    intros i h
    rw [left_1, add_minus] at hall
    have ha := hall i
    have hlt :i<x := by
     trans
     exact h
     refine pred_lt_self_of_pos ?_
     rw[h_2]
     simp
    apply ha at hlt
    rw [hy,← seqCons_znth, ← seqCons_znth] at hlt
    exact hlt
    exact hr
    rw[hlh2]
    exact lt_tsub_iff_right.mp h
    exact hr
    rw [hlh2]
    trans
    exact h
    refine pred_lt_self_of_pos ?_
    rw[h_2]
    simp
   have hor' : (y' = ∅ ∨ y' ≠ ∅ ∧ znth y' 0 = a) := by
    right
    constructor
    rw [h_2] at hlh2
    exact lh_succ_nempty hlh2 hr
    cases h_1
    expose_names
    rw[hy, ← seqCons_znth] at right_2
    exact right_2
    exact hr
    rw[hlh2, h_2]
    exact succ_gt_zero w_1
   have fin := ind (And.intro hr (And.intro hlh2 (And.intro hor' hall')))
   have hall2 := hall ((lh w) -1)
   rw [add_minus, left_1] at hall2
   have h : 0<x := by rw[h_2]; simp
   have nxt := hall2 (pred_lt_self_of_pos h)
   rw[minus_add, ← left_1] at nxt
   have h' : lh w = (lh y)-1 := by
    apply remove_trash 1
    rw[minus_add]
    rw[left_1, hlh]
    rw[hlh]
    simp
   nth_rewrite 2 [h'] at nxt
   nth_rewrite 1 [hy, ← seqCons_znth] at nxt
   nth_rewrite 1 [← fin]
   nth_rewrite 1 [← fin]
   rw[nxt]
   exact hy
   exact hr
   rw[left_1, hlh2]
   simp only [tsub_lt_self_iff, iff_le_one_eq_zero, and_true]
   exact h
   exact pos_iff_one_le.mp h
   exact hr
set_option maxHeartbeats 200000

lemma exists_unique_Seq' {n:ℕ }(f:V → V)(hf : 𝚺-[n]-Function₁ f)(n a:V):
∃! (S : V),(Seq S∧ lh S = n ∧ (S=∅ ∨ (S≠ ∅ ∧ znth S 0 = a))∧ ∀ i< (n-1),f (znth S i)= znth S (i+1)) := by
 apply exists_unique_Seq
 exact hf

noncomputable instance dec (P : V→ Prop)(a:V) : Decidable (P a) := by exact Classical.propDecidable (P a)

noncomputable def rec_seq (f:V → V)(hf : 𝚺-[n]-Function₁ f)(a n:V) : V := Classical.choose! (exists_unique_Seq' f hf n a)
noncomputable def compose_n (f:V → V)(hf : 𝚺-[n]-Function₁ f)(start n:V) : V :=  let S :=(rec_seq f hf start (n+1))
(znth S (n))

lemma pair_any (p : V) : p = pair (unpair p).1 (unpair p).2 := by simp

lemma rec_seq_prop (f:V → V)(hf : 𝚺-[k]-Function₁ f)(a n:V) : (Seq (rec_seq f hf a n)∧ lh (rec_seq f hf a n) = n ∧ ((rec_seq f hf a n)=∅ ∨ ((rec_seq f hf a n)≠ ∅ ∧ znth (rec_seq f hf a n) 0 = a))∧ ∀ i< (n-1),f (znth (rec_seq f hf a n) i)= znth (rec_seq f hf a n) (i+1)) := Classical.choose!_spec (exists_unique_Seq' f hf n a)
lemma rec_seq_seq (f:V → V)(hf : 𝚺-[k]-Function₁ f)(a n:V) : Seq (rec_seq f hf a n) := by
 exact (rec_seq_prop f hf a n).left
lemma rec_seq_lh (f:V → V)(hf : 𝚺-[k]-Function₁ f)(a n:V) : lh (rec_seq f hf a n) = n := by
 exact (rec_seq_prop f hf a n).right.left

lemma rec_seq_uniq (f:V → V)(hf : 𝚺-[k]-Function₁ f)(a n S :V) : (Seq S∧ lh S = n ∧ (S=∅ ∨ S≠ ∅ ∧ znth S 0 = a)∧ ∀ i< (n-1),f (znth S i)= znth S (i+1)) → S=rec_seq f hf a n := by
 intro h
 have h2 := exists_unique_Seq f hf n a
 cases h2; expose_names
 have hall := h_1.right
 have hs := hall S h
 have hr := hall (rec_seq f hf a n) (rec_seq_prop f hf a n)
 rw[hs, hr]

lemma rec_seq_zero (f : V→ V)(hf : 𝚺-[k]-Function₁ f)(a  : V) : rec_seq f hf a 0 = ∅  := by
 have h := rec_seq_prop f hf a 0
 have h' := lh_zero_seq_empty h.right.left h.left
 exact h'

lemma rec_seq_one (f : V→ V)(hf : 𝚺-[k]-Function₁ f)(a  : V) : rec_seq f hf a 1 = seqCons ∅ a := by
 symm
 apply rec_seq_uniq
 constructor
 exact singleton_seq a
 constructor
 rw[Seq.lh_seqCons, lh_empty, zero_add]
 exact seq_empty
 constructor
 right
 constructor
 exact seqCons_nonempty ∅ a
 refine Seq.znth_eq_of_mem ?_ ?_
 simp
 simp
 simp

lemma rec_seq_succ (f : V→ V)(hf : 𝚺-[k]-Function₁ f)(a n  : V)(hn : n ≠ 0) : rec_seq f hf a (n+1) = seqCons (rec_seq f hf a n) (f (znth (rec_seq f hf a n) ((lh (rec_seq f hf a n))-1))) := by
   have hbig2 := rec_seq_prop f hf a n
   have hbig := rec_seq_prop f hf a (n+1)
   have hseq := hbig.left
   have hlh := hbig.right.left
   have hlh2 := hlh
   have hor := hbig.right.right.left
   have hall := hbig.right.right.right
   let y := rec_seq f hf a (n + 1)
   have hy' : y = rec_seq f hf a (n + 1) := by rfl
   have hy := nonempty_seq_cons y n hlh hseq
   let y' : V := bitRemove ⟪(lh y) - 1, znth y ((lh y) - 1)⟫ y
   have hyp : y'=bitRemove ⟪(lh y) - 1, znth y ((lh y) - 1)⟫ y := by rfl
   --have ind := right y'
   have hr := remove_seq hlh hseq
   rw [←hy', hy, Seq.lh_seqCons] at hlh2
   apply remove_trash 1 at hlh2
   cases hor
   expose_names
   rw [h, lh_empty] at hlh
   symm at hlh
   apply succ_ne_zero' at hlh
   contradiction
   expose_names


   have hseq2 := hbig2.left
   have hlh3 := hbig2.right.left
   have hor2 := hbig2.right.right.left
   cases hor2; expose_names
   rw[h_1, lh_empty] at hlh3
   symm at hlh3
   apply hn at hlh3
   contradiction
   have hall2 := hbig2.right.right.right
   have h' := zero_or_succ n
   cases h'; expose_names
   apply hn at h_2
   contradiction
   expose_names
   cases h_2; expose_names
   have hall' : ∀ i < (n - 1), (f (znth (bitRemove ⟪(lh y) - 1, znth y ((lh y) - 1)⟫ y) i) = znth (bitRemove ⟪(lh y) - 1, znth y ((lh y) - 1)⟫ y) (i + 1)) := by
    intros i h
    rw [add_minus] at hall
    have ha := hall i
    have hlt :i<n := by
     trans
     exact h
     refine pred_lt_self_of_pos ?_
     rw[h_2]
     simp
    apply ha at hlt
    rw [← hy',hy,← seqCons_znth, ← seqCons_znth] at hlt
    exact hlt
    exact hr
    rw[hlh2]
    exact lt_tsub_iff_right.mp h
    exact hr
    rw [hlh2]
    trans
    exact h
    refine pred_lt_self_of_pos ?_
    rw[h_2]
    simp
   have hor' : (y' = ∅ ∨ y' ≠ ∅ ∧ znth y' 0 = a) := by
    right
    constructor
    rw [h_2] at hlh2
    exact lh_succ_nempty hlh2 hr
    cases h
    expose_names
    rw[← hy', hy, ← seqCons_znth] at right
    exact right
    exact hr
    rw[hlh2, h_2]
    exact succ_gt_zero w
   have ind := rec_seq_uniq f hf a n y'
   have fin := ind (And.intro hr (And.intro hlh2 (And.intro hor' hall')))
   rw[← fin]
   have hall2 := hall ((lh y') -1)
   rw [add_minus, hlh2] at hall2
   have h : 0<n := by rw[h_2]; simp
   have nxt := hall2 (pred_lt_self_of_pos h)
   rw[minus_add] at nxt
   have h' :n = (lh y)-1 := by
    apply remove_trash 1
    rw[minus_add, hy', hlh]
    rw[hy', hlh]
    simp
   nth_rewrite 4 [h'] at nxt
   nth_rewrite 1 [← hy',hy, ← seqCons_znth,←hlh2 ] at nxt
   rw[nxt]
   rw[← hy']
   exact hy
   exact hr
   rw[hlh2]
   simp only [tsub_lt_self_iff, iff_le_one_eq_zero, and_true]
   exact h
   exact pos_iff_one_le.mp h
   exact hr

lemma compose_n_zero (f : V→ V)(hf : 𝚺-[n]-Function₁ f)(a : V) : compose_n f hf a 0 = a :=by
 rw[compose_n, zero_add]
 rw[rec_seq_one]
 refine Seq.znth_eq_of_mem ?_ ?_
 simp only [singleton_seq]
 simp

lemma compose_n_succ (f : V→ V)(hf : 𝚺-[k]-Function₁ f)(a n : V) : compose_n f hf a (n+1) = f (compose_n f hf a n) := by
 rw[compose_n, rec_seq_succ]
 have h := (rec_seq_prop f hf a (n+1)).right.left
 nth_rewrite 4 [← h]
 rw[seqCons_znth_last]
 rw[compose_n, h, add_minus]
 exact (rec_seq_prop f hf a (n+1)).left
 exact succ_ne_zero' n
