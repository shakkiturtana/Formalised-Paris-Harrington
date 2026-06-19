import Foundation.mycode.cardinality
namespace LO.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* Peano]
set_option linter.style.multiGoal false
lemma setminus_exists_unique' (n:V) : ∀ (A B : V), n = cardinality B → (∃! (C:V), (∀ c∈ C, c ∉ B ∧ c∈ A)∧ (∀ a∈ A, a∉ B → a∈ C)) := by
 induction n using (pi_succ_induction 3)
 · assumption
 · assumption
 · let φ : Semisentence ℒₒᵣ 1 := “n. ∀ A, ∀ B, !cardinalityDef n B → (∃! C, (∀ c∈'C, c∉B∧ c∈A) ∧ (∀ a∈' A, a∉B → a∈ C))”
   have hier : Hierarchy 𝚷 3 φ := by
    repeat apply Hierarchy.all_iff.mpr
    apply Hierarchy.imp_iff.mpr
    constructor
    · apply sigma_succ
      apply sigma_succ
      definability
    · simp only [Nat.reduceAdd, Semiformula.existsUnique, Fin.isValue, BinderNotation.finSuccItr,
      Nat.add_zero, Matrix.zero_cons_succ_eq_self, LogicalConnective.HomClass.map_and,
      Rew.subst_eq_id, ReflectiveRewriting.id_app]
      apply dummy_sigma_to_pi
      apply Hierarchy.sigma_iff.mpr
      simp only [Nat.reduceAdd, Fin.isValue, Hierarchy.and_iff, Hieralchy.ballIn, Hierarchy.neg_iff,
        Polarity.alt_sigma, Hierarchy.bit, and_self, Hierarchy.imp_iff, Polarity.alt_pi, true_and]
      apply dummy_pi_to_sigma
      apply sigma_to_pi
      simp
   let phi : 𝚷-[3].Semisentence 1 := .mkPi φ hier
   have hphi : phi = .mkPi φ hier := by rfl
   have ha : 𝚷-[3]-Predicate[V] fun n ↦ ∀ (A B : V), n = cardinality B → (∃! (C:V), (∀ c ∈ C, c ∉ B ∧ c ∈ A) ∧ (∀ a ∈ A, a ∉ B → a ∈ C)) via phi := .mk fun v ↦ by
    simp[hphi, φ]
   exact ha.to_definable
 · intros A B h
   apply card_zero_set_empty at h
   exists A
   rw[h]
   simp only [not_mem_empty, not_false_eq_true, true_and, imp_self, implies_true, forall_const,
     and_self, and_imp]
   intros y h1 h2
   apply mem_ext
   tauto
 · expose_names
   intros A B h
   have hc := removeBig_card B
   have := zero_or_succ B
   cases this
   · expose_names
     rw[h_2, ← emptyset_def, card_empty] at h
     apply succ_ne_zero' at h
     contradiction
   · expose_names; cases h_2; expose_names
     nth_rewrite 1 [h_2] at hc
     simp only [add_pos_iff, iff_le_one_eq_zero, or_true, forall_const] at hc
     rw[← hc] at h
     simp only [add_left_inj] at h
     have hrb := h_1 A (removeBig B) h
     cases hrb; expose_names
     exists bitRemove (‖B‖-1) w_1
     rw[removeBig] at h_3
     simp only [mem_bitRemove_iff, ne_eq, and_imp]
     constructor
     · constructor
       · intros c hnc hc
         have hind := h_3.left.left c hc
         simp at hind
         constructor
         · exact hind.left hnc
         · exact hind.right
       · intros c hnc hc
         have hind := h_3.left.right c hnc
         constructor
         · intro h
           have : ‖B‖ - 1 ∈ B := by
            refine length_pred_in B ?_
            simp[h_2]
           rw[h] at hc
           exact hc this
         · simp at hind
           tauto
     · intro y h h2
       have hnin : ‖B‖ - 1 ∉ y := by
        by_cases hin : ‖B‖ - 1 ∈ y
        · have := h (‖B‖ - 1) hin
          have t : ‖B‖ - 1 ∈ B := by
           refine length_pred_in B ?_
           rw[h_2]
           simp
          apply this.left at t
          contradiction
        · exact hin
       by_cases hin : ‖B‖ - 1 ∈ A
       have hind := h_3.right (insert (‖B‖ - 1) y)
       simp only [mem_bitInsert_iff, mem_bitRemove_iff, ne_eq, not_and, forall_eq_or_imp,
         not_true_eq_false, IsEmpty.forall_iff, true_and, and_imp] at hind
       have hind := hind hin
       have : (∀ a ∈ y, (¬a = ‖B‖ - 1 → a ∉ B) ∧ a ∈ A) := by
        intro c hc
        have := h c hc
        tauto
       have hind := hind this
       have : (∀ a ∈ A, (¬a = ‖B‖ - 1 → a ∉ B) → a = ‖B‖ - 1 ∨ a ∈ y) := by
        intro a ha h
        have := h2 a ha
        by_cases h3 : a = ‖B‖ - 1
        · left
          exact h3
        · have := this (h h3)
          right
          exact this
       have hind := hind this
       rw[← hind, remove_insert]
       exact hnin
       have hind := h_3.right y
       simp only [mem_bitRemove_iff, ne_eq, not_and, and_imp] at hind
       have : (∀ a ∈ y, (¬a = ‖B‖ - 1 → a ∉ B) ∧ a ∈ A) := by
        intro c hc
        have := h c hc
        tauto
       have hind := hind this
       have : (∀ a ∈ A, (¬a = ‖B‖ - 1 → a ∉ B) → a ∈ y) := by
        intro a ha h
        by_cases h3 : a = ‖B‖ - 1
        ·
          rw[h3] at ha
          contradiction
        · have := h2 a ha (h h3)
          exact this
       have hind := hind this
       rw[← hind]
       exact Eq.symm (nmem_remove (‖B‖ - 1) y hnin)

lemma setminus_exists (A B : V) : (∃ (C:V), (∀ c∈ C, c ∉ B ∧ c∈ A)∧ (∀ a∈ A, a∉ B → a∈ C)) := by
 have := setminus_exists_unique' (cardinality B) A B rfl
 cases this; expose_names
 simp at h
 exists w
 exact h.left

lemma setminus_exists_unique (A B : V) : (∃! (C:V), (∀ c∈ C, c ∉ B ∧ c∈ A)∧ (∀ a∈ A, a∉ B → a∈ C)) := by
 exact setminus_exists_unique' (cardinality B) A B rfl

noncomputable def setminus (A:V)(B:V) : V := Classical.choose! (setminus_exists_unique A B)

def _root_.LO.FirstOrder.Arithmetic.setminusDef : 𝚷-[0].Semisentence 3 := .mkPi
“C A B. (∀ c∈' C, c ∉ B ∧ c∈ A)∧ (∀ a∈' A, a∉ B → a∈ C)”

lemma setminus_prop (A B : V) : (∀ c∈ (setminus A B), c ∉ B ∧ c∈ A)∧ (∀ a∈ A, a∉ B → a∈ (setminus A B)) :=
 Classical.choose!_spec (setminus_exists_unique A B)

lemma setminus_sub (A B : V) : setminus A B ⊆ A := by
 simp only [Subset]
 intro i hi
 have := (setminus_prop A B).left i hi
 exact this.right

lemma setminus_nin (b A B : V) : b∈ B → b∉ setminus A B := by
 intro hb
 have := (setminus_prop A B).left b
 by_cases h : b ∈ setminus A B
 · have := this h
   tauto
 · exact h

lemma setminus_empty_iff (A B : V) : setminus A B = (∅:V) ↔ A ⊆ B := by
 have hsm := setminus_prop A B
 constructor
 · intro h
   simp only [Subset]
   intro i hi
   have := hsm.right i hi
   by_cases hin : i ∈ B
   · exact hin
   · have := this hin
     rw[h] at this
     have hc := not_mem_empty i
     contradiction
 · intro hsub
   apply mem_ext
   simp[Subset] at hsub
   simp only [not_mem_empty, iff_false]
   intro i
   by_cases hin : i ∈ setminus A B
   · have := hsm.left i hin
     tauto
   · exact hin


instance setminus_defined : 𝚷-[0]-Function₂[V] setminus via setminusDef := .mk fun v ↦ by simp [setminusDef, setminus]
set_option diagnostics true
lemma ex_uniq_set_min (A : V) : (∃! m≤ A, (m ∈ A ∧  ∀ a∈ A, m ≤ a) ∨ (A=∅ ∧ m =0)) := by
 induction A using insert_induction' 2
 · assumption
 · assumption
 · exact 𝚺
 · definability
 · exists 0
   simp[emptyset_def]
 · expose_names
   by_cases hem : s=∅
   · exists a
     rw[hem]
     simp only [insert_empty_eq, mem_singleton_iff, forall_eq, le_refl, and_self, true_or, and_true,
       and_imp]
     constructor
     · apply le_of_lt
       apply lt_of_mem
       simp only [mem_singleton_iff]
     · intro y hy h
       cases h
       · tauto
       · have : ({a}:V)≠ ∅ := by
          refine nonempty_iff.mpr ?_
          exists a; simp
         tauto
   ·
     cases h_1; expose_names
     by_cases wle : a ≤ w
     · exists a
       constructor
       · simp only [mem_bitInsert_iff, true_or, lt_of_mem, le_of_lt, forall_eq_or_imp, le_refl,
         true_and]
         left
         have := h_1.left.right
         simp[hem] at this
         intro x hx
         have := this.right x hx
         trans
         · exact wle
         · exact this
       ·
         simp only [mem_bitInsert_iff, forall_eq_or_imp, and_imp]
         intro y hy hle
         simp only [hem, false_and, or_false, and_imp] at h_1
         have : ∀ b ∈ s, a ≤ b := by
          intro b hb
          trans
          · exact wle
          · exact h_1.left.right.right b hb
         cases hle
         · have := this y

           expose_names
           cases h_2.left
           · assumption
           · apply eq_iff_ge_not_gt.mpr
             simp only [not_lt]
             tauto
         · have : insert a s ≠  ∅ := by
            refine nonempty_iff.mpr ?_
            exists a; simp
           tauto
     · exists w
       have wlt : w<a := by
        exact Std.not_le.mp wle
       have hle := h_1.left.left
       have := h_1.left.right
       cases this
       expose_names
       have hwin : w ∈ insert a s := by
        simp only [mem_bitInsert_iff]
        right
        exact h_2.left
       constructor
       · constructor
         · apply le_of_lt
           apply lt_of_mem
           exact hwin
         · constructor
           · simp only [hwin, mem_bitInsert_iff, forall_eq_or_imp, wlt, le_of_lt, true_and]
             exact h_2.right

       · intro y hy
         cases hy.right
         · expose_names
           rw[mem_bitInsert_iff] at h_3
           cases h_3.left
           · expose_names
             have := h_3.right w hwin
             rw[h_4] at this
             contradiction
           · expose_names
             have hind := h_1.right y
             have : y ≤ s := by
              apply le_of_lt
              apply lt_of_mem
              exact h_4

             simp at h_3
             simp only [this, h_4, true_and] at hind
             have := hind (Or.inl h_3.right.right)
             exact this
         · have : insert a s ≠ ∅ := by
            apply nonempty_iff.mpr
            exists a
            simp
           tauto
       · expose_names
         have := hem h_2.left
         contradiction

noncomputable def Smin (A:V):V := Classical.choose! (ex_uniq_set_min A)
def _root_.LO.FirstOrder.Arithmetic.SminDef : 𝚷-[0].Semisentence 2 := .mkPi
“m A. m≤ A ∧ ((m∈ A∧ ∀ a∈' A, m ≤ a) ∨ (A=0 ∧ m=0))”

instance Smin_defined : 𝚷-[0]-Function₁[V] Smin via SminDef := .mk fun v ↦ by simp [SminDef, Smin, emptyset_def]

lemma Smin_prop (A:V): Smin A ≤ A ∧  ((Smin A ∈ A ∧  ∀ a∈ A, Smin A ≤ a) ∨ (A=∅ ∧ Smin A =0)) :=
 Classical.choose!_spec (ex_uniq_set_min A)

lemma Smin_smallest (A:V): ∀ a∈ A, Smin A ≤ a := by
 intro a ha
 have := (Smin_prop A).right
 cases this
 · expose_names
   exact h.right a ha
 · expose_names
   rw[h.left] at ha
   have := not_mem_empty a
   contradiction
