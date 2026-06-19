import Foundation.mycode.partition
import Foundation.mycode.mk_subset
namespace LO.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* Peano]

set_option linter.style.multiGoal false
def ramsey (n a k r : V) : Prop := (∀ F,∀ A, (n ≤ cardinality A ∧ nt_partition F A k r) → ∃ H, H ⊆ A ∧ cardinality H ≥ a ∧ homogenous H F k)

def ramDef : Semisentence ℒₒᵣ 4 :=
 “n a k r. (∀ F, ∀ A, ( (∃ n'<⁺A,!cardinalityDef n' A ∧ n ≤ n' ∧ !(nt_partitionDef.val) F A k r) →
  (∃ H <⁺ A, !bitSubsetDef H A ∧ ∃ c <⁺ H, !cardinalityDef c H ∧ a≤ c ∧ !(homogenousDef.val) H F k)))”

lemma ram_hierarchy : Hierarchy 𝚷 3 ramDef := by
 rw[ramDef]
 simp only [Fin.isValue, Nat.reduceAdd, Nat.succ_eq_add_one, Hierarchy.and_iff, Hierarchy.le,
   Hierarchy.all_iff, Hierarchy.imp_iff, Polarity.alt_pi, Hierarchy.bexLTSucc_iff,
   Hierarchy.rew_iff, true_and, HierarchySymbol.Semiformula.hierarchy_zero]
 constructor
 · constructor
   · apply sigma_succ
     apply sigma_succ
     definability
   · apply dummy_pi_to_sigma
     definability
 · constructor
   · apply dummy_sigma_to_pi
     apply sigma_succ
     definability
   · apply pi_succ
     definability


def _root_.LO.FirstOrder.Arithmetic.ramseyDef : 𝚷-[3].Semisentence 4 := .mkPi
ramDef ram_hierarchy

lemma ramsey_iff (n a k r : V) : ramsey n a k r ↔ (∀ F, ∀ A,((∃ n'≤ A, n'= cardinality A ∧ n ≤ n'∧ nt_partition F A k r) →
  (∃ H ≤ A, H ⊆ A ∧ ∃ c ≤ H, c = cardinality H ∧ a≤c ∧ homogenous H F k))) := by
  simp only [ramsey, ge_iff_le, and_imp, ↓existsAndEq, true_and]
  constructor
  · intros h F A h2 hcard hpart
    have := h F A hcard hpart
    cases this; expose_names
    exists w
    constructor
    · apply le_of_subset
      exact h_1.left
    · constructor
      · exact h_1.left
      · constructor
        · exact cardinality_bounded' w
        · exact h_1.right
  · intros h F A hcard hpart
    have := h F A (cardinality_bounded' A) hcard hpart
    cases this; expose_names

    exists w
    constructor
    · exact h_1.right.left
    · exact h_1.right.right.right


instance ramsey_defined : 𝚷-[3]-Relation₄[V] ramsey via ramseyDef := .mk fun v ↦ by
 simp[ramseyDef, ramDef, ramsey_iff]

lemma part_for_subsetn_ex {F A k r : V}(hF : partition F A k r) : ∀ a, subsetN k a A → ∃ x<r, pair a x ∈ F := by
 intro a hsub
 have hdom := partition_domain_iff hF a
 rw[← hdom, mem_domain_iff] at hsub
 cases hsub; expose_names
 have hran := partition_range hF
 exists w
 have hr : w ∈ range F := by
  refine mem_range_iff.mpr ?_
  exists a
 have := hran hr
 constructor
 · exact mem_under_iff.mp (hran hr)
 · exact h

lemma partition_range_singleton_hom {F A k r i : V}(hF : nt_partition F A k r)(hran : range F = {i}):
 homogenous A F k := by
 rw[homogenous]
 constructor
 · exact hF.left
 simp only [and_imp]
 intros a b ha hb
 exists i
 have := part_for_subsetn_ex hF.right a ha
 cases this; expose_names
 have := h.left
 have hwi : w∈ range F := by
  refine mem_range_iff.mpr ?_
  exists a
  exact h.right
 rw[hran] at hwi
 simp only [mem_singleton_iff] at hwi
 have hb2:= part_for_subsetn_ex hF.right b hb
 cases hb2; expose_names
 have := h_1.left
 have hwi2 : w_1∈ range F := by
  refine mem_range_iff.mpr ?_
  exists b
  exact h_1.right
 rw[hran] at hwi2
 simp only [mem_singleton_iff] at hwi2
 constructor
 · rw[← hwi]; exact h.right
 · rw[← hwi2]; exact h_1.right



lemma partition_one_hom {F A k : V}(hF : nt_partition F A k 1): homogenous A F k := by
 have hf2 := hF
 have hF := partition_range hF.right
 rw[homogenous]
 constructor
 · exact hf2.left
 simp only [and_imp]
 intros a b ha hb
 exists 0
 have := part_for_subsetn_ex hf2.right a ha
 cases this; expose_names
 have := h.left
 have hw0 : w=0 := by exact iff_le_one_eq_zero.mp this
 rw[hw0] at h
 have := part_for_subsetn_ex hf2.right b hb
 cases this; expose_names
 have := h_1.left
 have hw0 : w_1=0 := by exact iff_le_one_eq_zero.mp this
 rw[hw0] at h_1
 constructor
 · exact h.right
 · exact h_1.right

lemma partition_ran_pred {F A k r : V}(hF : partition F A k (r+1)) (hnin : r ∉ range F) : partition F A k r := by
 rw[partition]
 rw[partition] at hF
 simp only [hF, implies_true, true_and]
 have hran := hF.right.right
 simp only [Subset, mem_under_iff]
 simp only [Subset, under_succ, mem_bitInsert_iff, mem_under_iff] at hran
 intro i hi
 have hor := hran hi
 cases hor
 · expose_names
   rw[h] at hi
   contradiction
 · assumption

lemma nt_partition_ran_pred {F A k r : V}(hF : nt_partition F A k (r+1)) (hnin : r ∉ range F) : nt_partition F A k r := by
 constructor
 · exact hF.left
 · exact partition_ran_pred hF.right hnin

lemma card_ne_zero_set_nempty (A:V)  : cardinality A ≠ 0 →  A ≠ ∅ := by
 contrapose
 intro h
 rw[h, card_empty]

lemma card_one_singleton (A : V) : 1 = cardinality A → A={‖A‖ - 1} := by
 intro h
 have : A = insert (‖A‖-1) (removeBig A) := by
  rw[removeBig]
  symm
  apply insert_remove
  refine length_pred_in A ?_
  have : cardinality A ≠ 0 := by exact ne_zero_of_eq_one (id (Eq.symm h))
  apply card_ne_zero_set_nempty at this
  rw[emptyset_def] at this
  exact pos_of_ne_zero this
 rw[← zero_add 1, this, insert_card] at h
 · simp only [zero_add, right_eq_add] at h
   symm at h
   apply card_zero_set_empty at h
   rw[h, insert_empty_eq] at this
   exact this
 · rw[removeBig]
   simp


lemma subset_one_singleton {A B : V} : subsetN 1 A B → ∃ b∈ B, A={b} := by
 intro h
 rw[subsetN] at h
 have hsub := h.left
 have hcar := h.right
 apply card_one_singleton at hcar
 exists ‖A‖ - 1
 have : ‖A‖ - 1 ∈ A := by
  nth_rewrite 1 [hcar]
  simp
 constructor
 · exact hsub this
 · exact hcar

lemma partition_A {F A k r : V}(hF : nt_partition F A (k+1) r) : A = sUnion (domain F) := by
 apply mem_ext
 have hlt := hF.left
 have hF := hF.right
 intro i
 have hdom := partition_domain_iff hF
 constructor
 · intro hi
   rw[mem_sUnion_iff]
   have := exists_subsetN_containing i k A hi hlt
   cases this; expose_names
   exists w
   have hdom := hdom w
   constructor
   · rw[hdom]
     exact h.left
   · exact h.right
 · intro h
   rw[mem_sUnion_iff] at h
   cases h; expose_names
   have hdom := hdom w
   rw[hdom, subsetN] at h
   have := h.left.left h.right
   exact this

lemma range_subset {A B : V}(hsub : A ⊆ B) : range A ⊆ range B := by
 simp only [Subset]
 intro i hi
 apply mem_range_iff.mpr
 apply mem_range_iff.mp at hi
 cases hi; expose_names
 exists w
 exact hsub h

lemma partition_one_sub {G F A r : V}(hF : partition F A 1 r)(hsub : G ⊆ F) : partition G (sUnion (domain G)) 1 r := by
 have hf2 := hF
 rw[partition]
 rw[partition] at hF
 constructor
 · apply IsMapping.of_subset at hsub
   · exact hsub
   · exact hF.left
 · constructor
   · intro a
     have hdom := hF.right.left
     have hdsub : domain G ⊆ domain F := by exact domain_subset_domain_of_subset hsub
     constructor
     · intro h
       rw[subsetN]
       constructor
       · simp only [Subset, mem_sUnion_iff]
         intro i hi
         exists a
       · apply hdsub at h
         rw[hdom, subsetN] at h
         exact h.right
     · intro h
       have hsing := subset_one_singleton h
       cases hsing; expose_names
       rw[h_1.right] at h
       simp[subsetN, Subset] at h
       have hs : ∀ d∈ domain G, ∃ c, d = {c} := by
        intro d hd
        apply hdsub at hd
        rw[hdom d] at hd
        apply subset_one_singleton at hd
        cases hd; expose_names
        exists w_1
        exact h_2.right
       cases h.left; expose_names
       have := hs w_1 h_2.left
       cases this; expose_names
       rw[h_3, mem_singleton_iff] at h_2
       have h1 := h_2.left
       rw[← h_2.right, ← h_1.right] at h1
       exact h1
   · have : range G ⊆ range F := by exact range_subset hsub
     trans range F
     · exact this
     · exact hF.right.right



lemma under_pred_sub_if_nin {A n : V}(hsub : A ⊆ under (n+1))(hnin : n ∉ A) : A ⊆ under n := by
 simp only [Subset, mem_under_iff]
 intro i hi
 have := hsub hi
 simp only [under_succ, mem_bitInsert_iff, mem_under_iff] at this
 cases this
 · expose_names
   rw[h] at hi
   contradiction
 · assumption

lemma union_sunion (A B : V) : ⋃ʰᶠ A ∪ ⋃ʰᶠ B = ⋃ʰᶠ(A ∪ B) := by
 apply mem_ext
 intro i
 simp only [mem_cup_iff, mem_sUnion_iff]
 constructor
 · intro h
   cases h
   · tauto
   · expose_names
     cases h; expose_names
     exists w
     tauto
 · intro h
   cases h; expose_names
   cases h.left
   · left; tauto
   · right; tauto

lemma sunion_eq_if_eq (A B : V) : A=B → ⋃ʰᶠ A = ⋃ʰᶠ B := by
 intro h
 apply mem_ext
 intro i
 simp only [mem_sUnion_iff]
 rw[h]

lemma mk_sub_nempty_iff_in_range (F r : V) : mk_subset_range F r ≠ (∅:V) ↔ r ∈ range F := by
 constructor
 · intro hsub
   apply mksub_range at hsub
   have := mksub_sub F r
   have : range (mk_subset_range F r) ⊆ range F := by
    exact range_subset this
   rw[hsub] at this
   have hr : r ∈ ({r}:V) := by simp
   apply this at hr
   exact hr
 · intros h hc
   have := mksub_mem_iff F r
   rw[hc] at this
   simp only [not_mem_empty, iff_false, not_and] at this
   apply mem_range_iff.mp at h
   cases h; expose_names
   have con := this ⟪w, r⟫ h
   simp at con

lemma remove_empty_iff_singleton_or_empty (A a : V) : bitRemove a A = ∅ ↔ A = ∅ ∨ A = {a} := by
 constructor
 · intro h
   by_cases h2 : a ∈ A
   · rw[bitRemove, if_pos] at h
     · right
       rw[emptyset_def] at h
       have : A ≤ Exp.exp a := by exact tsub_eq_zero_iff_le.mp h
       have : A < Exp.exp a ∨ A = Exp.exp a := by exact Decidable.lt_or_eq_of_le this
       cases this
       · expose_names
         have : a ∉ A := by exact not_mem_of_lt_exp h_1
         contradiction
       · expose_names
         rw[h_1]
         exact Eq.symm (singleton_def a)
     · exact h2
   ·rw[bitRemove, if_neg] at h
    · left
      exact h
    · exact h2
 · intro h
   cases h
   · expose_names
     rw[h]
     exact nmem_remove a ∅ (not_mem_empty a)
   · expose_names
     rw[h]
     exact singleton_remove_empty a

lemma range_not_empty_self_nempty (F : V) : range F ≠ ∅ → F ≠ ∅ := by
 intro h hc
 rw[hc] at h
 have := h range_empty
 contradiction

lemma domain_of_nempty (F : V) : F ≠ ∅ → domain F ≠ ∅  := by
 intro h
 simp[h]

lemma set_nempty_card_not_zero (A : V) : A ≠ ∅ → cardinality A ≠ 0 := by
 contrapose
 exact fun a ↦ card_zero_set_empty A (id (Eq.symm a))

lemma nt_partition_one_sub {G F A r : V}(hF : partition F A 1 r)(hsub : G ⊆ F)(hran : range G ≠ ∅ ) : nt_partition G (sUnion (domain G)) 1 r := by
  have hpart := partition_one_sub hF hsub
  have hpos : 1 ≤ cardinality (⋃ʰᶠ domain G) := by
    have wpos : G ≠ ∅ := by
     exact range_not_empty_self_nempty G hran
    have := domain_of_nempty G wpos
    have hs : ⋃ʰᶠ domain G ≠ ∅ := by
     apply nonempty_iff.mpr
     simp only [mem_sUnion_iff]
     apply nonempty_iff.mp at this
     cases this; expose_names
     have := hpart.right.left w
     rw[this] at h
     rw[subsetN] at h
     have hw := card_one_singleton w h.right
     exists ‖w‖ - 1
     exists w
     rw[← subsetN,← this] at h
     constructor
     · exact h
     · nth_rewrite 1 [hw]
       simp
    apply set_nempty_card_not_zero at hs
    exact ne_zero_iff_one_le.mp hs
  simp[nt_partition, hpos, hpart]

lemma card_singleton (a :V): cardinality ({a}:V) = 1 := by
 have : ({a}:V) = insert a ∅ := by
  simp
 rw[this, insert_card]
 · rw[card_empty, zero_add]
 · simp

lemma nt_partition_split {F A r:V}(hF : nt_partition F A 1 (r+1))(hnem : r ∈ range F)(hrne : range F ≠ {r}) :
  ∃ G, ∃ H, G ∪ H = F ∧ ∃ B, nt_partition G B 1 r ∧ ∃ C, nt_partition H C 1 (r+1) ∧ range H = {r} ∧ A = B ∪ C := by
 have hlt := hF.left
 have hf2 := hF
 have hF := hF.right
 have hmap := partition_mapping hF
 rw[← mk_sub_nempty_iff_in_range] at hnem
 have hsplit := mapping_split hmap hnem
 cases hsplit; expose_names; cases h; expose_names
 have hunion := h.right.right.left
 have wran := h.right.right.right.left
 have w_1ran := h.right.right.right.right
 have wsub : w ⊆ F := by
  rw[← hunion]
  simp
 have w1sub : w_1 ⊆ F := by
  rw[← hunion]
  simp
 exists w
 exists w_1
 constructor
 · exact hunion
 ·
   have : range w ≠ ∅ := by
     rw[ mk_sub_nempty_iff_in_range] at hnem
     intro hc
     symm at wran
     rw[hc, remove_empty_iff_singleton_or_empty] at wran
     cases wran
     · expose_names
       rw[h_1] at hnem
       apply not_mem_empty at hnem
       contradiction
     · contradiction
   have hpart := nt_partition_one_sub hF wsub this
   exists (⋃ʰᶠ domain w)
   rw [nt_partition]
   rw[nt_partition] at hpart
   simp only [hpart, true_and]
   rw[partition]
   rw[wran]
   have h := hpart.right.right
   rw[wran] at h
   rw[partition] at hpart
   constructor
   ·simp only [hpart, implies_true, true_and]
    apply under_pred_sub_if_nin
    · exact h.right
    · simp
   · exists (⋃ʰᶠ domain w_1)
     have : range w_1 ≠ ∅ := by
      intro hc
      rw[hc] at w_1ran
      have : (∅:V) ≠ {r} := by
       refine Ne.symm (card_ne_zero_set_nempty {r} ?_)
       rw[card_singleton]
       simp
      contradiction
     have := nt_partition_one_sub hF w1sub this
     constructor
     · exact this
     · constructor
       · exact w_1ran
       · rw[← zero_add 1] at hf2
         have := partition_A hf2
         rw[this, union_sunion]
         apply sunion_eq_if_eq
         symm
         rw[← hunion]
         exact Eq.symm (domain_union w w_1)


lemma partition_domain_A_if (i:V) {F A k r : V} (hp1 : partition F A (k+1) r): (∃ b∈ domain F, i ∈ b) → i ∈ A := by
   intro h
   cases h; expose_names
   have hiff := partition_domain_iff hp1 w
   rw[hiff, subsetN] at h
   exact h.left.left h.right

lemma partition_domain_A_iff (i:V) {F A k r : V} (hp1 : nt_partition F A (k+1) r): i∈A ↔ ∃ b∈ domain F, i∈ b := by
 have hle := hp1.left
 have hp1 := hp1.right
 constructor
 · intro hi
   have := exists_subsetN_containing i k A hi hle
   cases this; expose_names
   exists w
   have hiff := partition_domain_iff hp1 w
   rw[hiff]
   exact h
 · intro h
   cases h; expose_names
   have hiff := partition_domain_iff hp1 w
   rw[hiff, subsetN] at h
   exact h.left.left h.right

lemma not_le_partition_empty {F A k r : V} (hpart :partition F A k r)(nhle : cardinality A < k): F =(∅:V) := by
 have := not_ex_subsetN k A
 simp only [nhle, not_exists, forall_const] at this
 have hdom : domain F = ∅ := by
  apply mem_ext
  intro i
  have hiff := partition_domain_iff hpart i
  rw[hiff]
  simp only [not_mem_empty, iff_false]
  exact this i
 exact domain_eq_empty_iff_eq_empty.mp hdom

lemma part_nempty_le {F A k r : V}(hpart : partition F A k r):  F ≠ ∅ →  k ≤ cardinality A := by
 contrapose
 intro h
 simp only [not_le] at h
 exact not_le_partition_empty hpart h

lemma hom_imp_sub {H F A k r : V}(hpart : partition F A (k+1) r)(hom : homogenous H F (k+1)): H⊆A := by
 rw[homogenous] at hom
 have hle := hom.left
 have hom := hom.right
 apply partition_domain_iff at hpart
 simp only [Subset]
 intro i hi
 have := exists_subsetN_containing i k H hi hle
 cases this; expose_names
 have hom2 := hom w w (And.intro h.left h.left)
 cases hom2; expose_names
 have : w ∈ domain F := by
  refine mem_domain_iff.mpr ?_
  exists w_1
  exact h_1.left
 have hsub := (hpart w).mp this
 rw[subsetN] at hsub
 exact hsub.left h.right

lemma part_hom_if_sub_hom {H F G k: V}
 (hsub : G⊆ F)(hom : homogenous H G (k+1)) : homogenous H F (k+1) := by
  rw[homogenous]
  constructor
  · exact hom.left
  intro a b ha
  rw[homogenous] at hom
  have := hom.right a b ha
  cases this; expose_names
  exists w
  simp[Subset] at hsub
  tauto

lemma insert_union (A B a : V) : A ∪ (insert a B) = insert a (A ∪ B) := by
 apply mem_ext
 simp only [mem_cup_iff, mem_bitInsert_iff]
 intro i
 tauto

lemma insert_card_in (A a : V)(hin : a∈A) : cardinality (insert a A) = cardinality A := by
 have : insert a A = A := by exact insert_eq_self_of_mem hin
 rw[this]

lemma union_cardinality_le' (n : V) : ∀ (A B :V), n = cardinality B → cardinality (A ∪ B) ≤ cardinality A + cardinality B := by
 induction n using (pi_succ_induction 2)
 · assumption
 · assumption
 · let φ : Semisentence ℒₒᵣ 1 := “n. ∀ A, ∀ B, !cardinalityDef n B → (∃ a, ∃ b, ∃ ab, ∃ AB, !unionDef AB A B ∧ !cardinalityDef a A ∧ !cardinalityDef b B ∧ !cardinalityDef ab AB ∧ ab ≤ a+b) ”
   have hier : Hierarchy 𝚷 2 φ  := by
    repeat apply Hierarchy.all_iff.mpr
    apply Hierarchy.imp_iff.mpr
    constructor
    · apply sigma_succ
      definability
    · apply dummy_sigma_to_pi
      definability
   let phi : 𝚷-[2].Semisentence 1 := .mkPi φ hier
   have hphi : phi = .mkPi φ hier := by rfl
   have ha : 𝚷-[2]-Predicate[V] fun n ↦ ∀ (A B : V), n = cardinality B → cardinality (A ∪ B) ≤ cardinality A + cardinality B
 via phi:= .mk fun v ↦ by
    simp only [hphi, HierarchySymbol.Semiformula.val_mkPi, Fin.Fin1.eq_one, Fin.isValue]
    definability
   exact ha.to_definable
 · intro A B h
   apply card_zero_set_empty at h
   rw[h, union_empty_eq_right, card_empty, add_zero]
 · expose_names
   intro A B h2
   have : ‖B‖-1 ∈ B := by
    refine length_pred_in B ?_
    have : B ≠ 0 := by intro hc; rw[hc, ← emptyset_def, card_empty] at h2; exact succ_ne_zero' x h2
    exact pos_of_ne_zero this
   have := insert_remove this
   rw[← this, insert_card] at h2
   · simp only [add_left_inj] at h2
     have hind := h A (bitRemove (‖B‖ - 1) B) h2
     rw[← this, insert_card]
     · rw[insert_union, ← add_assoc]
       by_cases h : ‖B‖ - 1 ∈ A ∪ bitRemove (‖B‖ - 1) B
       · rw[insert_card_in]
         · trans
           · exact hind
           · simp
         · exact h
       · rw[insert_card]
         · simp only [add_le_add_iff_right, ge_iff_le]
           exact hind
         · exact h
     · simp
   · simp

lemma union_cardinality_le (A B : V) : cardinality (A ∪ B) ≤ cardinality A + cardinality B := by
 have := union_cardinality_le' (cardinality B) A B
 apply this
 rfl

private lemma help (a b c d: V) (hlt : c<d) (hle : a+d ≤ b+c): a≤ b := by
 have : a+d ≤ b+d := by
  trans b+c
  · exact hle
  · refine (add_le_add_iff_left b).mpr ?_
    exact Std.le_of_lt hlt
 exact (add_le_add_iff_right d).mp this

lemma finite_ramsey_zero (r:V) : ∀ (m:V), (ramsey (m*(r+1)) m 1 (r+1)) := by
 induction r using (pi_succ_induction 3)
 · assumption
 · assumption
 · let φ : Semisentence ℒₒᵣ 1 := “r. ∀ m, !(ramseyDef.val) (m*(r+1)) m 1 (r+1) ”
   have hier : Hierarchy 𝚷 3 φ := by
    apply Hierarchy.all_iff.mpr
    definability
   let phi : 𝚷-[3].Semisentence 1 := .mkPi φ hier
   have hphi : phi = .mkPi φ hier := by rfl
   have ha : 𝚷-[3]-Predicate[V] fun r ↦ ∀ (m : V), ramsey (m * (r+1)) m 1 (r + 1) via phi:= .mk fun v ↦ by
    simp only [hphi, HierarchySymbol.Semiformula.val_mkPi, Fin.Fin1.eq_one, Fin.isValue]
    definability
   exact ha.to_definable
 · intro m
   rw[zero_add, mul_one, ramsey]
   intros F A h
   exists A
   simp only [_root_.subset_refl, ge_iff_le, h, true_and]
   apply partition_one_hom
   exact h.right
 · expose_names
   intro m
   have hind := h m
   rw[ramsey]
   rw[ramsey] at hind
   intros F A h2
   by_cases hem : x+1 ∉ range F
   ·
     have := nt_partition_ran_pred h2.right hem
     have hind := hind F A
     have hle : m * (x + 1) ≤ cardinality A := by
      trans m * (x + 1 + 1)
      · refine mul_le_mul' ?_ ?_
        · simp
        · simp
      · exact h2.left
     have hind := hind (And.intro hle this)
     exact hind
   · by_cases hr : range F = {x+1}
     · exists A
       simp only [_root_.subset_refl, ge_iff_le, true_and]
       constructor
       · trans m*(x+1+1)
         · refine le_mul_of_le_of_one_le ?_ ?_
           · simp
           · simp
         · exact h2.left
       · apply partition_range_singleton_hom
         · exact h2.right
         · exact hr
     · simp only [Decidable.not_not] at hem
       have hsplit := nt_partition_split h2.right hem hr
       cases hsplit; expose_names; cases h_1; expose_names
       have hunion := h_1.left
       cases h_1.right; expose_names; cases h_2.right; expose_names
       by_cases hle : m ≤ cardinality w_3
       · exists w_3
         rw[h_3.right.right]
         simp only [union_succ_union_right, ge_iff_le, hle, true_and]
         have hsub : w_1 ⊆ F := by
           rw[← hunion]
           simp
         have hom : homogenous w_3 w_1 1 := by
           apply partition_range_singleton_hom
           · exact h_3.left
           · exact h_3.right.left
         rw[← zero_add 1] at h_3
         nth_rewrite 3 [← zero_add 1] at h2
         rw[← zero_add 1] at hom
         have := part_hom_if_sub_hom hsub hom
         rw[zero_add] at this
         exact this
       · have hcard := union_cardinality_le w_2 w_3
         rw[← h_3.right.right] at hcard
         have hcw3 : m*(x+1) ≤ cardinality w_2 := by
          have hlt : cardinality w_3 < m := by exact Std.not_le.mp hle
          have hle : m*(x+1)+m ≤ cardinality w_2 + cardinality w_3 := by
           trans cardinality A
           · have := h2.left
             rw[mul_add_one] at this
             exact this
           · exact hcard
          apply help
          · exact hlt
          · exact hle
         have hind := hind w w_2 (And.intro hcw3 h_2.left)
         cases hind; expose_names
         exists w_4
         constructor
         · trans w_2
           · exact h_4.left
           · rw[h_3.right.right]
             simp
         · constructor
           · exact h_4.right.left
           · have hsub : w ⊆ F := by
              rw[← hunion]
              simp
             rw[← zero_add 1] at h_4
             have := part_hom_if_sub_hom  hsub h_4.right.right
             rw[zero_add] at this
             exact this
private lemma help2 (F:V) : (∀ (a:V), ∃! (G:V), ∀ (x y :V), a∉ x →  (pair x y ∈ G ↔ pair (insert a x) y ∈ F ))
 ↔ (∀ a, ∃! (G:V),  ∀ x, ∀ y, a∉ x →  ((∃ (p:V), p = pair x y ∧  p ∈ G) ↔ (∃ x', x' = insert a x ∧ ∃ p', p' = pair x' y ∧ p'∈ F))) := by
 simp

lemma remove_eq_iff (a A B : V) : bitRemove a A = bitRemove a B ↔ (A=B ∨ A = insert a B ∨ B = insert a A) := by
 constructor
 · intro h1
   by_cases hA: a ∈ A
   · by_cases hB : a∈ B
     · left
       rw[← insert_remove hA, h1, insert_remove hB]
     · right
       left
       rw[← insert_remove hA, h1, bitRemove, if_neg hB]
   · by_cases hB : a∈ B
     · right
       right
       rw[← insert_remove hB, ← h1, bitRemove, if_neg hA]
     · left
       rw[bitRemove, if_neg hA, bitRemove, if_neg hB] at h1
       exact h1
 · intro hor
   cases hor
   · expose_names
     rw[h]
   · expose_names
     cases h
     · expose_names
       by_cases hin : a ∈ B
       · simp only [h, insert, bitInsert]
         rw[if_pos hin]
       · rw[h, remove_insert a B hin, bitRemove, if_neg hin]
     · expose_names
       by_cases hin : a ∈ A
       · simp only [h, insert, bitInsert]
         rw[if_pos hin]
       · rw[h, remove_insert a A hin, bitRemove, if_neg hin]

lemma insert_if_mem {a A : V} (hin :a∈ A) : insert a A = A := by
 simp only [insert]
 rw[bitInsert, if_pos hin]

lemma ex_unique_subs (F: V) : ∀ a, ∃! (G:V), (∀  g∈ domain G, a∉ g)∧ ∀ x, ∀ y, (pair (bitRemove a x) y ∈ G ↔ pair (insert a x) y ∈ F ):= by
 induction F using insert_induction' 5
 · assumption
 · assumption
 · exact 𝚷
 · let φ : Semisentence ℒₒᵣ 1 := “F. ∀ a, ∃! G,  ∀ x, ∀ y, a∉ x →  ((∃ p, !pairDef p x y ∧  p∈ G) ↔ (∃ x', !insertDef x' a x ∧ ∃ p', !pairDef p' x' y ∧ p'∈ F))”
   have hier : Hierarchy 𝚷 5 φ := by
    apply sigma_to_pi
    simp only [Nat.reduceAdd, Semiformula.existsUnique, Fin.isValue, Nat.succ_eq_add_one,
      BinderNotation.finSuccItr, Nat.add_zero, Matrix.zero_cons_succ_eq_self, Rewriting.app_all,
      Rew.subst_eq_id, Rew.q_id, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_neg, ReflectiveRewriting.id_app,
      LogicalConnective.HomClass.map_iff, Rewriting.app_ex, LogicalConnective.HomClass.map_and,
      Rew.hom_finitary2, Rew.q_bvar_zero, Hierarchy.sigma_iff, Hierarchy.and_iff]
    constructor
    · apply dummy_pi_to_sigma
      repeat apply Hierarchy.all_iff.mpr
      simp only [Nat.reduceAdd, Fin.isValue, Hierarchy.imp_iff, Polarity.alt_pi, Hierarchy.neg_iff,
        Polarity.alt_sigma, Hierarchy.bit, true_and]
      apply Hierarchy.iff_iff.mpr
      constructor
      · apply dummy_sigma_to_pi
        apply Hierarchy.sigma_iff.mpr
        apply sigma_succ
        definability
      · constructor
        · apply Hierarchy.sigma_iff.mpr
          definability
        · constructor
          · apply dummy_sigma_to_pi
            definability
          · definability
    · apply dummy_pi_to_sigma
      simp only [Fin.isValue, Hierarchy.all_iff, Nat.reduceAdd, Hierarchy.imp_iff, Polarity.alt_pi,
        Hierarchy.equal, and_true]
      apply dummy_pi_to_sigma
      repeat apply Hierarchy.all_iff.mpr
      simp only [Nat.reduceAdd, Fin.isValue, Hierarchy.imp_iff, Polarity.alt_pi, Hierarchy.neg_iff,
        Polarity.alt_sigma, Hierarchy.bit, true_and]
      apply Hierarchy.iff_iff.mpr
      constructor
      · apply dummy_sigma_to_pi
        definability
      · constructor
        · definability
        · constructor
          · apply dummy_sigma_to_pi
            definability
          · definability



   let phi : 𝚷-[5].Semisentence 1 := .mkPi φ hier
   have hphi : phi = .mkPi φ hier := by rfl
   have ha : 𝚷-[5]-Predicate fun F ↦ ∀ (a : V), ∃! (G:V), ∀ (x y : V), a ∉ x → (⟪x, y⟫ ∈ G ↔ ⟪insert a x, y⟫ ∈ F) via phi := .mk fun v ↦ by
    simp only [hphi, Nat.reduceAdd, Fin.isValue, Nat.succ_eq_add_one,
      HierarchySymbol.Semiformula.val_mkPi, Semiformula.eval_all, Semiformula.eval_existsUnique,
      LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_neg,
      Semiformula.eval_operator_two, Semiterm.val_bvar, Matrix.cons_app_three, Matrix.cons_app_two,
      Matrix.cons_val_one, Matrix.cons_val_zero, LogicalConnective.Prop.neg_eq,
      LogicalConnective.HomClass.map_iff, Semiformula.eval_ex, LogicalConnective.HomClass.map_and,
      Semiformula.eval_substs, LogicalConnective.Prop.and_eq, Matrix.cons_app_six,
      Matrix.cons_app_five, Matrix.cons_app_four, Fin.Fin1.eq_one, LogicalConnective.Prop.iff_eq,
      LogicalConnective.Prop.arrow_eq, φ]
    rw[help2]
    simp
   sorry
 · intro a
   exists ∅
   constructor
   · simp
   · simp only [not_mem_empty, iff_false, and_imp]
     intro y h h2
     have : ∀ b, b ∉ y := by
      intro b
      have : b = pair (π₁ b) (π₂ b) := by simp
      have h3 := h2 (insert a (π₁ b)) (π₂ b)
      by_cases hin : b∈y
      rw[remove_insert] at h3
      · rw[this]
        exact h3
      · rw[this] at hin
        have : π₁ b ∈ domain y := by exact mem_domain_of_pair_mem hin
        exact h (π₁ b) this
      exact hin
     exact isempty_iff.mpr this
 · intro a
   expose_names
   cases (h_1 a)
   expose_names
   simp only [and_imp] at h_2
   have hiff := h_2.left.right
   by_cases ha : a ∈ π₁ a_1
   · exists insert (pair (bitRemove a (π₁ a_1)) (π₂ a_1)) w
     constructor
     · simp only [domain_insert, mem_bitInsert_iff, forall_eq_or_imp, mem_bitRemove_iff, ne_eq,
       not_true_eq_false, false_and, not_false_eq_true, true_and, pair_ext_iff]
       constructor
       · exact h_2.left.left
       · intro x y
         constructor
         · intro h1
           cases h1
           · expose_names
             left
             rw[remove_eq_iff] at h_3
             cases h_3.left
             · expose_names
               rw[h_4]
               simp only [insert, bitInsert]
               rw[if_pos ha, h_3.right]
               simp
             · expose_names
               cases h_4
               · expose_names
                 rw[h_4]
                 simp only [insert, bitInsert]
                 rw[if_pos ha, if_pos ha, h_3.right]
                 simp
               · expose_names
                 rw[← h_4, h_3.right]
                 simp
           · expose_names
             right
             rw[hiff x y] at h_3
             exact h_3
         · intro h1
           cases h1
           · expose_names
             left
             rw[← h_3]
             simp only [pi₁_pair, pi₂_pair, and_true]
             rw[remove_eq_iff]
             right
             right
             rfl
           · expose_names
             right
             rw[hiff x y]
             exact h_3
     · intro y hy
       have hsub : bitRemove ⟪bitRemove a (π₁ a_1), π₂ a_1⟫ y ⊆ y := by
         exact bitRemove_susbset ⟪bitRemove a (π₁ a_1), π₂ a_1⟫ y
       have hsub2 : domain (bitRemove ⟪bitRemove a (π₁ a_1), π₂ a_1⟫ y) ⊆ domain y := by
         exact domain_subset_domain_of_subset hsub
       have hind := h_2.right (bitRemove ⟪bitRemove a (π₁ a_1), π₂ a_1⟫ y)
       have : (∀ g ∈ domain (bitRemove ⟪bitRemove a (π₁ a_1), π₂ a_1⟫ y), a ∉ g) := by
        intro g hg
        have := hy.left g
        apply hsub2 at hg
        exact this hg
       have hind := hind this
       have : (∀ (x y_1 : V), ⟪bitRemove a x, y_1⟫ ∈ bitRemove ⟪bitRemove a (π₁ a_1), π₂ a_1⟫ y ↔ ⟪insert a x, y_1⟫ ∈ s) := by
        intro x y2
        constructor
        · intro h
          have h2 := h
          apply hsub at h
          rw[hy.right x y2] at h
          simp only [mem_bitInsert_iff] at h
          cases h
          · expose_names
            rw[← h_3] at h2
            simp[remove_eq_iff] at h2
          · expose_names
            exact h_3
        · intro hi
          have h2 := hi
          apply susbset_insert at hi
          rw[← hy.right] at hi
          simp only [mem_bitRemove_iff, ne_eq, pair_ext_iff, not_and]
          simp only [hi, and_true]
          intro h3
          rw[← hiff x y2, h3, hiff] at h2
          by_cases heq : y2 = π₂ a_1
          · simp[insert, bitInsert, if_pos ha, heq, h] at h2
          · exact heq
       have hind := hind this
       rw[← hind, insert_remove]
       rw[hy.right, insert_if_mem ha]
       simp
   · exists w
     have hneq : ∀ x y, ⟪insert a x, y⟫ ≠ a_1 := by
      intro x y
      by_cases heq : ⟪insert a x, y⟫ = a_1
      rw[← heq] at ha
      have : π₁⟪insert a x, y⟫ = insert a x := by exact pi₁_pair (insert a x) y
      rw[this] at ha
      have := mem_insert a x
      contradiction
      exact heq
     simp only [mem_bitInsert_iff, hneq, false_or, and_imp]
     exact h_2

noncomputable def subs (a F : V) : V := Classical.choose! (ex_unique_subs F a)


theorem finite_ramsey (n:V): ∀ (m r:V), ∃ (l:V), ramsey l m (n+1) (r+1) := by
 induction n using (pi_succ_induction 5)
 · assumption
 · assumption
 · let φ : Semisentence ℒₒᵣ 1 := “n. ∀ m, ∀ r, ∃ l, !(ramseyDef.val) l m (n+1) (r+1) ”
   have hier : Hierarchy 𝚷 5 φ := by
    apply Hierarchy.all_iff.mpr
    apply sigma_to_pi
    apply Hierarchy.sigma_iff.mpr
    apply dummy_pi_to_sigma
    definability
   let phi : 𝚷-[5].Semisentence 1 := .mkPi φ hier
   have hphi : phi = .mkPi φ hier := by rfl
   have ha : 𝚷-[5]-Predicate[V] fun n ↦  ∀ (m r:V), ∃ (l:V), ramsey l m (n+1) (r+1) via phi := .mk fun v ↦ by
    simp only [hphi, HierarchySymbol.Semiformula.val_mkPi, Fin.Fin1.eq_one, Fin.isValue]
    definability
   exact ha.to_definable
 · intros m r
   exists m*(r+1)
   have := finite_ramsey_zero r m
   rw[zero_add]
   exact this
 · sorry
