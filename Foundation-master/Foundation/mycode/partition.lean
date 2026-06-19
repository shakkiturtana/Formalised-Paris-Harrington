import Foundation.mycode.cardinality
namespace LO.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* Peano]
set_option linter.style.multiGoal false
def subsetN (n A B:V):Prop := A⊆ B ∧ n = cardinality A
def subsetNDef : 𝚺₁.Semisentence 3 := .mkSigma
 “n A B. !bitSubsetDef A B ∧ !cardinalityDef n A”
instance subsetN_defined : 𝚺₁-Relation₃[V] subsetN via subsetNDef := .mk fun v ↦ by
 simp[subsetNDef, subsetN]
instance subsetN_definable : 𝚺₁-Relation₃[V] subsetN := subsetN_defined.to_definable
def partition (S A k r:V):Prop := IsMapping S ∧ (∀ a, (a∈ (domain S)↔ subsetN k a A)) ∧ range S ⊆ under r
--non-trivial partition does not include strange empty partitions
def nt_partition (S A k r : V) : Prop := k ≤ cardinality A ∧ partition S A k r

def partitionDef2' : Semisentence ℒₒᵣ 4 :=  “S A k r. !isMappingDef S ∧ (∀ a, ∃ d <⁺ 2*S, !domainDef d S ∧ (a ∈ d ↔ !subsetNDef k a A)) ∧ ∃ ran <⁺ 2*S, !rangeDef ran S ∧ ∀ x ∈' ran, x < r ”

private lemma part2_pi2 : Hierarchy 𝚷 2 partitionDef2' := by
 rw[partitionDef2']
 simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Hierarchy.and_iff, Hierarchy.rew_iff,
   HierarchySymbol.Semiformula.hierarchy_zero, Hierarchy.all_iff, Hierarchy.bexLTSucc_iff, true_and,
   Hieralchy.ballIn, Hierarchy.lt, and_self, and_true]
 apply LO.FirstOrder.Arithmetic.Hierarchy.iff_iff.mpr
 simp only [Fin.isValue, Hierarchy.bit, Polarity.alt_pi, Hierarchy.rew_iff, true_and]
 constructor
 have hp := LO.FirstOrder.Arithmetic.Hierarchy.strict_mono subsetNDef.hierarchy_sigma 𝚷 (lt_add_one 1)
 rw[one_add_one_eq_two] at hp
 exact hp
 have hp := LO.FirstOrder.Arithmetic.Hierarchy.strict_mono subsetNDef.hierarchy_sigma 𝚺 (lt_add_one 1)
 rw[one_add_one_eq_two] at hp
 exact hp

def _root_.LO.FirstOrder.Arithmetic.partitionDef : 𝚷-[2].Semisentence 4 := .mkPi
partitionDef2' part2_pi2
def nt_partDef : Semisentence ℒₒᵣ 4 :=
“S A k r. (∃ n, !cardinalityDef n A ∧ k ≤ n)∧ !(partitionDef.val) S A k r”
private lemma nt_partpi2 : Hierarchy 𝚷 2 nt_partDef := by
 apply Hierarchy.and_iff.mpr
 constructor
 · apply dummy_sigma_to_pi
   definability
 · definability

def _root_.LO.FirstOrder.Arithmetic.nt_partitionDef : 𝚷-[2].Semisentence 4 := .mkPi
nt_partDef nt_partpi2

lemma partition_iff (S A k r : V): partition S A k r ↔ IsMapping S ∧  (∀ a, ∃ d ≤ 2*S, domain S = d ∧ (a ∈ d ↔ subsetN k a A)) ∧ ∃ ran ≤  2*S, range S = ran ∧ ∀ x ∈ ran, x<r := by
 simp[partition, ran_under_subset_iff]

instance partition_defined : 𝚷-[2]-Relation₄[V] partition via partitionDef := .mk fun v ↦ by
 simp[partitionDef, partitionDef2', partition_iff]
instance partition_definable : 𝚷-[2]-Relation₄[V] partition := partition_defined.to_definable

instance nt_partition_defined : 𝚷-[2]-Relation₄[V] nt_partition via nt_partitionDef := .mk fun v ↦ by
 simp[nt_partitionDef, nt_partDef, nt_partition]
instance nt_partition_definable : 𝚷-[2]-Relation₄[V] partition := partition_defined.to_definable

lemma partition_domain_iff {F A k r : V}: partition F A k r → (∀ a,  a ∈ domain F ↔ subsetN k a A ) := by
 intro h
 rw[partition] at h
 have := h.right.left
 exact this

lemma partition_mapping {F A k r : V}: partition F A k r → IsMapping F := by
 rw[partition]
 tauto

lemma partition_range {F A k r : V}: partition F A k r → range F ⊆ under r := by
 rw[partition]
 tauto
--if k>cardinality H, it is homogenous regardless of H.
def homogenous (H F k : V) : Prop := k ≤ cardinality H ∧ ∀ a b, (subsetN k a H ∧ subsetN k b H) → ∃ c, pair a c ∈ F ∧ pair b c ∈ F

def homogenousDef' : Semisentence ℒₒᵣ 3 :=
“H F k. (∃ n,(!cardinalityDef n H ∧ k ≤ n)) ∧ ∀ a, ∀ b, (!subsetNDef k a H ∧ !subsetNDef k b H) → ∃ d∈'F, ∃ c<⁺d, ∃ e ∈'F, !pairDef d a c ∧ !pairDef e b c”

lemma hier_homogenous : Hierarchy 𝚷 2 homogenousDef' := by
 simp only [homogenousDef', Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Hierarchy.and_iff,
   Hierarchy.rew_iff, HierarchySymbol.Semiformula.hierarchy_zero, Hierarchy.all_iff,
   Hierarchy.imp_iff, Polarity.alt_pi, and_self, Hieralchy.bexIn, Hierarchy.bexLTSucc_iff, and_true]
 constructor
 · apply dummy_sigma_to_pi
   definability
 · apply sigma_succ
   definability
def _root_.LO.FirstOrder.Arithmetic.homogenousDef : 𝚷-[2].Semisentence 3 := .mkPi
homogenousDef' hier_homogenous

lemma homogenous_iff (H F k:V) : homogenous H F k ↔
                                    (∃ n, n = cardinality H ∧ k ≤ n)∧ ∀ a, ∀ b, (subsetN k a H  ∧ subsetN k b H) →  ∃ d∈F, ∃ c≤ d, ∃ e ∈F, d = pair a c ∧ e = pair b c := by
 simp[homogenous]


instance homogenous_defined : 𝚷-[2]-Relation₃[V] homogenous via homogenousDef := .mk fun v ↦ by
 simp[homogenousDef,homogenousDef', homogenous_iff]
instance homogenous_definable : 𝚷-[2]-Relation₃[V] homogenous := homogenous_defined.to_definable

lemma exists_subsetN (n: V): ∀ A,  n < (cardinality A) + 1 → ∃ B, subsetN n B A := by
 induction n using (pi_succ_induction (3))
 assumption
 assumption
 let φ : Semisentence ℒₒᵣ 1 := “n. ∀ A,  (∃ k, !cardinalityDef k A ∧ n < k+1) → ∃ B,!subsetNDef n B A”
 have hier : Hierarchy 𝚷 3 φ := by
  apply sigma_to_pi
  apply Hierarchy.imp_iff.mpr
  constructor
  apply dummy_sigma_to_pi
  definability
  simp only [Nat.reduceAdd, Nat.succ_eq_add_one, Fin.isValue, Hierarchy.sigma_iff,
    Hierarchy.rew_iff]
  have := Hierarchy.strict_mono subsetNDef.hierarchy_sigma 𝚺 (one_lt_two)
  exact this
 let phi : 𝚷-[3].Semisentence 1 := .mkPi φ hier
 have hphi : phi = .mkPi φ hier := by rfl
 have ha : 𝚷-[3]-Predicate[V] fun n ↦ ∀ (A : V),  n < cardinality A + 1 → ∃ B,subsetN n B A via phi := .mk fun v ↦ by
  simp only [hphi, HierarchySymbol.Semiformula.val_mkPi, Fin.Fin1.eq_one, Fin.isValue]
  definability
 exact ha.to_definable
 intro A
 intro h
 exists ∅
 simp only [subsetN, empty_subset, true_and]
 rw[card_empty]
 expose_names; intro A hx
 have hlt : x<(cardinality A) +1 := by
  trans x+1
  exact lt_add_one x
  exact hx
 have h' := h A hlt
 cases h'; expose_names
 rw[subsetN] at h_1
 apply (add_lt_add_iff_right 1).mp at hx
 rw[h_1.right] at hx
 have hmem := strict_subset_exists_ex_elem w A h_1.left hx
 cases hmem; expose_names
 exists insert w_1 w
 rw[subsetN]
 constructor
 simp only [subset_iff, mem_bitInsert_iff, forall_eq_or_imp]
 constructor
 exact h_2.left
 exact subset_iff.mp h_1.left
 rw[insert_card, h_1.right]
 exact h_2.right

lemma removeBig_subsetN {A B n : V}(hsub : subsetN (n+1) B A) : subsetN n (removeBig B) A := by
 rw[subsetN] at hsub
 rw[subsetN]
 constructor
 · have := removeBig_subset B
   trans B
   · exact this
   · exact hsub.left
 · apply remove_trash 1
   rw[removeBig_card, hsub.right]
   have := card_succ_set_nempty hsub.right
   exact pos_of_ne_zero this

lemma not_ex_subsetN (n : V) : ∀ A, cardinality A < n → ¬∃ B,  (subsetN n B A) := by
 induction n using (pi_succ_induction (3))
 · assumption
 · assumption
 · let φ : Semisentence ℒₒᵣ 1 := “n.∀ A, (∃ c, !cardinalityDef c A ∧ c<n) → ¬ ∃ B,!(subsetNDef.val) n B A”
   have hier : Hierarchy 𝚷 3 φ := by
    apply sigma_to_pi
    apply Hierarchy.imp_iff.mpr
    constructor
    · simp only [Polarity.alt_sigma, Nat.reduceAdd, Nat.succ_eq_add_one, Fin.isValue]
      apply dummy_sigma_to_pi
      definability
    · apply dummy_pi_to_sigma
      definability
   let phi : 𝚷-[3].Semisentence 1 := .mkPi φ hier
   have hphi : phi = .mkPi φ hier := by rfl
   have ha : 𝚷-[3]-Predicate[V] fun n ↦ ∀ A, cardinality A < n → ¬∃ B,  (subsetN n B A)  via phi := .mk fun v ↦ by
    simp only [Fin.Fin1.eq_one, Fin.isValue, not_exists]
    definability
   exact ha.to_definable
 · intros a h
   apply not_lt_zero at h
   contradiction
 · expose_names
   intros A h2 hc
   cases hc; expose_names
   rw[subsetN] at h_1
   let w' := removeBig w
   have hw' : w' = removeBig w := by rfl
   let A' := bitRemove (‖w‖ -1) A
   have hA' : A' = bitRemove (‖w‖ -1) A := by rfl
   have : subsetN x w' A' := by
    rw[subsetN]
    constructor
    · simp only [Subset, hw', removeBig, mem_bitRemove_iff, ne_eq, hA', and_imp]
      intros i h1 h2
      rw[subset_iff] at h_1
      constructor
      · exact h1
      · exact h_1.left i h2
    · apply remove_trash 1
      rw[hw', removeBig_card, h_1.right]
      have := card_succ_set_nempty h_1.right
      exact pos_of_ne_zero this
   have he : ∃ B, subsetN x B A' := by
    exists w'
   have ha := h A'
   have hcard : cardinality (A') + 1 = cardinality A := by
    apply remove_card
    rw[subset_iff] at h_1
    have := card_succ_set_nempty h_1.right
    exact h_1.left (‖w‖ - 1) (len_pred_in_self w this)
   have hex := removeBig_subsetN h_1
   rw[← hcard] at h2
   rw[add_lt_add_iff_right 1] at h2
   exact ha h2 he

lemma not_subsetN {n A : V}(hlt : cardinality A < n): ∀ B, ¬ (subsetN n B A) := by
 have h := not_ex_subsetN n
 tauto

lemma exists_subsetN_containing (a n A: V)(hin :a∈ A)(hle : (n+1) ≤  (cardinality A)): ∃ B, subsetN (n+1) B A∧ a∈ B := by
 rw [le_iff_lt_succ] at hle
 have h := exists_subsetN (n+1) A hle
 cases h; expose_names
 by_cases ha:a∈ w
 · exists w
 exists (insert a (removeBig w))
 rw[subsetN] at h
 constructor
 · rw[subsetN]
   constructor
   · rw[removeBig]
     simp only [Subset, mem_bitInsert_iff, mem_bitRemove_iff, ne_eq, forall_eq_or_imp, and_imp]
     constructor
     · exact hin
     · intros a' ha'
       rw[subset_iff] at h
       exact h.left a'
   · rw[insert_card, removeBig_card]
     · exact h.right
     · have nempty := card_succ_set_nempty h.right
       apply pos_iff_ne_zero.mpr
       exact nempty
     have hsub := removeBig_subset w
     rw[subset_iff] at hsub
     intro h
     exact ha (hsub a h)
 · simp

lemma small_set_part_domain_empty {F A k r : V}(hp : partition F A k r) : (cardinality A < k)→ domain F = ∅ := by
 intro h
 apply mem_ext
 intro a
 rw[partition_domain_iff hp]
 have h2 := not_subsetN h a
 have h3 := not_mem_empty a
 constructor
 · intro h
   contradiction
 · intro h; contradiction

lemma partition_domain_under {F A k r : V}(hp : partition F A (k+1) r)(fpos : 0< domain F) : A ≤ domain F := by
 apply if_ex_lt_set_le
 · exact fpos
 intro a ha
 by_cases hc : k+1 > cardinality A
 · have := small_set_part_domain_empty hp hc
   rw[pos_iff_ne_zero] at fpos
   contradiction
 have temp : k + 1 ≤ cardinality A := by exact Std.not_lt.mp hc
 have esub := exists_subsetN_containing a k A ha temp
 cases esub; expose_names
 exists w
 constructor
 · rw[partition_domain_iff hp]
   exact h.left
 · apply lt_of_mem
   exact h.right
