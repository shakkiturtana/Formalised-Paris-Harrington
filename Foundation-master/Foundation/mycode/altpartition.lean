import Foundation.mycode.cardinality
import Foundation.mycode.orderedSequence
namespace LO.FirstOrder.Arithmetic
set_option linter.style.multiGoal false
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* Peano]

def partition'(S A k r : V): Prop := ∀ a, (a∈ (domain S)↔ oSeqSetLen a A k) ∧ range S ⊆ under r

def part(a S A k r : V): Prop := (a∈ (domain S)↔ oSeqSetLen a A k) ∧ range S ⊆ under r

def partDef : 𝚺₀.Semisentence 5:= .mkSigma
 “a S A k r. ∃ d <⁺ 2*S, !domainDef d S ∧ (a ∈ d ↔ !oSeqSetLenDef a A k) ∧ ∃ ran <⁺ 2*S, !rangeDef ran S ∧ ∀ x ∈' ran, x < r ”

def partitionDef' : Semisentence ℒₒᵣ 4 :=  “S A k r. ∀ a, ∃ d <⁺ 2*S, !domainDef d S ∧ (a ∈ d ↔ !oSeqSetLenDef a A k) ∧ ∃ ran <⁺ 2*S, !rangeDef ran S ∧ ∀ x ∈' ran, x < r ”



lemma part_pi1 : Hierarchy 𝚷 1 partitionDef' := by
 apply sigma_to_pi
 definability

def _root_.LO.FirstOrder.Arithmetic.partitionDef2 : 𝚷₁.Semisentence 4 := .mkPi
 partitionDef' part_pi1

lemma part_iff (S A k r : V): partition' S A k r ↔ ∀ a, ∃ d ≤ 2*S, domain S = d ∧ (a ∈ d ↔ oSeqSetLen a A k) ∧ ∃ ran ≤  2*S, range S = ran ∧ ∀ x ∈ ran, x<r := by
 simp[partition', ran_under_subset_iff]
instance partition'_defined : 𝚷₁-Relation₄[V] partition' via partitionDef2 := .mk fun v ↦ by
 simp[partitionDef2, partitionDef', part_iff]
instance partition'_definable : 𝚷₁-Relation₄[V] partition' := partition'_defined.to_definable

def homogenous' (H F : V)(A k : V) : Prop := partition' F A k (range F) ∧ H ⊆ A ∧ ∀ a b, (oSeqSetLen a H k ∧ oSeqSetLen b H k) → ∃ c, pair a c ∈ F ∧ pair b c ∈ F

def _root_.LO.FirstOrder.Arithmetic.homogenousDef' : 𝚷₁.Semisentence 4 := .mkPi
“H F A k. ∃ r<⁺2*F, !rangeDef r F ∧ !partitionDef2 F A k r ∧ !bitSubsetDef H A ∧ ∀ a, ∀ b, (!oSeqSetLenDef a H k ∧ !oSeqSetLenDef b H k) → ∃ c∈'r, ∃ d∈'F, ∃ e ∈'F, !pairDef d a c ∧ !pairDef e b c”

lemma homogenous_iff' (H F A k:V) : homogenous' H F A k ↔
                                     ∃ r≤ 2*F, r = range F ∧ partition' F A k r ∧ H ⊆ A ∧ ∀ a, ∀ b, (oSeqSetLen a H k ∧ oSeqSetLen b H k) → ∃ c∈r, ∃ d∈F, ∃ e ∈F, d = pair a c ∧ e = pair b c := by
 simp only [homogenous', and_imp, ↓existsAndEq, range_bound, and_self, and_true, true_and,
   and_congr_right_iff]
 intros part sub
 constructor
 intro h
 intros a b ha hb
 have h' := h a b ha hb
 cases h'; expose_names
 exists w
 constructor
 apply mem_range_iff.mpr
 exists a
 exact h_1.left
 exact h_1

 intro h
 intros a b ha hb
 have h' := h a b ha hb
 cases h'; expose_names
 exists w
 exact h_1.right

instance homogenous_defined' : 𝚷₁-Relation₄[V] homogenous' via homogenousDef' := .mk fun v ↦ by
 simp[homogenousDef', homogenous_iff']
instance homogenous_definable' : 𝚷₁-Relation₄[V] homogenous' := homogenous_defined'.to_definable

def ramsey' (n a k r : V) : Prop := ∀ F, partition' F (under n) k r → ∃ H, H ⊆ (under n) ∧ cardinality H ≥ a ∧ homogenous' H F (under n) k

def ramDef' : Semisentence ℒₒᵣ 4 :=
 “n a k r. ∀ F, ∃ un <⁺ 2*F, (!underDef un n ∧ !partitionDef2 F un k r) →
  (∃ H <⁺ un, !bitSubsetDef H un ∧ ∃ c < H, !cardinalityDef c H ∧ c+1>a ∧ !homogenousDef' H F un k)”

lemma ram_hierarchy' : Hierarchy 𝚷 2 ramDef' := by
 rw[ramDef']
 refine Hierarchy.all_iff.mpr ?_
 simp only [Nat.reduceAdd, Fin.isValue, Nat.succ_eq_add_one, Hierarchy.bexLTSucc_iff,
   Hierarchy.imp_iff, Polarity.alt_pi, Hierarchy.and_iff, Hierarchy.rew_iff,
   HierarchySymbol.Semiformula.hierarchy_zero, true_and, Hierarchy.bexLT_iff, Hierarchy.lt]
 constructor
 have hp := LO.FirstOrder.Arithmetic.Hierarchy.strict_mono partitionDef2.hierarchy_pi 𝚺 (lt_add_one 1)
 rw[one_add_one_eq_two] at hp
 exact hp
 constructor
 have hp := LO.FirstOrder.Arithmetic.Hierarchy.strict_mono cardinalityDef.hierarchy_sigma 𝚷 (lt_add_one 1)
 rw[one_add_one_eq_two] at hp
 exact hp
 have hp := LO.FirstOrder.Arithmetic.Hierarchy.strict_mono homogenousDef'.hierarchy_pi 𝚷 (lt_add_one 1)
 rw[one_add_one_eq_two] at hp
 exact hp

def _root_.LO.FirstOrder.Arithmetic.ramseyDef' : 𝚷-[2].Semisentence 4 := .mkPi
ramDef' ram_hierarchy'

lemma partition_domain_iff' {F A k r : V}: partition' F A k r → (∀ a,  a ∈ domain F ↔ oSeqSetLen a A k) := by
 intro h
 rw[partition'] at h
 intro a
 exact (h a).left
