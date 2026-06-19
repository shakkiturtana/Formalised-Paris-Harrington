import Foundation.mycode.seq
namespace LO.FirstOrder.Arithmetic
set_option linter.style.multiGoal false
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* Peano]

def _root_.LO.FirstOrder.Arithmetic.oSeqDef : 𝚺₀.Semisentence 1 := .mkSigma
 “S. !seqDef S ∧ ∃ lhS<⁺2*S, !lhDef lhS S ∧ ∃ lhS'<⁺lhS, !subDef lhS' lhS 1 ∧ ∀ i<lhS', ∃ a <⁺ S, ∃ b <⁺ S, !znthDef a S i ∧ !znthDef b S (i+1) ∧ a<b”

def oSeq (S : V) : Prop := Seq S ∧ ∀ i<(lh S)-1, znth S i < znth S (i+1)

lemma oSeq_iff (S:V): oSeq S ↔  Seq S ∧ ∃ lhS≤ 2*S, lhS = lh S ∧ ∃ lhS'≤lhS, lhS' = lhS-1 ∧ ∀ i<lhS', ∃ a ≤  S, ∃ b ≤  S, a = znth S i ∧ b = znth S (i+1) ∧ a<b := by
 simp only [↓existsAndEq, lh_bound, tsub_le_iff_right, le_add_iff_nonneg_right, zero_le,
   znth_le_self, true_and]
 rw [oSeq]

instance oSeq_defined : 𝚺₀-Predicate (oSeq : V → Prop) via oSeqDef := .mk <| by
  intro v; simp [oSeqDef, oSeq_iff]

instance oSeq_definable : 𝚺₀-Predicate (oSeq : V → Prop) := oSeq_defined.to_definable

instance oSeq_definable' (ℌ) : ℌ-Predicate (oSeq : V → Prop) := oSeq_definable.of_zero

def _root_.LO.FirstOrder.Arithmetic.oSeqSetLenDef : 𝚺₀.Semisentence 3 := .mkSigma
 “S A n. !oSeqDef S ∧ ∀ p ∈' S, ∃ a <⁺ p, ∃ b <⁺ p, !pairDef p a b ∧ b ∈ A ∧ !lhDef n S”
def oSeqSetLen (S A n :V) : Prop := oSeq S ∧ ∀ p ∈ S, ∃ a b, p = pair a b ∧ b ∈ A ∧ n = lh S
lemma oSeqSetLen_iff (S A n : V) : oSeqSetLen S A n ↔ oSeq S ∧ ∀ p ∈ S, ∃ a ≤  p, ∃ b ≤ p, p = pair a b ∧ b ∈ A ∧ n = lh S := by
 constructor
 rw[oSeqSetLen]
 intro hoseq
 constructor
 · exact hoseq.left
 intros p hp
 have hsl := hoseq.right p hp
 cases hsl; expose_names; cases h; expose_names
 rw [h.left]
 exists w
 constructor
 exact le_of_pair_left w w_1
 exists w_1
 constructor
 exact le_of_pair_right w w_1
 constructor
 · rfl
 · exact h.right
 intro h
 rw[oSeqSetLen]
 constructor
 · exact h.left
 intros p hp
 have hsl := h.right p hp
 cases hsl; expose_names; cases h_1; expose_names; cases right; expose_names
 exists w
 exists w_1
 exact h_1.right

instance oSeqSetLen_defined : 𝚺₀-Relation₃[V] oSeqSetLen via oSeqSetLenDef := .mk fun v ↦ by
 simp[oSeqSetLenDef, oSeqSetLen_iff]

instance oSeqSetLen_definable : 𝚺₀-Relation₃[V] oSeqSetLen := oSeqSetLen_defined.to_definable

instance oSeqSetLen_definable' (ℌ : HierarchySymbol) : ℌ-Relation₃[V] oSeqSetLen := oSeqSetLen_definable.of_zero

def oSeqSetLen' (A n:V) (S : V) : Prop := oSeqSetLen S A n

lemma oSeqSetLen_Seq {A n : V}(S:V)(hoseq : oSeqSetLen S A n): Seq S := by
 rw[oSeqSetLen, oSeq] at hoseq
 tauto

lemma singleton_oSeq (a:V) : oSeq !⟦a⟧ := by
 simp[oSeq]
