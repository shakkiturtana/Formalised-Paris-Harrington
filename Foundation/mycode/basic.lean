import Foundation
namespace LO.FirstOrder.Arithmetic
set_option linter.style.multiGoal false
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* Peano]
instance peano_to_sigma0 : V ⊧ₘ* 𝗜𝚺₁ := by
  apply ModelsTheory.add_iff.mpr
  constructor
  · exact ModelsTheory.of_add_left V 𝗣𝗔⁻ (InductionScheme ℒₒᵣ Set.univ)
  have h := ModelsTheory.of_add_right V 𝗣𝗔⁻ (InductionScheme ℒₒᵣ Set.univ)
  expose_names
  have ha : (InductionScheme ℒₒᵣ (Hierarchy 𝚺 1)) ⊆ (InductionScheme ℒₒᵣ Set.univ) := by
    exact InductionScheme_subset fun {φ} a ↦ trivial
  exact ModelsTheory.of_ss h ha
instance peano_to_sigman : ∀ m, V ⊧ₘ* 𝗜𝗡𝗗𝚺 m := by
 intro m
 apply ModelsTheory.add_iff.mpr
 constructor
 · exact ModelsTheory.of_add_left V 𝗣𝗔⁻ (InductionScheme ℒₒᵣ Set.univ)
 have h := ModelsTheory.of_add_right V 𝗣𝗔⁻ (InductionScheme ℒₒᵣ Set.univ)
 expose_names
 have ha : (InductionScheme ℒₒᵣ (Hierarchy 𝚺 m)) ⊆ (InductionScheme ℒₒᵣ Set.univ) := by
  exact InductionScheme_subset fun {φ} a ↦ trivial
 exact ModelsTheory.of_ss h ha

lemma add_trash {a b:V}(c:V) : a=b → a+c=b+c := by simp

lemma minus_add (a b :V)(h: b≤ a):a-b+b=a:= by
 refine tsub_add_cancel_of_le h

lemma pair_eq_right {a b: V}(c : V) : a=b → pair c a = pair c b := by exact fun a_1 ↦pair.congr_simp c c rfl a b a_1

lemma succ_ne_zero' (x:V): x+1≠ 0 := by simp

lemma add_eq_imp_zero (a:V): a+(1:V)=(1:V) → a=(0:V) := by
 simp

 lemma succ_gt_zero (a:V): (0:V)<a+(1:V) := by
 refine add_pos_iff.mpr ?_
 right
 exact zero_lt_one' V

lemma add_minus (a b : V): a+b-b=a := by simp

lemma lt_if_eq_or_lt (a b : V) : a<b → a=b-1 ∨ a < b-1 := by
 have h := zero_or_succ b
 cases h
 expose_names
 intro h'
 rw[h] at h'
 exfalso
 exact not_lt_zero h'
 expose_names; cases h; expose_names
 rw[h, add_minus]
 intro h
 apply lt_succ_iff_eq_or_succ.mp
 exact h

lemma remove_trash {a b: V} (c : V): a+c = b+c → a=b := by
 simp

lemma le_of_pair_left (a b : V) : a≤ pair a b := by
 simp

lemma le_of_pair_right (a b : V) : b≤ pair a b := by
 simp

lemma pi1_le_pair (p:V) : π₁ p ≤ p := by simp

lemma pi2_le_pair (p:V) : π₂ p ≤ p := by simp

lemma ex_pair_iff  {R : V→V→V→Prop}(p :V): (∃ a ≤ p, ∃ b ≤ p, p = pair a b ∧ R a b p) ↔ p = pair (π₁ p) (π₂ p)∧ R (π₁ p) (π₂ p) p := by
 simp only [pair_unpair, true_and]
 constructor
 intro h
 cases h; expose_names; cases h.right; expose_names
 rw[h_1.right.left]
 simp only [pi₁_pair, pi₂_pair]
 rw[← h_1.right.left]
 exact h_1.right.right
 intro h
 exists (π₁ p)
 constructor
 exact pi1_le_pair p
 exists π₂ p
 constructor
 exact pi2_le_pair p
 simp[h]

lemma pair_pi (p:V) : pair (π₁ p) (π₂ p) = p := by simp

lemma eq_symm_iff : a=b ↔ b=a := by
 constructor
 intro h
 symm
 exact h
 intro h
 symm
 exact h

lemma pair_of_zeroes : pair (0:V) (0:V) = (0:V) := by
 symm
 apply pair_graph.mpr
 simp

lemma pair_ex_iff_left (p x:V) : (∃ a, pair x a=p) ↔ π₁ p = x := by
 constructor
 intro h; cases h; expose_names
 rw[← h]
 simp
 intro h
 exists (π₂ p)
 rw[← h]
 simp
lemma pair_ex_iff_right (p x:V) : (∃ a, pair a x=p) ↔ π₂ p = x := by
 constructor
 intro h; cases h; expose_names
 rw[← h]
 simp
 intro h
 exists (π₁ p)
 rw[← h]
 simp

 lemma pi2_zero : π₂ (0:V) = (0:V) := by
 rw[← pair_of_zeroes]
 simp only [pi₂_pair]
 rw[pair_of_zeroes]
lemma pi1_zero : π₁ (0:V) = (0:V) := by
 rw[← pair_of_zeroes]
 simp only [pi₁_pair]
 rw[pair_of_zeroes]

lemma subset_eq {A B : V} (ha : A⊆ B)(hb : B ⊆ A) : A=B := by
 apply mem_ext
 rw[subset_iff] at ha
 rw [subset_iff] at hb
 intro i
 constructor
 exact ha i
 exact hb i

lemma neqeq_iff_neq : ¬x=y ↔ x≠ y := by exact Eq.to_iff rfl

lemma add_minus_assoc (a b c : V)(hle : c≤ b): a+b-c = a+(b-c) := by
 refine add_tsub_assoc_of_le hle a

lemma ball_if_le_succ (n:V)(P:V→ Prop):(∀ x≤(n+1), P x) → (∀ x≤ n, P x) := by
 intros h x hle
 have hle2 : x ≤ n+1 := by exact le_add_right hle
 exact h x hle2

lemma ball_to_ball_le (n m:V)(hlt :n≤m)(P : V→ Prop) : (∀ x≤ m, P x) → ∀ x≤ n, P x := by
 intros h x h2
 have h3 := h x
 have : x≤ m := by
  trans n
  exact h2
  exact hlt
 exact h3 this
