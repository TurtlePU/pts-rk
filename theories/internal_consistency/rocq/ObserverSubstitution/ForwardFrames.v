(** The six recursive edges of Tree and Children with an explicit remaining
    witness budget. Neither auxiliary membership nor formation is repriced. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticPairDeductions ArithmeticCallBounds ArithmeticEquality ArithmeticCallCongruence ArithmeticPairEnvelope
 ArithmeticBinaryConstructors ArithmeticDigitBounds ArithmeticAdditionOrder.
From ObserverSubstitution Require Import ShiftResources ShiftLookup PullResources ForwardLookup ForwardBudget ForwardInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation cell:=(binary GExtend).
Ltac fund_part h:=first [component h|component (and_left _ _ _ h)].
Ltac unpack h:=let r:=fresh "res" in pose proof (and_right _ _ _ h) as r;
 let left:=fresh "fuel" in pose proof (and_left _ _ _ r) as left;
 let rem:=constr:(and_right _ _ _ r) in let label:=fresh "label" in pose proof (and_left _ _ _ rem) as label;
 let both:=constr:(and_right _ _ _ rem) in let e:=fresh "envfit" in pose proof (and_left _ _ _ both) as e;
 let q:=fresh "tokfit" in pose proof (and_right _ _ _ both) as q.
Ltac subterm:=first [apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound|
 eapply transitive;[apply ArithmeticPairDeductions.left_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]|
 eapply transitive;[apply ArithmeticPairDeductions.right_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]].
Lemma lambda G P j k a E F xs q d (M:derives G (funded P))
 (H:derives G (aligned P j k a E F (pair_term xs q) (unary CAbstraction d))):
 derives G (aligned P (Succ j) (Succ k) a (cell E xs) (cell F xs) q d).
Proof. unpack H;apply and_intro;[apply ForwardLookup.extend;[fund_part M|exact (and_left _ _ _ H)]|].
 unfold reserve;apply and_intro;[eapply descend;[exact fuel|subterm]|apply and_intro;[exact label|apply and_intro]].
 - apply cell_next;[exact envfit|eapply down;[exact tokfit|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound]].
 - apply ForwardBudget.weaken;eapply down;[exact tokfit|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Qed.
Lemma child_frame G P j k a E F q d t e (H:derives G (aligned P j k a E F q d))
 (cost:derives G (Le (Succ e) d)) (token:derives G (fits P (Succ j) t)):
 derives G (aligned P (Succ j) k a E F t e).
Proof. unpack H;apply and_intro;[exact (and_left _ _ _ H)|].
 unfold reserve;apply and_intro;[eapply descend;eassumption|apply and_intro;[exact label|apply and_intro;[apply ForwardBudget.weaken,envfit|exact token]]].
Qed.
Lemma function G P j k a E F q xs h ds
 (H:derives G (aligned P j k a E F q (pair_term xs (pair_term h ds)))):
 derives G (aligned P (Succ j) k a E F (pair_term xs q) h).
Proof. unpack H;eapply child_frame;[exact H|subterm|apply pair_next;[apply seed|exact tokfit]].
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact (proof_bound _ _ _ _ fuel)].
Qed.
Lemma argument G P j k a E F q xs h ds
 (H:derives G (aligned P j k a E F q (pair_term xs (pair_term h ds)))):
 derives G (aligned P (Succ j) k a E F xs ds).
Proof. unpack H;eapply child_frame;[exact H|subterm|apply seed].
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact (proof_bound _ _ _ _ fuel)].
Qed.
Lemma list_child G P j k a E F q qs h ds (left:bool)
 (H:derives G (aligned P j k a E F (pair_term q qs) (pair_term h ds))):
 derives G (aligned P (Succ j) k a E F (if left then q else qs) (if left then h else ds)).
Proof. unpack H;destruct left;eapply child_frame;[exact H|subterm| |exact H|subterm|];
 apply ForwardBudget.weaken;eapply down;[exact tokfit|apply ArithmeticCallBounds.forget_successor;subterm|exact tokfit|apply ArithmeticCallBounds.forget_successor;subterm].
Qed.
Lemma head_price G P tag j k a E F t y q d (M:derives G (funded P))
 (row:derives G (rawf P Shift [k;t;y])) (H:derives G (aligned P j k a E F q d)):
 derives G (Le (invoke (op tag) [a;F;y;q;d]) (new_bound P)).
Proof. unpack H;pose proof (index_bound _ _ _ _ fuel) as j0. apply pay;[exact M|cbn;lia|].
 repeat split;first [exact tt|exact (field_at _ _ _ _ j0 envfit)|exact (field_at _ _ _ _ j0 tokfit)|
 apply (field G (scale P));first [exact label|exact (proof_bound _ _ _ _ fuel)|eapply transitive;[exact (raw_field _ _ _ _ 2 row)|fund_part M]]].
Qed.
Lemma lookup_price G P j k a E F c i q d (M:derives G (funded P))
 (num:derives G (rawf P Natural [c;i])) (H:derives G (aligned P j k a E F q d)):
 derives G (Le (invoke Lookup [F;i;q]) (new_bound P)).
Proof. unpack H;pose proof (index_bound _ _ _ _ fuel) as j0. apply pay;[exact M|cbn;lia|].
 repeat split;first [exact tt|exact (field_at _ _ _ _ j0 envfit)|exact (field_at _ _ _ _ j0 tokfit)|
 apply (field G (scale P));eapply transitive;[exact (raw_field _ _ _ _ 1 num)|fund_part M]].
Qed.
