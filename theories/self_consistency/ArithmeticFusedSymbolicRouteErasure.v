(** Lockstep of an arbitrary zero-action occurrence route with the literal
    digit history of an ordinary greedy observer. The intermediate index is
    measured from the end of the reverse digit table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticBoundedDigits
 ArithmeticBoundedDigitSubstitution ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRouteInduction ArithmeticRetainedRouteSyntax
 ArithmeticLiftedPassProgram ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticRankedOccurrenceInduction ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticFusedSymbolicZeroSuffix ArithmeticFusedSymbolicSweepErasure ArithmeticFusedSymbolicRouteDigit.
Module ArithmeticFusedSymbolicRouteErasure.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticBoundedDigits.ArithmeticBoundedDigits
 ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticFusedSymbolicRouteDigit.ArithmeticFusedSymbolicRouteDigit.
Local Abbreviation fs:=(nat->term). Local Abbreviation marked:=ArithmeticRetainedRouteSyntax.pass. Local Abbreviation sweep:=ArithmeticLiftedPassProgram.fact.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live.
Local Abbreviation prepared:=ArithmeticFusedSymbolicSweepErasure.prepared.
Definition shift_index G d i len (pos:derives G (Eq (Add (Succ d) i) len)):derives G (Eq (Add d (Succ i))len).
Proof. eapply transitivity;[apply arithmetic,addition_successor|].
 eapply transitivity;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|exact pos]. Defined.
Definition sweep_at G p d n x a y b i (M:derives G (ready p))(e:derives G (Eq n (p 14)))
 (before0:derives G (lookup (p 17)(ordinary p 0)(p 13)d x))(step:derives G (sweep (p 6)(p 7)n x a y b))
 (pos:derives G (Eq (Add (Succ d) i)(p 13))):derives G (digitF (p 17)(Succ(ordinary p 0))i y).
Proof.
 pose (now:=shift_index G d i (p 13) pos).
 pose (room:=right_equality G (Succ i)(Add d (Succ i))(p 13) now (ArithmeticDigitBounds.extend_left G d (Succ i))).
 eapply (advance G p i n x a y b);[exact M|exact e|exact room|eapply at_index;[exact before0|exact room|exact now]|exact step].
Defined.
Definition after G p d n x a y b (M:derives G (ready p))(e:derives G (Eq n (p 14)))
 (old:derives G (lookup (p 17)(ordinary p 0)(p 13)d x))(step:derives G (sweep (p 6)(p 7)n x a y b)):
 derives G (lookup (p 17)(ordinary p 0)(p 13)(Succ d)y).
Proof.
 pose proof (renaming _ _ S M) as mm;rewrite ready_ren in mm.
 pose proof (renaming _ _ S e) as ee;cbn [rename_formula] in ee.
 pose proof (renaming _ _ S old) as oo;rewrite lookup_ren in oo.
 pose proof (renaming _ _ S step) as ss;rewrite ArithmeticLiftedPassProgram.fact_ren in ss.
 apply all_intro,imp_intro,imp_intro;eapply (sweep_at _ (ren S p)(shift_term d)(shift_term n)(shift_term x)(shift_term a)(shift_term y)(shift_term b)(Var 0));
 [do 2 apply under;exact mm|do 2 apply under;exact ee|do 2 apply under;exact oo|do 2 apply under;exact ss|apply here].
Defined.
Definition rules:ArithmeticOccurrenceRouteInduction.laws target setup.
Proof.
 constructor.
 - intros G p M;apply imp_intro,and_intro;[apply eq_reflexivity|apply under,initial;exact M].
 - intros G p d w n x a y b M bnd path old step;apply imp_intro.
   pose (h:=imp_elim _ _ _ (under _ _ _ old)(here _ _)).
   apply and_intro;[eapply and_left;exact h|eapply (after _ p d n x a y b);[apply under;exact M|eapply and_left;exact h|eapply and_right;exact h|apply under;exact step]].
 - intros G p d w n x a k z e y b M bnd path old copied;apply imp_intro,false_elim.
   eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
   eapply right_equality;[apply here|apply ArithmeticFusedSymbolicZeroSuffix.positive].
Defined.
Definition state (p q:fs) z len n t l L v i:=if Nat.leb 20 i then q (i-20) else match i with
 |12=>z|13=>len|14=>n|15=>t|16=>l|17=>L|18=>v|_=>p i end.
Theorem at_rows G p q z n t l d m u a len L i
 (rt:derives G (ArithmeticOccurrenceRoutes.tables p))(M:derives G (prepared (marked p) q))
 (path:derives G (live p z d Zero n t l m u a))(start:derives G (digitF L (Succ(q 0))len t))
 (rows:derives G (ArithmeticNormalHistorySyntax.rows (q 0)(q 5)n L len))
 (pos:derives G (Eq (Add d i) len)):derives G (And (Eq m n)(digitF L (Succ(q 0))i u)).
Proof.
 pose (P:=state p q z len n t l L Zero). assert (m0:derives G (ready P)) by (apply and_intro;[exact M|apply and_intro;assumption]).
 pose (paid:=right_equality G d (Add d i) len pos (ArithmeticAdditionCancellation.extend_right G d i)).
 pose (index:=right_equality G i (Add d i) len pos (ArithmeticDigitBounds.extend_left G d i)).
 pose (inv:=ArithmeticOccurrenceRouteInduction.run target setup rules G P d Zero m u a rt m0 paid ltac:(do 3 eapply and_right;exact path)).
 pose (h:=imp_elim _ _ _ inv (eq_reflexivity G Zero)).
 apply and_intro;[eapply and_left;exact h|eapply at_index;[eapply and_right;exact h|exact index|exact pos]].
Qed.
Theorem digit G p q z n t l d m u a len v L i
 (rt:derives G (ArithmeticOccurrenceRoutes.tables p))(M:derives G (prepared (marked p) q))
 (path:derives G (live p z d Zero n t l m u a))(H:derives G (hist (q 0)(q 5)n t v len L))
 (pos:derives G (Eq (Add d i) len)):derives G (And (Eq m n)(digitF L (Succ(q 0))i u)).
Proof. eapply (at_rows G p q z n t l d m u a len L i);[exact rt|exact M|exact path|
 exact (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ H)|exact (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ H)|exact pos]. Qed.
Theorem ends G p q z n t l d m u a v L
 (rt:derives G (ArithmeticOccurrenceRoutes.tables p))(M:derives G (prepared (marked p) q))
 (path:derives G (live p z d Zero n t l m u a))(H:derives G (hist (q 0)(q 5)n t v d L)):
 derives G (And (Eq m n)(Eq u v)).
Proof.
 pose (d0:=digit G p q z n t l d m u a d v L Zero rt M path H (arithmetic G _ (addition_zero d))).
 apply and_intro;[eapply and_left;exact d0|eapply ArithmeticNormalHistoryTraversal.digit_unique;[eapply and_right;exact d0|exact (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ H)]].
Qed.
End ArithmeticFusedSymbolicRouteErasure.
Print Assumptions ArithmeticFusedSymbolicRouteErasure.digit.
Print Assumptions ArithmeticFusedSymbolicRouteErasure.ends.
