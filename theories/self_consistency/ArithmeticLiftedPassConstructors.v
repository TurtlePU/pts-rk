(** Literal constructors of the decorated pass. The beta case receives
    actual independently checked raw substitution and stamp substitution. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticPositiveClosureSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornConstruction ArithmeticNormalConstructors ArithmeticLocalAssignments ArithmeticStampCopyProgram ArithmeticLiftedPassProgram.
Module ArithmeticLiftedPassConstructors.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticLiftedPassProgram.ArithmeticLiftedPassProgram.
Local Abbreviation fs:=(nat->term).
Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation cp:=ArithmeticStampCopyProgram.copied.
Definition tables (p:fs):=model (p 0) (p 2) (Succ(p 3)) (p 4) (Succ(p 5)) (p 1).
Definition seen (p:fs):=fact (p 1) (p 0).
Definition proxy_at (p s:fs):=cp (p 1) (p 0) (s 10) Zero (s 11) (s 17) (s 13).
Definition actual_copy (p s:fs):=cp (p 4) (p 5) (s 10) Zero (s 11) (s 17) (s 13).
Definition beta_op (p s:fs):=raw (p 2) (Succ(p 3)) Substitute [Zero;s 8;s 11;s 12].
Definition first (p:fs) k (s:fs):=seen p (s 0) (s 1) (s 3) (function k s) (function_label k s).
Definition second (p:fs) k (s:fs):=seen p (depth k s) (s 2) (s 4) (s 8) (s 10).
Definition parent (p:fs) k (s:fs):=seen p (s 0) (source k s) (old k s) (dest k s) (label k s).
Definition children (p:fs) k (s:fs):=match k with Leaf _=>Eq Zero Zero|Beta=>And (first p k s) (And (second p k s) (proxy_at p s))|_=>And (first p k s) (second p k s) end.
Definition external_at (p:fs) k (s:fs):=match k with Beta=>beta_op p s|_=>Eq Zero Zero end.
Definition proxy_row G p s (M:derives G (tables p)) (H:derives G (actual_copy p s)) (B:derives G (Le (copied s) (p 0))):derives G (proxy_at p s).
Proof.
 eapply inside;[exact M|exact B|apply or_left].
 eapply (ArithmeticRelativeHornConstruction.select_rule 0 [proxy] proxy);[reflexivity|].
 pose (a:=fun i=>nth i [s 10;Zero;s 11;s 17;s 13] Zero).
 eapply (ArithmeticRelativeHornConstruction.rule_instance _ _ _ _ _ _ _ a);[|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|].
 - intros [|[|[|[|[|i]]]]] N;try(cbn in N;lia).
   all:eapply transitive;[|exact B];first [exact (ArithmeticCallBounds.call_field G Context [s 10;Zero;s 11;s 17;s 13] 0)|exact (ArithmeticCallBounds.call_field G Context [s 10;Zero;s 11;s 17;s 13] 1)|exact (ArithmeticCallBounds.call_field G Context [s 10;Zero;s 11;s 17;s 13] 2)|exact (ArithmeticCallBounds.call_field G Context [s 10;Zero;s 11;s 17;s 13] 3)|exact (ArithmeticCallBounds.call_field G Context [s 10;Zero;s 11;s 17;s 13] 4)].
 - change (derives G (And (inst (copied s) (predicate (p 4) (Succ(p 5)))) (Eq Zero Zero)));rewrite predicate_inst;apply and_intro;[exact H|apply eq_reflexivity].
Defined.
Local Ltac gather H:=first [exact H|exact (and_left _ _ _ H)|let q:=constr:(and_right _ _ _ H) in gather q].
Definition rec_args G p k s (D:derives G (children p k s)):derives G (values (predicate (p 1) (Succ(p 0))) (map (subst_term (assign (arity k) s)) (recursive (clause k)))).
Proof.
 destruct k as [v|v|v|];[destruct v;apply eq_reflexivity| | |].
 1-2: destruct v;match type of D with derives _ (children _ ?k _)=>change (derives G (And (inst (lhs k s) (predicate (p 1) (Succ(p 0)))) (And (inst (rhs k s) (predicate (p 1) (Succ(p 0)))) (Eq Zero Zero)))) end;rewrite !predicate_inst;repeat first [apply eq_reflexivity|gather D|apply and_intro].
 change (derives G (And (inst (lhs Beta s) (predicate (p 1) (Succ(p 0)))) (And (inst (rhs Beta s) (predicate (p 1) (Succ(p 0)))) (And (inst (copied s) (predicate (p 1) (Succ(p 0)))) (Eq Zero Zero)))));rewrite !predicate_inst;repeat first [apply eq_reflexivity|gather D|apply and_intro].
Defined.
Definition ext_args G p k s (D:derives G (external_at p k s)):derives G (values (predicate (p 2) (Succ(p 3))) (map (subst_term (assign (arity k) s)) (external (clause k)))).
Proof. destruct k as [[]|[]|[]|];try apply eq_reflexivity. change (derives G (And (inst (operation s) (predicate (p 2) (Succ(p 3)))) (Eq Zero Zero)));rewrite predicate_inst;apply and_intro;[exact D|apply eq_reflexivity]. Defined.
Theorem install G p k s (M:derives G (tables p)) (F:forall i,i<arity k->derives G (Le (s i) (p 0))) (B:derives G (Le (head k s) (p 0))) (D:derives G (children p k s)) (E:derives G (external_at p k s)):derives G (parent p k s).
Proof. eapply inside;[exact M|exact B|apply or_right]. eapply (ArithmeticRelativeHornConstruction.select_rule (number k) program (clause k));[destruct k as [[]|[]|[]|];reflexivity|].
 eapply (ArithmeticRelativeHornConstruction.rule_instance _ _ _ _ _ _ _ s);[exact F|destruct k as [[]|[]|[]|];apply eq_reflexivity|destruct k as [[]|[]|[]|];apply eq_reflexivity|exact (rec_args _ _ _ _ D)|exact (ext_args _ _ _ _ E)].
Qed.
End ArithmeticLiftedPassConstructors.
Print Assumptions ArithmeticLiftedPassConstructors.install.
