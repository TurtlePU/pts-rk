(** Keep the grade codes, values and maximum of the physical source rule.
    Only scoped term fields and the destination context/depth change. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticHornInstanceSyntax ArithmeticCallSyntax ArithmeticModelCarrier.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFundedBinders Require Shape.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Definition depth k i n:=if Nat.ltb i(Shape.inner_start k) then n else Succ n.
Definition scopes G k W R n (a:env):=forall i,4<=i<=Shape.last_term k->derives G(row W R Scope[depth k i n;a i]).
Local Ltac unpack h:=unfold RuleGraph.guard in h;
 cbn [Shape.rule RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_product
 ArithmeticCheckerRules.rule_lambda ArithmeticCheckerRules.rule_product_equality ArithmeticCheckerRules.rule_lambda_equality
 make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas]in h;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in h;cbn [map subst_term]in h.
Local Ltac parts h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in parts r].
Theorem original G k W R a (guard:derives G(RuleGraph.guard W R(Shape.rule k)a)):
 (derives G(row W R Natural[a 0;a 2])*derives G(row W R Natural[a 3;Succ(a 2)])*scopes G k W R(a 2)a)%type.
Proof.
 destruct k;unpack guard;repeat split;try parts guard;intros i hi;cbn [Shape.last_term]in hi.
 all:do 9(try destruct i as [|i];try lia;try solve[parts guard]);lia.
Qed.
Theorem grades G k W R a (guard:derives G(RuleGraph.guard W R(Shape.rule k)a)):
 (derives G(row W R Natural[a(Shape.dom_grade k);a(S(Shape.fam_grade k))])*
 derives G(row W R Natural[a(Shape.fam_grade k);a(S(S(Shape.fam_grade k)))]))%type.
Proof. destruct k;unpack guard;split;parts guard. Qed.
Theorem install G k (a w im:env) m dm W R Q S
 (guard:derives G(RuleGraph.guard W R(Shape.rule k)a))
 (copy:forall op xs,derives G(row W R op xs)->derives G(row Q S op xs))
 (num:derives G(row Q S Natural[w 2;m]))(ctx:derives G(row Q S Context[m;w 3]))
 (succ:derives G(row Q S Natural[dm;Succ m]))(terms:scopes G k Q S m im):
 derives G(RuleGraph.guard Q S(Shape.rule k)(Shape.image_regs k a w m dm im)).
Proof.
 destruct k;unpack guard;unfold RuleGraph.guard;
 cbn [Shape.rule RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_product
 ArithmeticCheckerRules.rule_lambda ArithmeticCheckerRules.rule_product_equality ArithmeticCheckerRules.rule_lambda_equality
 make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas];
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst;cbn [map subst_term].
 all:repeat first[exact num|exact ctx|exact succ|solve[apply copy;parts guard]|
 exact(terms 4 ltac:(cbn;lia))|exact(terms 5 ltac:(cbn;lia))|exact(terms 6 ltac:(cbn;lia))|
 exact(terms 7 ltac:(cbn;lia))|exact(terms 8 ltac:(cbn;lia))|apply eq_reflexivity|apply and_intro].
Qed.
Theorem small G k a w im m dm W R b (guard:derives G(RuleGraph.guard W R(Shape.rule k)a))(room:derives G(Le W b))
 (d:derives G(Le(w 2)b))(cx:derives G(Le(w 3)b))(n:derives G(Le m b))(ds:derives G(Le dm b))
 (terms:forall i,4<=i<=Shape.last_term k->derives G(Le(im i)b)):Workspace.small G(Shape.image_regs k a w m dm im)b.
Proof.
 pose(fit:=fun op xs i (f:derives G(row W R op xs))=>transitive _ _ _ _(Workspace.field _ _ _ _ _ i f)room).
 destruct k;unpack guard;intro i.
 Local Ltac numeric fit row:=first[
 let h:=constr:(and_left _ _ _ row) in first[exact(fit _ _ 0 h)|exact(fit _ _ 1 h)]|
 let r:=constr:(and_right _ _ _ row) in numeric fit r].
 all:do 14(try destruct i as [|i];try solve[exact d|exact cx|exact n|exact ds|apply zero|
 exact(terms 4 ltac:(cbn;lia))|exact(terms 5 ltac:(cbn;lia))|exact(terms 6 ltac:(cbn;lia))|
 exact(terms 7 ltac:(cbn;lia))|exact(terms 8 ltac:(cbn;lia))|numeric fit guard]).
 all:destruct i;apply zero.
Qed.
Print Assumptions install.
Print Assumptions small.
