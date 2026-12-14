From Stdlib Require Import List Lia Arith.Compare_dec.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationDepth Require Margin.
From ManuscriptArithmeticPass Require Workspace DegreeProgram RawViews.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticHornInstanceSyntax ArithmeticCallSyntax
 ArithmeticTreeDeductions ArithmeticPairDeductions ArithmeticCallBounds ArithmeticArgumentPruning ArithmeticAdditionOrder
 ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation U:=(unary TSort).
Definition choose (right:bool)(l r:term):=if right then r else l.
Definition product right (a:env) i:=nth i[a 0;a 1;a 2;a 3;choose right(a 4)(a 5);choose right(a 6)(a 7);
 a 8;a 9;a 10;a 11;a 12;a 13]Zero.
Local Ltac open_rule k rule h:=unfold RuleGraph.guard in h;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules
 rule make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas]in h;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in h.
Local Ltac pull h:=first[exact h|exact(and_left _ _ _ h)|let h':=constr:(and_right _ _ _ h)in pull h'].
Lemma guards G W R right a (old:derives G(RuleGraph.guard W R RuleGraph.product_eq a)):
 derives G(RuleGraph.guard W R RuleGraph.product(product right a)).
Proof.
 open_rule RuleGraph.product_eq ArithmeticCheckerRules.rule_product_equality old.
 unfold RuleGraph.guard;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_product
 make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas].
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst.
 destruct right;repeat first[solve[pull old]|apply eq_reflexivity|apply and_intro].
Qed.
Lemma small G W R (a:env)(old:derives G(RuleGraph.guard W R RuleGraph.product a)):
 forall i,i<12->le G(a i)W.
Proof.
 open_rule RuleGraph.product ArithmeticCheckerRules.rule_product old.
 assert(d:derives G(row W R Natural[a 0;a 2]))by(pull old).
 assert(ctx:derives G(row W R Context[a 2;a 1]))by(pull old).
 assert(sc:derives G(row W R Scope[a 2;a 4]))by(pull old).
 assert(body:derives G(row W R Scope[Succ(a 2);a 5]))by(pull old).
 assert(l:derives G(row W R Natural[a 6;a 8]))by(pull old).
 assert(r:derives G(row W R Natural[a 7;a 9]))by(pull old).
 assert(next:derives G(row W R Natural[a 3;Succ(a 2)]))by(pull old).
 assert(mx:derives G(row W R Natural[a 11;a 10]))by(pull old).
 intros i bound;do 12(destruct i as [|i];[multimatch goal with H:derives _ (fact _ _ _ _) |- _ =>
 first[exact(Workspace.field _ _ _ _ _ 0 H)|exact(Workspace.field _ _ _ _ _ 1 H)]end|]);lia.
Qed.
Lemma fit G W R right a (old:derives G(RuleGraph.guard W R RuleGraph.product_eq a)):
 Workspace.small G(product right a)W.
Proof. intro i;destruct(lt_dec i 12)as [yes|no];[exact(small _ _ _ _ (guards _ _ _ right _ old) i yes)|].
 unfold product;rewrite nth_overflow;[apply zero|cbn;lia]. Qed.
Lemma sort_number G W R n i z Z (raw:derives G(model W R(Succ W)))(scope:derives G(row W R Scope[n;z]))
 (shape:derives G(Eq(U i)z))
 (use:forall J f,mv G J f->forall x,derives J(row(rename_term f W)(rename_term f R)Natural[rename_term f i;x])->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(sc:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity G n)(ArithmeticEquality.symmetry _ _ _ shape)scope).
 eapply(RawViews.open_scope _ _ _ _ _ _ raw sc);intros J f mf k x y eq0 facts.
 rewrite ArithmeticArgumentPruning.unary_rename in eq0.
 destruct k;try solve[apply false_elim;eapply(ArithmeticTreeDeductions.unary_distinct _ _ TSort);[|exact eq0];discriminate].
 apply(use J f mf y). exact(two_equal _ _ _ _ _ _ _ _ (ArithmeticTreeDeductions.unary_injective _ _ _ _ eq0)(eq_reflexivity _ _)facts).
Qed.
Lemma body_scope G W R a (guard:derives G(RuleGraph.guard W R RuleGraph.product a)):
 derives G(row W R Scope[Succ(a 2);a 5]).
Proof. open_rule RuleGraph.product ArithmeticCheckerRules.rule_product guard;pull guard. Qed.
Lemma margin G p q : le G(Succ(Succ p))(codes[p;q]).
Proof.
 eapply transitive;[|exact(Margin.list_margin G[p;q]0 p eq_refl)].
 eapply left_equality with(s:=Add(numeral 2)p).
 - eapply ArithmeticEquality.transitivity;[apply ArithmeticAdditionOrder.commutative|].
   eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|].
   apply ArithmeticEquality.successor;eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|].
   apply ArithmeticEquality.successor,arithmetic,addition_zero.
 - apply ArithmeticAdditionOrder.left_monotone,ArithmeticTreeDeductions.numeral_order;lia.
Qed.
Lemma last G j r ps : le G(Succ(codes ps))(pair_term j(pair_term r(codes ps))).
Proof.
 eapply transitive;[apply ArithmeticPairDeductions.right_bound|].
 apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound.
Qed.
