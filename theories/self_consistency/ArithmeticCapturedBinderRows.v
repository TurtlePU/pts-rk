(** Simultaneously project the standard one-variable substitution and its
    observed ReadN on a product or lambda, at every substitution cutoff. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticSubstitutionBinaryConstructors ArithmeticSubstitutionNodeView
 ArithmeticCapturedBinderRead ArithmeticCapturedBetaEndpoint ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticDomainSyntax ArithmeticCallBounds ArithmeticPairDeductions.
Module ArithmeticCapturedBinderRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation node:=ArithmeticCapturedBinderRead.node.
Local Abbreviation binder:=ArithmeticCapturedBinderRead.binder.
Local Abbreviation script:=ArithmeticCapturedBinderRead.script.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation fact0 Q op xs:=(fact (syntax_table Q)(Succ(syntax_bound Q)) op xs).
Local Abbreviation shift Q a b:=(fact0 Q Shift [Zero;a;b]).
Definition row Q n k a b x h z:=And (fact0 Q Substitute [k;a;b;x])(read Q n x h z).
Lemma row_ren Q n k a b x h z f:rename_formula f (row Q n k a b x h z)=row (rename_parameters f Q)(rn f n)(rn f k)(rn f a)(rn f b)(rn f x)(rn f h)(rn f z).
Proof. unfold row;cbn [rename_formula];rewrite fact_rename,ArithmeticTypedSourcePackets.read_rename;reflexivity. Qed.
Definition scripts G lam h dh dk (E:derives G (Eq h (script lam dh dk))):derives G (And (Le (Succ dh) h)(Le (Succ dk) h)).
Proof.
 apply and_intro;eapply right_equality;[apply symmetry;exact E| |apply symmetry;exact E|];destruct lam.
 - apply ArithmeticBinaryConstructors.first_bound.
 - eapply transitive;[apply ArithmeticBinaryConstructors.first_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
 - apply ArithmeticBinaryConstructors.second_bound.
 - eapply transitive;[apply ArithmeticBinaryConstructors.second_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Qed.
Definition exposed G Q lam n k a A B x h z X:=forall J g lift ar br dh dk U V,move G J g->
 derives J (Eq (rn g x)(binder lam ar br))->derives J (Eq (rn g z)(binder lam U V))->derives J (Eq (rn g h)(script lam dh dk))->
 derives J (shift (rename_parameters g Q)(rn g a) lift)->
 derives J (row (rename_parameters g Q)(rn g n)(rn g k)(rn g a)(rn g A) ar dh U)->
 derives J (row (rename_parameters g Q)(Succ(rn g n))(Succ(rn g k)) lift (rn g B) br dk V)->derives J (rename_formula g X).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition at_raw G Q lam n k a A B x h z lift ar br X (M:derives G (conditions Q))(E:derives G (Eq x (binder lam ar br)))(R:derives G (read Q n x h z))
 (S:derives G (shift Q a lift))(L:derives G (fact0 Q Substitute [k;a;A;ar]))(C:derives G (fact0 Q Substitute [Succ k;lift;B;br]))
 (use:exposed G Q lam n k a A B x h z X):derives G X.
Proof.
 assert (rd:derives G (read Q n (binder lam ar br) h z)) by (eapply ArithmeticFactTransport.transport;[|exact R];eqs).
 eapply (ArithmeticCapturedBinderRead.observe G Q lam n ar br h z X M rd).
 intros J g dh dk U V m tz th Ra Rb;eapply (use J g (rn g lift)(rn g ar)(rn g br) dh dk U V m).
 - pose proof (m _ E) as e;cbn [rename_formula] in e;unfold binder in e;rewrite ArithmeticBinaryConstructors.binary_rename in e;exact e.
 - exact tz.
 - exact th.
 - pose proof (m _ S) as s;rewrite fact_rename in s;exact s.
 - apply and_intro;[pose proof (m _ L) as l;rewrite fact_rename in l;exact l|exact Ra].
 - apply and_intro;[pose proof (m _ C) as c;rewrite fact_rename in c;exact c|exact Rb].
Qed.
Theorem project G Q lam n k a b A B x h z X (M:derives G (conditions Q))(E:derives G (Eq b (binder lam A B)))(R:derives G (row Q n k a b x h z))
 (use:exposed G Q lam n k a A B x h z X):derives G X.
Proof.
 assert (raw:derives G (fact0 Q Substitute [k;a;binder lam A B;x])) by (eapply ArithmeticFactTransport.transport;[|eapply and_left;exact R];eqs).
 pose proof (ArithmeticSubstitutionNodeView.node_view G (node lam) _ _ k a A B x (original_model _ _ M) raw) as init.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact init];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?U::?K) _=>pose (g:=fun i=>3+i);pose (m:=ArithmeticSourceModelWitnesses.under_block 3 G (syntax_bound Q) U);pose proof (here K U) as parts end.
 pose (q0:=rename_parameters g Q);pose proof (and_right _ _ _ R) as normal.
 eapply (at_raw _ q0 lam (rn g n)(rn g k)(rn g a)(rn g A)(rn g B)(rn g x)(rn g h)(rn g z)(Var 0)(Var 2)(Var 1));[pose proof (m _ M) as mq;rewrite conditions_rename in mq;exact mq|get parts|pose proof (m _ normal) as rd;rewrite ArithmeticTypedSourcePackets.read_rename in rd;exact rd| |get parts| |].
 - pose proof (and_left _ _ _ (and_right _ _ _ parts)) as l;destruct lam;exact l.
 - pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ parts))) as c;destruct lam;exact c.
 - intros J f la ar br ha hb U V mf ex ez eh sl ra rb;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose (fg:=fun i=>f(g i));eapply (use J fg la ar br ha hb U V (join _ _ _ _ _ m mf)).
   all:repeat first [rewrite ArithmeticEquality.rename_term_comp in ex|rewrite ArithmeticEquality.rename_term_comp in ez|rewrite ArithmeticEquality.rename_term_comp in eh].
   + exact ex.
   + exact ez.
   + exact eh.
   + unfold q0 in sl;rewrite ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticEquality.rename_term_comp in sl;exact sl.
   + unfold q0 in ra;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in ra;exact ra.
   + unfold q0 in rb;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in rb;exact rb.
Qed.
End ArithmeticCapturedBinderRows.
Print Assumptions ArithmeticCapturedBinderRows.project.
