(** Reduce each generated binder to its proper child typing judgments inside
    the actual projected source and destination contexts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticParallelPassBounds ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticCapturedLowerEntry ArithmeticCapturedGeneratedHeads ArithmeticCapturedBinderRead ArithmeticCapturedBinderRows
 ArithmeticCapturedPairedBinders ArithmeticCapturedBinderSources ArithmeticCapturedLambdaTyping ArithmeticCapturedProductTyping ArithmeticCapturedBetaEndpoint ArithmeticTypedSourceTransfer.
Module ArithmeticCapturedBinderCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation limits:=ArithmeticCapturedGeneratedHeads.resources.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation read:=ArithmeticCapturedBinderRows.row.
Local Abbreviation product_fields:=ArithmeticCapturedBinderSources.product_fields.
Local Abbreviation lambda_fields:=ArithmeticCapturedBinderSources.lambda_fields.
Local Abbreviation fr:=ArithmeticCapturedPairedBinders.fields.
Local Abbreviation pair:=ArithmeticCapturedPairedBinders.pair.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac near H:=first [get H|let a:=constr:(and_left _ _ _ H) in get a|let a:=constr:(and_right _ _ _ H) in near a].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Ltac carry m H law:=let c:=fresh in pose proof (m _ H) as c;rewrite law in c;exact c.
Definition product_children G Q Z s A B x h:=forall J f c cv a av b bv p,move G J f->
 derives J (product_fields (rename_parameters f Q)(Succ(rn f(s 0)))(xt(rn f(s 1))(rn f(s 3)))(rn f A)(rn f B)(rn f(s 4)) c cv a av b bv)->
 derives J (fr (rename_parameters f Q) false (rn f(s 0)) Zero (rn f(s 2))(rn f A)(rn f B)(rn f x)(rn f h)(rn f(s 5)) p)->
 derives J (And (ty (rename_parameters f Z)(rn f(s 0))(rn f(s 1))(p 5)(srt a))
 (ty (rename_parameters f Z)(Succ(rn f(s 0)))(xt(rn f(s 1))(p 5))(p 6)(srt b))).
Definition lambda_child G Q Z s A B x h y j:=forall J f C ca av cb bv p q,move G J f->
 derives J (lambda_fields (rename_parameters f Q)(Succ(rn f(s 0)))(xt(rn f(s 1))(rn f(s 3)))(rn f A)(rn f B)(rn f(s 4)) C (rn f(s 10)) ca av cb bv)->
 derives J (pair (rename_parameters f Q)(rn f(s 0)) Zero (rn f(s 2))(rn f A)(rn f B) C (rn f x)(rn f h)(rn f(s 5))(rn f y)(rn f j)(rn f(s 6)) p q)->
 derives J (ty (rename_parameters f Z)(Succ(rn f(s 0)))(xt(rn f(s 1))(p 5))(p 6)(q 6)).
Local Abbreviation node:=ArithmeticCapturedBinderRead.binder.
Definition initial G Q s b x h y j is_lambda A B (E:derives G (Eq b(node is_lambda A B)))(R:derives G (row Q s b x h y j)):
 derives G (And (ty Q (Succ(s 0))(xt(s 1)(s 3))(node is_lambda A B)(s 4))(nf Q (Succ(s 0))(node is_lambda A B))).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ R))) as t.
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact t]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact t]];eqs.
Qed.
Theorem product G Q Z v s b x h y j A B (M:derives G (conditions Z))(I:derives G (inc Q Z))(P:derives G (limits Q v s))(R:derives G (row Q s b x h y j))
 (E:derives G (Eq b(pi A B)))(child:product_children G Q Z s A B x h):derives G (ty Z (s 0)(s 1)(s 5)(s 6)).
Proof.
 pose proof (initial _ _ _ _ _ _ _ _ false A B E R) as head.
 eapply (ArithmeticCapturedBinderSources.product G Q (Succ(s 0))(xt(s 1)(s 3)) A B (s 4));[get P|get head|get head|].
 intros J f c cv a av g gv m source;pose proof (m _ R) as r0;rewrite ArithmeticCapturedLowerEntry.row_ren in r0.
 pose proof (m _ P) as p0;rewrite ArithmeticCapturedGeneratedHeads.resources_ren in p0.
 pose proof (m _ E) as e;cbn [rename_formula] in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 eapply (ArithmeticCapturedPairedBinders.one J (rename_parameters f Q) false (rn f(s 0)) Zero (rn f(s 2))(rn f b)(rn f A)(rn f B)(rn f x)(rn f h)(rn f(s 5)));[get p0|exact e|near r0|].
 intros K l p ml branch;rewrite ArithmeticDomainSyntax.rename_formula_comp,ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose (fl:=fun ii=>l(f ii));pose (mv:=join _ _ _ _ _ m ml).
 pose proof (ml _ source) as so;rewrite ArithmeticCapturedBinderSources.product_ren in so;cbn [rename_term] in so;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticEquality.rename_term_comp in so.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in branch.
 pose proof (child K fl (rn l c)(rn l cv)(rn l a)(rn l av)(rn l g)(rn l gv) p mv so branch) as done.
 eapply (ArithmeticCapturedProductTyping.on_pair K (rename_parameters fl Q)(rename_parameters fl Z)(rn fl v)(act fl s)(rn fl b)(rn fl x)(rn fl h)(rn fl y)(rn fl j)(rn fl A)(rn fl B)(rn l c)(rn l cv)(rn l a)(rn l av)(rn l g)(rn l gv) p);
 first [carry mv M conditions_rename|carry mv I ArithmeticTypedSourceTransfer.includes_rename|carry mv P ArithmeticCapturedGeneratedHeads.resources_ren|carry mv R ArithmeticCapturedLowerEntry.row_ren|get so|exact branch|get done].
Qed.
Theorem lambda G Q Z v s b x h y j A B (M:derives G (conditions Z))(I:derives G (inc Q Z))(P:derives G (limits Q v s))(R:derives G (row Q s b x h y j))
 (E:derives G (Eq b(lam A B)))(child:lambda_child G Q Z s A B x h y j):derives G (ty Z (s 0)(s 1)(s 5)(s 6)).
Proof.
 pose proof (initial _ _ _ _ _ _ _ _ true A B E R) as head.
 eapply (ArithmeticCapturedBinderSources.lambda G Q (Succ(s 0))(xt(s 1)(s 3)) A B (s 4)(s 9)(s 10));[get P|get head|get head|near R|near R|near R|].
 intros J f C ca av cb bv m source;pose proof (m _ R) as r0;rewrite ArithmeticCapturedLowerEntry.row_ren in r0.
 pose proof (m _ P) as p0;rewrite ArithmeticCapturedGeneratedHeads.resources_ren in p0.
 pose proof (m _ E) as e;cbn [rename_formula] in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 eapply (ArithmeticCapturedPairedBinders.project J (rename_parameters f Q)(rn f(s 0)) Zero (rn f(s 2))(rn f b)(rn f(s 4))(rn f A)(rn f B) C (rn f x)(rn f h)(rn f(s 5))(rn f y)(rn f j)(rn f(s 6)));[get p0|exact e|get source|near r0|near r0|].
 intros K l p q ml branch;rewrite ArithmeticDomainSyntax.rename_formula_comp,ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose (fl:=fun ii=>l(f ii));pose (mv:=join _ _ _ _ _ m ml).
 pose proof (ml _ source) as so;rewrite ArithmeticCapturedBinderSources.lambda_ren in so;cbn [rename_term] in so;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticEquality.rename_term_comp in so.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in branch.
 eapply (ArithmeticCapturedLambdaTyping.on_pair K (rename_parameters fl Q)(rename_parameters fl Z)(rn fl v)(act fl s)(rn fl b)(rn fl x)(rn fl h)(rn fl y)(rn fl j)(rn fl A)(rn fl B)(rn l C) p q).
 - carry mv M conditions_rename.
 - carry mv I ArithmeticTypedSourceTransfer.includes_rename.
 - carry mv P ArithmeticCapturedGeneratedHeads.resources_ren.
 - carry mv R ArithmeticCapturedLowerEntry.row_ren.
 - exact branch.
 - exact (child K fl (rn l C)(rn l ca)(rn l av)(rn l cb)(rn l bv) p q mv so branch).
Qed.
End ArithmeticCapturedBinderCases.
Print Assumptions ArithmeticCapturedBinderCases.product.
Print Assumptions ArithmeticCapturedBinderCases.lambda.
