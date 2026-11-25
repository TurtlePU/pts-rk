(** Reassemble an application whose observed function is neutral. The argument
    quotes to itself, and the codomain readback supplies its actual two witnesses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticSourceModelWitnesses ArithmeticTypedSourcePackets ArithmeticFactTransport ArithmeticTypingLocalConstructors ArithmeticFusedZeroApplication ArithmeticNormalConstructors ArithmeticBinaryConstructors ArithmeticNormalCallBounds
 ArithmeticNeutralClassifierReadback ArithmeticSourceTypedEndpoint ArithmeticFusedDomainQuotation ArithmeticPolynomialWorkerScope ArithmeticQuoteOutputSyntax ArithmeticArgumentPruning ArithmeticTermTowerBounds
 ArithmeticFusedZeroBinderPrice ArithmeticFusedZeroSelection ArithmeticCallSyntax ArithmeticCallBounds ArithmeticFormulaActions.
Module ArithmeticNeutralApplicationTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term.
Definition act f (p:nat->term) i:=rn f (p i).
Local Abbreviation nrm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation app:=(binary TApp).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation ty:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation aux:=ArithmeticNormalizedProgram.query.
Local Abbreviation both:=ArithmeticNormalCallBounds.both_head.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation receipt Q n a b z:=(ArithmeticNeutralClassifierReadback.receipt (syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q) n a b z).
Local Abbreviation raw Q op xs:=(fact (syntax_table Q)(Succ(syntax_bound Q)) op xs).
Local Opaque iterate.
Definition cost n D t z:=sum [aux ty [n;D;t;z];both n t].
Lemma cost_sub n D t z f:subst_term f (cost n D t z)=cost (subst_term f n)(subst_term f D)(subst_term f t)(subst_term f z).
Proof. unfold cost,sum,aux;cbn [fold_right subst_term];rewrite !ArithmeticCallSyntax.invoke_subst,ArithmeticNormalCallBounds.both_subst;reflexivity. Qed.
Lemma cost_height:height (cost (Var 0)(Var 1)(Var 2)(Var 3))<=256. Proof. vm_compute;lia. Qed.
Definition size G L n D t z (N:derives G (Le n L))(B:derives G (Le D L))(T:derives G (Le t L))(Z:derives G (Le z L)):derives G (Le (cost n D t z)(iterate 256 L)).
Proof. assert (all:forall i,derives G (Le (nth i [n;D;t;z] Zero) L)) by (intros [|[|[|[|i]]]];cbn [nth];try assumption;destruct i;apply zero).
 pose proof (expression_bound (cost (Var 0)(Var 1)(Var 2)(Var 3)) G _ L all) as h;rewrite cost_sub in h;eapply transitive;[exact h|apply height_monotone;exact cost_height]. Qed.
Definition conclusion Q p:=typed Q (p 0)(p 1)(app (p 2)(p 3))(p 4)(p 8).
Lemma conclusion_ren Q p f:rename_formula f (conclusion Q p)=conclusion (rename_parameters f Q)(act f p).
Proof. unfold conclusion;rewrite ArithmeticSourceTypedEndpoint.typed_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
(** n, context, function, argument, classifier, domain, codomain, and the
    two grades followed by their numeric values. *)
Definition children Q p:=And (typing Q (p 0)(p 1)(p 2)(pi (p 5)(p 6))) (And (nrm Q (p 0)(p 2))
 (And (typing Q (p 0)(p 1)(p 3)(p 5))(And (nrm Q (p 0)(p 3))
 (And (typing Q (p 0)(p 1)(p 5)(srt (p 7)))(And (typing Q (Succ(p 0))(ext(p 1)(p 5))(p 6)(srt(p 8)))
 (And (typing Q (p 0)(p 1)(p 4)(srt(p 8)))(And (nrm Q (p 0)(p 4))
 (And (raw Q Natural [p 7;p 9])(And (raw Q Natural [p 8;p 10])(Not (lambda (p 2)))))))))))).
Lemma children_ren Q p f:rename_formula f (children Q p)=children (rename_parameters f Q)(act f p).
Proof. unfold children,Not;cbn [rename_formula];rewrite !typing_rename,!ArithmeticHereditaryNormalSyntax.normal_rename,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename,!fact_rename,lambda_rename;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let o:=constr:(and_right _ _ _ H) in get o].
Definition at_read G Q p du dc s (M:derives G (conditions Q))(H:derives G (children Q p))
 (A:derives G (read Q (p 0)(p 3) du (p 3)))(S:derives G (raw Q Substitute [Zero;p 3;p 6;s]))
 (C:derives G (read Q (p 0) s dc (p 4)))(sz:derives G (Le (cost (p 0)(p 1)(app (p 2)(p 3))(p 4))(normal_bound Q))):derives G (conclusion Q p).
Proof.
 pose proof (normal_model G Q M) as m.
 assert (both0:derives G (Le (both (p 0)(app(p 2)(p 3)))(normal_bound Q))) by (eapply transitive;[|exact sz];unfold cost;ArithmeticFusedZeroSelection.pick).
 apply and_intro.
 - eapply (ArithmeticTypingLocalConstructors.application G _ _ _ _ (p 0)(p 1)(p 2)(p 3)(p 5)(p 6)(p 4) du (p 3)(p 7)(p 9)(p 8)(p 10) dc s);
    first [exact m|exact (original_model G Q M)|get H|exact A|exact S|exact C|eapply transitive;[|exact sz];unfold cost;ArithmeticFusedZeroSelection.pick].
 - apply and_intro;[|apply and_intro;get H].
   eapply ArithmeticNormalConstructors.atomic;[exact m| |eapply transitive;[exact (ArithmeticNormalCallBounds.kind_bound _ true _ _)|exact both0]].
   eapply (ArithmeticNormalConstructors.node _ ArithmeticBinaryConstructors.AppNode);[exact m|eapply ArithmeticFusedZeroApplication.normal_nonlambda;[exact M|get H|get H]|get H|eapply transitive;[exact (ArithmeticNormalCallBounds.kind_bound _ false _ _)|exact both0]].
Qed.
Local Ltac take m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Lemma size_ren Q p f:rename_formula f (Le (cost (p 0)(p 1)(app (p 2)(p 3))(p 4))(normal_bound Q))=Le (cost (rn f (p 0))(rn f (p 1))(app (rn f (p 2))(rn f (p 3)))(rn f (p 4)))(normal_bound (rename_parameters f Q)).
Proof. unfold cost,sum,aux;cbn [rename_formula fold_right rename_term];rewrite !ArithmeticCallSyntax.invoke_rename,ArithmeticNormalCallBounds.both_rename;cbn [map];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition with_quote G Q p du (M:derives G (conditions Q))(H:derives G (children Q p))(A:derives G (read Q (p 0)(p 3) du (p 3)))
 (S:derives G (receipt Q (p 0)(p 3)(p 6)(p 4)))(sz:derives G (Le (cost (p 0)(p 1)(app (p 2)(p 3))(p 4))(normal_bound Q))):derives G (conclusion Q p).
Proof.
 eapply ArithmeticNeutralClassifierReadback.open_receipt;[exact S|];intros J f s dc m sub path;rewrite conclusion_ren.
 eapply (at_read J (rename_parameters f Q)(act f p)(rn f du) dc s);[take m M conditions_rename|take m H children_ren|take m A ArithmeticTypedSourcePackets.read_rename|exact sub|exact path|take m sz size_ren].
Qed.
Theorem application G Q L p (M:derives G (conditions Q))(H:derives G (children Q p))(S:derives G (receipt Q (p 0)(p 3)(p 6)(p 4)))
 (BS:derives G (Le (iterate 256 L)(syntax_bound Q))) (BN:derives G (Le (iterate 256 L)(normal_bound Q)))
 (N:derives G (Le (p 0) L))(D:derives G (Le (p 1) L))(T:derives G (Le (app (p 2)(p 3)) L))(Z:derives G (Le (p 4) L)):derives G (conclusion Q p).
Proof.
 pose proof (transitive _ _ _ _ (size G L _ _ _ _ N D T Z) BN) as sz.
 assert (cs:derives G (Le (ArithmeticPolynomialWorkerScope.capacity L) (syntax_bound Q))) by (eapply transitive;[apply (ArithmeticFusedZeroBinderPrice.one _ 83 ArithmeticPolynomialWorkerScope.capacity_subst ArithmeticSourceTypedEndpoint.scope_height),reflexive|eapply transitive;[apply (height_monotone 83 256);lia|exact BS]]).
 assert (cq:derives G (Le (ArithmeticFusedDomainQuotation.capacity L) (normal_bound Q))) by (eapply transitive;[apply (ArithmeticFusedZeroBinderPrice.one _ 107 ArithmeticSourceTypedEndpoint.quote_sub ArithmeticSourceTypedEndpoint.quote_height),reflexive|eapply transitive;[apply (height_monotone 107 256);lia|exact BN]]).
 assert (a:derives G (Le (p 3) L)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact T]).
 eapply ex_elim;[exact (ArithmeticFusedDomainQuotation.quote G Q L (p 0)(p 3) M cs cq N a ltac:(get H))|].
 match goal with |-derives (?U::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G U);pose proof (and_right _ _ _ (and_right _ _ _ (here K U))) as read0 end.
 unfold shift_formula;rewrite conclusion_ren.
 eapply (with_quote _ (rename_parameters Datatypes.S Q)(act Datatypes.S p)(Var 0));[take m M conditions_rename|take m H children_ren|exact read0|take m S ArithmeticNeutralClassifierReadback.receipt_ren|take m sz size_ren].
Qed.
End ArithmeticNeutralApplicationTyping.
Print Assumptions ArithmeticNeutralApplicationTyping.application.
