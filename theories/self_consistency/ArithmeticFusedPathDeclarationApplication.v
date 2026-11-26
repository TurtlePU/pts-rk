(** At any lexical cutoff, synchronize the actual application occurrence
    and its strict source premises with the two substituted operands and
    the observed ReadN branch. A firing branch inherits the bounds of the
    selected declaration. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationSpine ArithmeticNeutralSpineOrigin ArithmeticNeutralSpineLeaves
 ArithmeticFusedSymbolicRecursiveTyping ArithmeticTypingRowDescent ArithmeticCapturedApplicationSubstitution ArithmeticCapturedInnerReadCases
 ArithmeticCapturedBetaEndpoint ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticCapturedBinderRows ArithmeticFusedSymbolicSiteSuccessor ArithmeticNormalHistoryTraversal.
Module ArithmeticFusedPathDeclarationApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation app:=(binary TApp). Local Abbreviation src:=ArithmeticFusedSymbolicRecursiveTyping.source. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation sub Q k u t x:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;t;x]).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation fields:=ArithmeticFusedPathDeclarationApplicationSource.fields. Local Abbreviation ret:=ArithmeticCapturedInnerReadCases.result.
Local Abbreviation slots:=ArithmeticFusedPathDeclarationSpine.slots. Local Abbreviation basis:=ArithmeticNeutralSpineLeaves.basis.
Local Abbreviation credit:=ArithmeticFusedPathDeclarationSpine.credit.
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition raised G Q Z n C k u r J g (move:mv G J g)(b:basis G Q Z(slots n C k u r)):
 basis J (rename_parameters g Q)(rename_parameters g Z)(slots(rn g n)(rn g C)(rn g k)(rn g u)(rn g r)).
Proof. intros K l name V m num typ;exact (ArithmeticNeutralSpineOrigin.raise G Q Z(slots n C k u r)J g move b K l name V m num typ). Qed.
Definition offer G Q Z clock n C k u r T f a raw h z X:=forall J g j U B c cv d dv x hc ha fr ar kind v,mv G J g->
 derives J(Eq(rn g clock)(Succ j))->
 derives J(fields(rename_parameters g Q)j(Succ(rn g n))(rn g C)(rn g f)(rn g a)(rn g T)U B c cv d dv x hc ha)->
 derives J(Eq(rn g raw)(app fr ar))->derives J(sub(rename_parameters g Q)(rn g k)(rn g u)(rn g f)fr)->
 derives J(sub(rename_parameters g Q)(rn g k)(rn g u)(rn g a)ar)->
 derives J(ret kind(rename_parameters g Q)(rn g n)fr ar(rn g h)(rn g z)v)->
 derives J(credit kind(rename_parameters g Z)(rn g r)(rn g n)(rn g C)(rn g T)cv dv)->derives J(rename_formula g X).
Definition observed G Q Z clock j n C k u r t T f a raw h z U B c cv d dv x hc ha fr ar X
 (mq:derives G(conditions Q))(mz:derives G(conditions Z))(i:derives G(inc Q Z))(b:basis G Q Z(slots n C k u r))
 (clk:derives G(Eq clock(Succ j)))(old:derives G(src Q(Succ j)(Succ n)C t T))(eq:derives G(Eq t(app f a)))
 (source:derives G(fields Q j(Succ n)C f a T U B c cv d dv x hc ha))(raw0:derives G(Eq raw(app fr ar)))
 (ff:derives G(sub Q k u f fr))(aa:derives G(sub Q k u a ar))(rd:derives G(read Q n raw h z))
 (use:offer G Q Z clock n C k u r T f a raw h z X):derives G X.
Proof.
 assert (actual:derives G(read Q n(app fr ar)h z))by(eapply ArithmeticFactTransport.transport;[|exact rd];eqs).
 eapply ArithmeticCapturedInnerReadCases.trace;[exact mq|exact actual|]. intros J g kind v move path.
 pose proof(move _ old)as oo;rewrite ArithmeticFusedSymbolicRecursiveTyping.source_ren in oo.
 pose proof(move _ source)as ss;rewrite ArithmeticFusedPathDeclarationApplicationSource.fields_ren in ss.
 pose proof(move _ eq)as ee;cbn [rename_formula] in ee;rewrite ArithmeticBinaryConstructors.binary_rename in ee.
 pose proof(move _ raw0)as rr;cbn [rename_formula] in rr;rewrite ArithmeticBinaryConstructors.binary_rename in rr.
 pose proof(move _ ff)as fs;rewrite fact_rename in fs. pose proof(move _ aa)as as0;rewrite fact_rename in as0.
 pose proof(move _ mq)as mm;rewrite conditions_rename in mm. pose proof(move _ mz)as mmz;rewrite conditions_rename in mmz.
 pose proof(move _ i)as ii;rewrite ArithmeticTypedSourceTransfer.includes_rename in ii.
 eapply (use J g(rn g j)(rn g U)(rn g B)(rn g c)(rn g cv)(rn g d)(rn g dv)(rn g x)(rn g hc)(rn g ha)(rn g fr)(rn g ar)kind v move).
 - exact (move _ clk).
 - exact ss.
 - exact rr.
 - exact fs.
 - exact as0.
 - exact path.
 - eapply ArithmeticFusedPathDeclarationSpine.at_read;[exact mm|exact mmz|exact ii|exact (raised _ _ _ _ _ _ _ _ _ _ move b)|exact oo|exact ee|exact ss|exact fs|exact path].
Qed.
Local Ltac compose_facts:=repeat first [rewrite ArithmeticCapturedBetaEndpoint.model_comp in *|rewrite ArithmeticEquality.rename_term_comp in *].
Definition carry G Q Z clock n C k u r T f a raw h z X J g (move:mv G J g)(use:offer G Q Z clock n C k u r T f a raw h z X):
 offer J(rename_parameters g Q)(rename_parameters g Z)(rn g clock)(rn g n)(rn g C)(rn g k)(rn g u)(rn g r)(rn g T)(rn g f)(rn g a)(rn g raw)(rn g h)(rn g z)(rename_formula g X).
Proof. intros K l j U B c cv d dv x hc ha fr ar kind v m stamp ss rr fs as0 path hierarchy.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;compose_facts.
 exact (use K(fun i=>l(g i))j U B c cv d dv x hc ha fr ar kind v(join _ _ _ _ _ move m)stamp ss rr fs as0 path hierarchy). Qed.
Definition descend G Q Z clock j n C k u r t T f a raw h z X
 (mq:derives G(conditions Q))(mz:derives G(conditions Z))(i:derives G(inc Q Z))(b:basis G Q Z(slots n C k u r))
 (fit:derives G(Le(Succ j)(low Q)))(clk:derives G(Eq clock(Succ j)))(old:derives G(src Q(Succ j)(Succ n)C t T))
 (eq:derives G(Eq t(app f a)))(op:derives G(row Q n k u t raw h z))(use:offer G Q Z clock n C k u r T f a raw h z X):derives G X.
Proof.
 eapply ArithmeticFusedPathDeclarationApplicationSource.descend;[exact mq|exact fit|exact old|exact eq|].
 intros J g U B c cv d dv x hc ha move ss. pose proof(move _ mq)as mm;rewrite conditions_rename in mm.
 pose proof(move _ eq)as ee;cbn [rename_formula] in ee;rewrite ArithmeticBinaryConstructors.binary_rename in ee.
 pose proof(move _ op)as oo;rewrite ArithmeticCapturedBinderRows.row_ren in oo.
 eapply ArithmeticCapturedApplicationSubstitution.project;[exact mm|exact ee|exact(and_left _ _ _ oo)|]. intros K l fr ar m raw0 ff aa.
 pose(fg:=fun i=>l(g i)). pose(mv0:=join _ _ _ _ _ move m). rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(m _ ss)as source;rewrite ArithmeticFusedPathDeclarationApplicationSource.fields_ren in source;cbn [rename_term] in source.
 pose proof(mv0 _ old)as ty;rewrite ArithmeticFusedSymbolicRecursiveTyping.source_ren in ty.
 pose proof(mv0 _ eq)as e0;cbn [rename_formula] in e0;rewrite ArithmeticBinaryConstructors.binary_rename in e0.
 pose proof(mv0 _ mq)as m1;rewrite conditions_rename in m1. pose proof(mv0 _ mz)as m2;rewrite conditions_rename in m2.
 pose proof(mv0 _ i)as ii;rewrite ArithmeticTypedSourceTransfer.includes_rename in ii.
 pose proof(mv0 _ op)as row0;rewrite ArithmeticCapturedBinderRows.row_ren in row0.
 change (derives K(sub(rename_parameters l(rename_parameters g Q))(rn l(rn g k))(rn l(rn g u))(rn l(rn g f))fr))in ff.
 change (derives K(sub(rename_parameters l(rename_parameters g Q))(rn l(rn g k))(rn l(rn g u))(rn l(rn g a))ar))in aa.
 compose_facts.
 eapply observed;[exact m1|exact m2|exact ii|exact (raised _ _ _ _ _ _ _ _ _ _ mv0 b)|exact (mv0 _ clk)|exact ty|exact e0|exact source|exact raw0|exact ff|exact aa|exact(and_right _ _ _ row0)|].
 exact (carry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv0 use).
Qed.
Theorem at_site G Q Z clock n C k u r t T f a raw h z X
 (mq:derives G(conditions Q))(mz:derives G(conditions Z))(i:derives G(inc Q Z))(b:basis G Q Z(slots n C k u r))
 (fit:derives G(Le clock(low Q)))(old:derives G(src Q clock(Succ n)C t T))(eq:derives G(Eq t(app f a)))
 (op:derives G(row Q n k u t raw h z))(use:offer G Q Z clock n C k u r T f a raw h z X):derives G X.
Proof.
 eapply or_elim;[exact (ArithmeticNormalHistoryTraversal.split G clock)| |].
 - apply false_elim;eapply ArithmeticFusedSymbolicRecursiveTyping.empty;eapply ArithmeticFusedSymbolicSiteSuccessor.clock;[apply here|apply under;exact old].
 - eapply ex_elim;[apply here|]. unfold shift_formula.
   match goal with |-derives (?H::?C) _=>pose(J:=H::C);assert (m:mv G J S) by (intros F d;apply under,renaming,under;exact d) end.
   assert (stamp:derives J(Eq(rn S clock)(Succ(Var 0)))) by (eapply and_right;apply here).
   pose proof(m _ mq)as mm;rewrite conditions_rename in mm. pose proof(m _ mz)as m1;rewrite conditions_rename in m1.
   pose proof(m _ i)as ii;rewrite ArithmeticTypedSourceTransfer.includes_rename in ii.
   pose proof(m _ eq)as ee;cbn [rename_formula] in ee;rewrite ArithmeticBinaryConstructors.binary_rename in ee.
   pose proof(m _ old)as oo;rewrite ArithmeticFusedSymbolicRecursiveTyping.source_ren in oo.
   pose proof(m _ op)as row0;rewrite ArithmeticCapturedBinderRows.row_ren in row0.
   eapply descend;[exact mm|exact m1|exact ii|exact(raised _ _ _ _ _ _ _ _ _ _ m b)|eapply left_equality;[exact stamp|exact(m _ fit)]|exact stamp|eapply ArithmeticFusedSymbolicSiteSuccessor.clock;[exact stamp|exact oo]|exact ee|exact row0|].
   exact (carry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m use).
Qed.
End ArithmeticFusedPathDeclarationApplication.
Print Assumptions ArithmeticFusedPathDeclarationApplication.at_site.
