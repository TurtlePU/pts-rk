(** Install both fixed source charts at the authentic clock input. Scope,
    lexical provenance and the unary certificate refer to the same
    physical mark, before it is hidden in a history existential. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticInductionSyntax ArithmeticBoundedQuantifierBlocks ArithmeticFiniteSetActions ArithmeticFiniteSets ArithmeticBoundedClauseSyntax ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryTable
 ArithmeticFusedSelectedOperandQuery ArithmeticFusedSelectedQueryPolicy ArithmeticUniformSweepSite ArithmeticFusedSelectedLive
 ArithmeticFusedSelectedQueryStart ArithmeticSelectedStampWitness ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedOperandStart.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation book:=ArithmeticFusedSelectedQueryTable.book.
Local Abbreviation extra:=ArithmeticFusedSelectedOperandQuery.book. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation wire:=ArithmeticFusedSelectedQueryPolicy.wire. Local Abbreviation policy:=ArithmeticFusedSelectedQueryPolicy.gate.
Local Abbreviation stamp:=ArithmeticFusedSelectedLive.exact_stamp. Local Abbreviation active:=ArithmeticFusedSelectedQueryStart.active.
Local Abbreviation permit:=ArithmeticUniformSweepSite.allowed.
Definition put (p:fs) T j:=match j with 31=>T|_=>p j end.
Definition archive A X w (p:fs):=And(book X w(p 29))(And(extra X w(p 31))(And(Eq(p 30)(cap X w))A)).
Lemma archive_bounded A X w p (H:bounded A):bounded(archive A X w p).
Proof. unfold archive;repeat apply bounded_and;[apply ArithmeticFiniteSets.realizes_bounded,ArithmeticFusedSelectedQueryTable.predicate_bounded|
 apply ArithmeticFiniteSets.realizes_bounded,ArithmeticBoundedQuantifierBlocks.exists_bounded,ArithmeticFusedSelectedOperandQuery.matrix_bounded|constructor|exact H]. Qed.
Definition schema A X w p B:=policy(archive A X w p)p(archive_bounded A X w p B).
Theorem at_history G X w p q d n t l g h A result (BA:bounded A)(cert:derives G A)
 (B:derives G(book X w(p 29)))(lim:p 30=cap X w)(H:derives G(active p q d n t g))(E:derives G(stamp p d n t l g h))
 (go:forall J f tab (prev:=put(act f p)tab)(next:=wire prev),mv G J f->
  let X0:=ren f X in let w0:=act f w in let source:=archive(rename_formula f A)X0 w0 prev in
  let P:=schema(rename_formula f A)X0 w0 prev (ArithmeticInductionSyntax.rename_bounded A BA f) in
  derives J source->derives J(permit P next (act f q))->derives J(active next (act f q)(rn f d)(rn f n)(rn f t)(rn f g))->
  derives J(stamp next (rn f d)(rn f n)(rn f t)(rn f l)(rn f g)(rn f h))->derives J(rename_formula f result)):derives G result.
Proof.
 eapply ex_elim;[exact (ArithmeticFusedSelectedOperandQuery.fresh G X w)|].
 match goal with |-derives (?A0::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G A0);pose (target:=A0::J) end.
 pose (old:=put(act S p)(Var 0));pose (X0:=ren S X);pose (w0:=act S w).
 pose proof (m _ B) as b1;rewrite ArithmeticFusedSelectedQueryTable.book_ren in b1.
 assert (info:derives target (archive(rename_formula S A)X0 w0 old)).
 { apply and_intro;[exact b1|apply and_intro;[eapply and_right;apply here|apply and_intro;[unfold old,put,act,w0,X0;rewrite lim,ArithmeticFusedSelectedQueryTable.cap_ren;apply eq_reflexivity|exact (m _ cert)]]]. }
 eapply (go _ S (Var 0)m);[exact info|exact (ArithmeticFusedSelectedQueryPolicy.install _ _ old _ (act S q)info)| |].
 - pose proof (m _ H) as live;rewrite ArithmeticFusedSelectedQueryStart.active_ren in live;exact live.
 - pose proof (m _ E) as at0;rewrite ArithmeticFusedSelectedLive.exact_stamp_ren in at0;exact at0.
Qed.
End ArithmeticFusedSelectedOperandStart.
Print Assumptions ArithmeticFusedSelectedOperandStart.at_history.
