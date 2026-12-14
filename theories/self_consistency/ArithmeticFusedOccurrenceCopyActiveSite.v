(** Install the actual worker copy and both recursive endpoints in the
    descendant induction. The workspace keeps the fixed observer and
    replacement data separate from the source query chart. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction ArithmeticUniformStampObservers ArithmeticUniformSweepActions
 ArithmeticSelectedStampProgram ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource ArithmeticUniformContractumSupply
 ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyBetaEdge
 ArithmeticFusedOccurrenceCopyInduction ArithmeticFusedOccurrenceCopyActive ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyActiveSite.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test. Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size.
Local Definition sel (p:fs) n k t l g:=(ArithmeticSelectedStampProgram.selected(p 9)(guard p)n k t l g). Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation active:=ArithmeticFusedOccurrenceCopyActive.active. Local Abbreviation box:=ArithmeticFusedOccurrenceCopyActive.box.
Local Abbreviation obs:=ArithmeticFusedOccurrenceCopyInduction.observer. Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker. Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call. Local Abbreviation op:=ArithmeticRankedRedexProgram.Application. Local Abbreviation site:=ArithmeticUniformSweepSite.site.
Local Abbreviation observed:=ArithmeticFusedOccurrenceCopyDeep.observed. Local Abbreviation table:=ArithmeticFusedOccurrenceCopyBetaEdge.tables.
Definition slots (cb a:fs)i:=match i with 0|1|2|3=>cb i|S(S(S(S k)))=>a k end.
Definition settings w p cb a:=ArithmeticFusedOccurrenceCopyInduction.pack(4+w)p(slots cb a).
Definition insert G Q R w (p cb x:fs)n t l old label d g h arg mark price k
 (prior:derives G(row p d(Succ n)old label g h))(D:derives G(good Q p(Succ n)old label))
 (arg0:derives G(test R(settings w p cb x)k n arg mark price Zero))
 (choose:derives G(sel p(Succ n)k old label price))(C:derives G(moves cb k arg mark old label t l)):
 derives G(active Q R(4+w)(settings w p cb x)n t l).
Proof.
 pose (s:=fun z=>nth z [old;label;d;g;h;arg;mark;price;k] Zero);pose (e:=settings w p cb x).
 assert (E:forall i,obs(4+w)e i=p i) by (apply ArithmeticFusedOccurrenceCopyInduction.recover).
 eapply (ArithmeticFusedOccurrenceCopyActive.pack G Q R(4+w)e n t l s).
 unfold ArithmeticFusedOccurrenceCopyActive.body;rewrite (ArithmeticUniformSweepActions.row_ext _ p _ _ _ _ _ _ E),
 (ArithmeticFusedOccurrenceCopyTreeLive.good_ext _ _ p _ _ _ E).
 apply and_intro;[exact prior|apply and_intro;[exact D|apply and_intro;[exact arg0|apply and_intro;[|exact C]]]].
 unfold sel in *;unfold guard,ArithmeticUniformStampObservers.rank_size;repeat rewrite E;exact choose.
Defined.
Theorem at_firing G Q R A w x p q d v s r L C a h (S:site G(observed A Q)p q d(op v)s(r 9))
 (V:derives G(call(observed A Q)p d v s r))(F:frame G p v s d r L)(cp:derives G(cert(worker p s r d)C a h))
 (arg0:derives G(test R(settings w p(table p s r d C)x)Zero(s 1)(r 6)(r 7)(s 7)Zero)):
 derives G(active Q R(4+w)(settings w p(table p s r d C)x)(s 1)(r 9)a).
Proof.
 pose (fr:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ F);pose (act:=ArithmeticFusedOccurrenceCopyBetaEdge.inner _ _ _ _ _ _ _ _ _ _ F cp).
 pose (eqs:=ArithmeticFusedOccurrenceCopyMotive.compare G (ArithmeticFusedOccurrenceCopyDeep.nested A Q) Q p q d v s r L S V F).
 assert (raw:derives G(good Q p(s 1)(binary TLam(r 2)(r 3))(r 4))) by (eapply ArithmeticFusedOccurrenceCopyDeep.root;eapply and_left;eapply and_right;eapply and_left;exact V).
 assert (root:derives G(good Q p(s 1)(binary TLam(r 2)(r 3))(bind(s 6)(r 14)(r 10)(r 11)))).
 { eapply ArithmeticFusedOccurrenceCopyTreeLive.change;[apply eq_reflexivity|apply eq_reflexivity|eapply and_left;exact fr|exact raw]. }
 pose (children:=ArithmeticFusedOccurrenceCopyTreeLive.children G Q p true true (s 1)(r 2)(r 3)(r 10)(r 11)(s 6)(r 14)root).
 eapply (insert G Q R w p(table p s r d C)x(s 1)(r 9)a(r 3)(r 11)d(r 13)(r 16)(r 6)(r 7)(s 7)Zero);
 [eapply and_left;do 2 eapply and_right;exact fr|eapply and_right;exact children|exact arg0| |eapply and_right;exact act].
 eapply ArithmeticFactTransport.transport;[|eapply and_left;do 3 eapply and_right;exact fr];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;eapply and_left;exact eqs].
Qed.
End ArithmeticFusedOccurrenceCopyActiveSite.
Print Assumptions ArithmeticFusedOccurrenceCopyActiveSite.at_firing.
