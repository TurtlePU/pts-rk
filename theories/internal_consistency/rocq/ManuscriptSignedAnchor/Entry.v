(** Carry the actual comparison proof position out of conversion slot one. *)
From Stdlib Require Import List.
From ManuscriptFinalConv Require Source Grade Replay Evidence Cost Ports Endpoint.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptWholePair Require Children.
From ManuscriptFinalWalk Require Main.
From ManuscriptFinalChildStrong Require Read Ports.
From ManuscriptWholePair Require Walk Schema Request.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport ArithmeticCallArguments ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation t:=Schema.trace.
Local Abbreviation k:=SubjectTags.conversion_case.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation pick G e d C X A i:=(FormationChoice.selected G(t e)(e 1)d C X A i).
Local Abbreviation pair v q A:=(CertificateLabels.paired(v 19)(v 20)(v 17)(v 18)(v 6)(v 7)(v 8)q(v 4)(v 5)A(v 10)).
Local Arguments SelectedNode.root {G W R V H p d C s T x l k a b}.
Definition position t p:=PhysicalOccurrence.occurs(t 20)(t 8)p.
Lemma at_slot G e c v a b (asked:derives G(Request.inputs(t e)(e 1)c v))(site:Walk.site G e c v k a b):
 derives G(position(t e)(Source.key b)).
Proof.
 pose(src:=and_left _ _ _ asked).
 exact(and_left _ _ _(Children.at_slot G(t e 20)(t e 8)c k b 1 ltac:(cbn;auto)
   (SelectedNode.root site)(and_left _ _ _(and_right _ _ _ src),Payment.within _ _ _ _ _ 0(and_left _ _ _ src)))).
Qed.
Definition service:=forall G trace tags p q z d C n X Y u W R V H A B i j,
 Agreement.trace G trace tags->Replay.data G trace p q z d C n X Y u W R V H->derives G(position trace p)->
 FormationChoice.selected G trace tags d C X A i->FormationChoice.selected G trace tags d C Y B j->
 derives G(Evidence.packet V H z n A B).
Theorem with_position (run:service):Main.writer k.
Proof.
 intros G e c v a b world asked site guard calls;apply(Endpoint.at_site _ _ _ _ _ _ world asked site guard calls).
 unfold Endpoint.action;cbv zeta. intros J f m z A i q tr req safe [data [old new]] room amount typed.
 pose proof(m _ (at_slot _ _ _ _ _ _ asked site))as here;unfold position in here;rewrite PhysicalOccurrence.occurs_ren in here.
 pose(path:=run J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tr data here old new).
 pose(fm:=FormationChoice.formed _ _ _ _ _ _ _ _ old).
 pose(size:=Payment.within _ _ _ _ _ 1(and_left _ _ _(and_right _ _ _(and_right _ _ _ fm)))).
 pose(fee:=Cost.funded J(act f e)(rn f c)(act f v)A q z tr req safe
 (Cost.low _ _ _ _ tr(Replay.typing_cap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ data)
   (Replay.digit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ data))size amount).
 exact(Cost.finish _ _ _ _ _ _ _ req fee room typed path).
Qed.
Print Assumptions with_position.
