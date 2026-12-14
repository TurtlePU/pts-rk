(** Construct the writer's entire frame from the actual original operand
    typing, its queried subject tag, and the zero-or-offset witness at the
    tip. No scope or Code of the active full is required from the caller. *)
From Stdlib Require Import List.
From SourceInduction Require OriginalPackets.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticCallBounds ArithmeticTypedSourceTreeViews
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticTermTowerBounds.
From ManuscriptFullCutSyntax Require Bank Active.
From ManuscriptShiftNodes Require Space.
From ManuscriptShiftOlder Require Source.
From ManuscriptArithmeticElaboration Require PassScopes PassScopePacket PassScopeInduction.
From ManuscriptArithmeticDecoration Require TagInductionRules Storage TagPackets SubjectTags.
From ManuscriptSourceSix Require TaggerFunction.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw V R:=(model V R(Succ V)).
Local Abbreviation row V R:=(fact R(Succ V)).
Local Abbreviation graph Q S U K:=(ArithmeticOffsetShiftProgram.model U S(Succ Q)K(Succ U)).
Theorem scope G W R H V S c d D t A n x m
 (src:derives G(raw W R))(tags:derives G(SubjectTags.model(Storage.ceiling W)H))(dst:derives G(raw V S))
 (fee:le G(Source.width W)V)(tree:derives G(row W R Tree[c;tj d D t A]))(level:derives G(row W R Natural[d;n]))
 (selected:derives G(SubjectTags.row(Storage.ceiling W)H c x m)):
 derives G(row V S Scope[n;x]).
Proof.
 pose(res:=and_intro _ _ _ tags(and_intro _ _ _ dst fee)).
 eapply(PassScopePacket.open_fields _ _ _ _ _ _ _ _
   (PassScopeInduction.from_tree _ _ _ _ _ _ _ _ _ _ _ _ src res tree level)).
 intros J f mv y l got;pose proof(mv _ selected)as old;unfold SubjectTags.row in old;rewrite fact_rename in old.
 cbn [map rename_term]in old;rewrite TagPackets.ceiling_ren in old.
 pose proof(mv _ tags)as tg;rewrite TagInductionRules.model_ren in tg.
 pose(eq:=TaggerFunction.unique _ _ _ _ _ _ _ _ tg(and_left _ _ _(and_left _ _ _ got))old).
 rewrite fact_rename;exact(two_equal _ _ _ _ _ _ _ _(eq_reflexivity _ _)(and_left _ _ _ eq)
   (and_left _ _ _(and_right _ _ _ got))).
Qed.
Definition scratch W:=Add W(Source.width W).
Lemma scratch_ren W f:rn f(scratch W)=scratch(rn f W).
Proof. unfold scratch;cbn [rename_term];rewrite Source.width_ren;reflexivity. Qed.

Section Tip.
Context G W R H Q S U K X P c d D t A n x m dk k u
 (src:derives G(raw W R))(tags:derives G(SubjectTags.model(Storage.ceiling W)H))
 (replay:derives G(raw Q S))(offsets:derives G(graph Q S U K))(dst:derives G(raw X P))
 (grow:le G W Q)(fee:le G(Space.width W Q)X)
 (tree:derives G(row W R Tree[c;tj d D t A]))(base:derives G(row W R Natural[d;n]))
 (tag:derives G(SubjectTags.row(Storage.ceiling W)H c x m))
 (level:derives G(row W R Natural[dk;Succ(Add n k)]))
 (lifted:derives G(Active.raised U K k x u))(fit:le G u(Space.fields W Q)).
Let depth:=ArithmeticCallBounds.forget_successor _ _ _(Workspace.field _ _ _ _ _ 1 level).
Let cutoff:=transitive _ _ _ _(ArithmeticDigitBounds.extend_left G n k)depth.
Let inc:=transitive _ _ _ _ grow(Space.numeric G W Q).

Theorem code:derives G(row X P Code[u]).
Proof.
 eapply(OriginalPackets.at_model G(scratch W));intros J f T mv _ tmp;rewrite scratch_ren in tmp.
 pose proof(mv _ src)as s;pose proof(mv _ replay)as r;pose proof(mv _ dst)as out;rewrite model_rename in s,r,out.
 pose proof(mv _ tags)as tagger;rewrite TagInductionRules.model_ren in tagger.
 pose proof(mv _ tree)as root;pose proof(mv _ base)as dn;rewrite fact_rename in root,dn;
 cbn [map]in root,dn;rewrite ArithmeticTypedSourceTreeViews.tj_rename in root.
 pose proof(mv _ tag)as selected;unfold SubjectTags.row in selected;rewrite fact_rename in selected;
 cbn [map rename_term]in selected;rewrite TagPackets.ceiling_ren in selected.
 pose(sc:=scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ s tagger tmp(ArithmeticDigitBounds.extend_left _ _ _)root dn selected).
 pose proof(mv _ offsets)as edges;rewrite ArithmeticOffsetShiftProgram.model_rename in edges.
 pose proof(mv _ lifted)as act;unfold Active.raised in act;cbn [rename_formula]in act;rewrite ArithmeticOffsetShiftProgram.fact_rename in act.
 pose proof(mv _ fee)as paid;cbn [rename_formula]in paid;unfold Space.width,Workspace.price in paid;
 rewrite ArithmeticTermTowerBounds.iterate_rename in paid.
 rewrite fact_rename.
 exact(Active.code J _ _ _ _ _ _ _ _ _ (rn f n)(rn f k)(rn f x)(rn f u)tmp r edges out paid
   (transitive _ _ _ _(mv _ cutoff)(ArithmeticAdditionCancellation.extend_right _ _ _))
   (mv _ (transitive _ _ _ _ depth inc))(mv _ fit)sc act).
Qed.
Theorem frame:Bank.frame G(Space.fields W Q)X P k u.
Proof. exact(Bank.Frame _ _ _ _ _ _ dst fee(transitive _ _ _ _ cutoff inc)fit code). Qed.
End Tip.
Print Assumptions scope.
Print Assumptions frame.
